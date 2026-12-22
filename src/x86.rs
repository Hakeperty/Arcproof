//! Writes a proven program as machine code for Linux on x86-64: a whole program file, without another compiler, assembler
//! or linker. Trusted.
//!
//! Every value is 64 bits wide while it is worked with: numbers of a smaller type are extended with their sign, and yes/no is
//! 1 or 0. An expression leaves its value in rax. The proof says that no calculation leaves its type; the program checks it
//! again and stops at once if it does, because a mistake in ArcProof should not turn into a wrong answer.
//!
//! rbx holds how much is waiting to be printed and r12 where, and r13 is what the program ends with; nothing else uses them.
//! r14 is only used while the program starts.

mod arrays;

use crate::ast::*;
use crate::types::fixed;
use arrays::Place;
pub use arrays::copied;
use std::collections::HashMap;

/// The last bytes of every program that is built, so that `-o` can tell its own files from others. The compiler has this text
/// somewhere in it too, so only the end counts.
pub const MARK: &str = "made by the ArcProof compiler";

/// What a program ends with when something it printed could not be written.
const NOT_WRITTEN: i32 = 74;

/// What a program ends with when it does not get the inputs that `main` asks for.
const WRONG_INPUTS: i32 = 64;

/// Space for what is waiting to be printed. Texts go into it in parts of at most half of it.
const BUFFER: i32 = 8192;

/// The most memory that the arrays of a program can have, and so the most that a constant can put in its file.
const MOST: i64 = 1 << 30;

type Label = usize;

#[derive(Default)]
struct Code {
    bytes: Vec<u8>,
    labels: Vec<Option<usize>>,
    /// Places that hold the distance to a label, filled in at the end.
    jumps: Vec<(usize, Label)>,
}

impl Code {
    fn put(&mut self, bytes: &[u8]) {
        self.bytes.extend(bytes);
    }

    fn put32(&mut self, bytes: &[u8], n: i32) {
        self.put(bytes);
        self.put(&n.to_le_bytes());
    }

    fn label(&mut self) -> Label {
        self.labels.push(None);
        self.labels.len() - 1
    }

    fn here(&mut self, l: Label) {
        self.labels[l] = Some(self.bytes.len());
    }

    /// An instruction that ends with the distance to a label.
    fn to(&mut self, bytes: &[u8], l: Label) {
        self.put(bytes);
        self.jumps.push((self.bytes.len(), l));
        self.put(&[0; 4]);
    }

    fn finish(mut self) -> Vec<u8> {
        for (at, l) in self.jumps {
            let distance = self.labels[l].expect("every label has a place") as i64 - (at as i64 + 4);
            let distance = i32::try_from(distance).expect("a program is smaller than 2 GB");
            self.bytes[at..at + 4].copy_from_slice(&distance.to_le_bytes());
        }
        self.bytes
    }
}

const JUMP: &[u8] = &[0xE9];
const CALL: &[u8] = &[0xE8];
const JUMP_IF_ZERO: &[u8] = &[0x0F, 0x84];
const JUMP_IF_NOT_ZERO: &[u8] = &[0x0F, 0x85];
const TEST_RAX: &[u8] = &[0x48, 0x85, 0xC0];
const PUSH_RAX: &[u8] = &[0x50];
const POP_RAX: &[u8] = &[0x58];
const SYSCALL: &[u8] = &[0x0F, 0x05];

struct Writer<'a> {
    c: Code,
    functions: HashMap<&'a str, Label>,
    /// Where each name of the function is, from rbp.
    places: HashMap<&'a str, i32>,
    /// How many places below rbp are taken.
    taken: i32,
    stop: Label,
    refuse: Label,
    append: Label,
    print_number: Label,
    print_negative: Label,
    flush: Label,
    texts: Vec<(Label, &'a [u8])>,
    /// The arrays of this function that have a place, and the types of all.
    arrays: HashMap<&'a str, Place>,
    types: HashMap<&'a str, Ty>,
    /// What is made in the place of an input.
    same: Option<(&'a str, Place)>,
    /// And that input.
    changed: Option<&'a str>,
    body: Option<&'a Block>,
    /// For each function that works in place: which input it changes.
    in_place: HashMap<&'a str, usize>,
    /// How much memory the arrays need, and the places in the code that hold the distance to a part of it.
    memory: i64,
    far: Vec<(usize, i64)>,
    /// The constants that are arrays, and the bytes of those and of other arrays that are known.
    tables: HashMap<&'a str, Label>,
    data: Vec<(Label, Vec<u8>)>,
}

/// The number as it is held in a register.
fn bits(e: &Expr) -> Option<i64> {
    match &e.kind {
        ExprKind::Num(n) => {
            let n: i128 = n.to_string().parse().expect("the type checker lets only numbers through that fit");
            Some(n as i64)
        }
        ExprKind::Bool(b) => Some(*b as i64),
        ExprKind::Const(_, v) => bits(v),
        ExprKind::Len(_) => fixed(e).and_then(|n| n.to_string().parse().ok()),
        _ => None,
    }
}

impl<'a> Writer<'a> {
    /// Put a number or a variable in rax (0) or rcx (1). False when the expression is something else.
    fn simple(&mut self, e: &'a Expr, reg: u8) -> bool {
        if let Some(n) = bits(e) {
            if let Ok(n) = u32::try_from(n) {
                self.c.put32(&[0xB8 + reg], n as i32); // mov eax, n: also clears the upper half
            } else if let Ok(n) = i32::try_from(n) {
                self.c.put32(&[0x48, 0xC7, 0xC0 + reg], n);
            } else {
                self.c.put(&[0x48, 0xB8 + reg]);
                self.c.put(&n.to_le_bytes());
            }
            return true;
        }
        if let ExprKind::Name(n) = &e.kind {
            let at = self.places[n.as_str()];
            self.c.put32(&[0x48, 0x8B, 0x85 + 8 * reg], at); // mov reg, [rbp + at]
            return true;
        }
        false
    }

    /// Stop unless rax holds a value of this type. `flags`: the last instruction was the calculation, in 64 bits.
    fn in_type(&mut self, ty: Ty, flags: bool) {
        let extend: &[u8] = match ty {
            Ty::Num(signed, 64) => {
                if flags {
                    self.c.to(&[0x0F, if signed { 0x80 } else { 0x82 }], self.stop); // jo, jc
                }
                return;
            }
            Ty::Num(true, 8) => &[0x48, 0x0F, 0xBE, 0xC8], // movsx rcx, al
            Ty::Num(true, 16) => &[0x48, 0x0F, 0xBF, 0xC8],
            Ty::Num(true, _) => &[0x48, 0x63, 0xC8],
            Ty::Num(false, 8) => &[0x0F, 0xB6, 0xC8], // movzx ecx, al
            Ty::Num(false, 16) => &[0x0F, 0xB7, 0xC8],
            Ty::Num(false, _) => &[0x89, 0xC1],
            _ => unreachable!("only numbers are calculated"),
        };
        self.c.put(extend);
        self.c.put(&[0x48, 0x39, 0xC1]); // cmp rcx, rax
        self.c.to(JUMP_IF_NOT_ZERO, self.stop);
    }

    fn expr(&mut self, e: &'a Expr) {
        if self.simple(e, 0) {
            return;
        }
        match &e.kind {
            ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Name(_) | ExprKind::Const(..) | ExprKind::Len(_) => unreachable!("done above"),
            ExprKind::At(a, i) => self.element(a, i),
            ExprKind::List(_) | ExprKind::Fill(..) => unreachable!("an array is no number"),
            ExprKind::Forall(..) => unreachable!("only in contracts"),
            ExprKind::Neg(a) => {
                self.expr(a);
                self.c.put(&[0x48, 0xF7, 0xD8]); // neg rax
                self.in_type(e.ty, true);
            }
            ExprKind::Not(a) => {
                self.expr(a);
                self.c.put(&[0x83, 0xF0, 0x01]); // xor eax, 1
            }
            ExprKind::As(a, ty) => {
                self.expr(a);
                // The upper bit means something else on the two sides when only one of them has a sign.
                let signed = |t| matches!(t, Ty::Num(true, _));
                if (signed(a.ty) && *ty == Ty::Num(false, 64)) || (a.ty == Ty::Num(false, 64) && signed(*ty)) {
                    self.c.put(TEST_RAX);
                    self.c.to(&[0x0F, 0x88], self.stop); // js
                }
                self.in_type(*ty, false);
            }
            ExprKind::Two(op @ (Op::And | Op::Or), a, b) => {
                let end = self.c.label();
                self.expr(a);
                self.c.put(TEST_RAX);
                self.c.to(if *op == Op::And { JUMP_IF_ZERO } else { JUMP_IF_NOT_ZERO }, end);
                self.expr(b);
                self.c.here(end);
            }
            ExprKind::Two(op, a, b) => {
                self.expr(a);
                if !self.simple(b, 1) {
                    self.c.put(PUSH_RAX);
                    self.expr(b);
                    self.c.put(&[0x48, 0x89, 0xC1]); // mov rcx, rax
                    self.c.put(POP_RAX);
                }
                let signed = matches!(a.ty, Ty::Num(true, _));
                let compare = match op {
                    Op::Add => { self.c.put(&[0x48, 0x01, 0xC8]); None }
                    Op::Sub => { self.c.put(&[0x48, 0x29, 0xC8]); None }
                    Op::Mul if signed => { self.c.put(&[0x48, 0x0F, 0xAF, 0xC1]); None } // imul rax, rcx
                    Op::Mul => { self.c.put(&[0x48, 0xF7, 0xE1]); None } // mul rcx
                    Op::Div | Op::Rem => {
                        // cqo, idiv rcx; or xor edx, edx, div rcx
                        self.c.put(if signed { &[0x48, 0x99, 0x48, 0xF7, 0xF9] } else { &[0x31, 0xD2, 0x48, 0xF7, 0xF1] });
                        // Also for the rest: at the lowest number divided by -1 it is 0, but the division does not fit.
                        self.in_type(e.ty, false);
                        if *op == Op::Rem {
                            self.c.put(&[0x48, 0x89, 0xD0]); // mov rax, rdx
                        }
                        return;
                    }
                    Op::Eq => Some(0x94),
                    Op::Ne => Some(0x95),
                    Op::Lt => Some(if signed { 0x9C } else { 0x92 }),
                    Op::Le => Some(if signed { 0x9E } else { 0x96 }),
                    Op::Gt => Some(if signed { 0x9F } else { 0x97 }),
                    Op::Ge => Some(if signed { 0x9D } else { 0x93 }),
                    Op::And | Op::Or | Op::Implies => unreachable!("done above, or only in contracts"),
                };
                match compare {
                    // cmp rax, rcx; set al; movzx eax, al
                    Some(set) => self.c.put(&[0x48, 0x39, 0xC8, 0x0F, set, 0xC0, 0x0F, 0xB6, 0xC0]),
                    None => self.in_type(e.ty, true),
                }
            }
            ExprKind::If(test, a, b) => {
                let (no, end) = (self.c.label(), self.c.label());
                self.expr(test);
                self.c.put(TEST_RAX);
                self.c.to(JUMP_IF_ZERO, no);
                self.expr(a);
                self.c.to(JUMP, end);
                self.c.here(no);
                self.expr(b);
                self.c.here(end);
            }
            ExprKind::Call(n, args) => self.call(n, args, None),
        }
    }

    fn block(&mut self, b: &'a Block) {
        for s in b {
            match &s.kind {
                StmtKind::Let { name, value, .. } if arrays::is_array(value) => self.let_array(name, value),
                StmtKind::Set(name, value) if arrays::is_array(value) => self.set_array(name, value),
                StmtKind::Put(name, i, value) => self.put_element(name, i, value),
                StmtKind::Let { name, value, .. } => {
                    self.expr(value);
                    // Each `let` has a place of its own, also when a block that has ended had the same name.
                    self.taken += 1;
                    let at = -8 * self.taken;
                    self.places.insert(name, at);
                    self.c.put32(&[0x48, 0x89, 0x85], at); // mov [rbp + at], rax
                }
                StmtKind::Set(name, value) => {
                    self.expr(value);
                    let at = self.places[name.as_str()];
                    self.c.put32(&[0x48, 0x89, 0x85], at);
                }
                StmtKind::If(test, then, other) => {
                    let (no, end) = (self.c.label(), self.c.label());
                    self.expr(test);
                    self.c.put(TEST_RAX);
                    self.c.to(JUMP_IF_ZERO, no);
                    self.block(then);
                    if !other.is_empty() {
                        self.c.to(JUMP, end);
                    }
                    self.c.here(no);
                    self.block(other);
                    self.c.here(end);
                }
                StmtKind::While { test, body, .. } => {
                    let (again, end) = (self.c.label(), self.c.label());
                    self.c.here(again);
                    self.expr(test);
                    self.c.put(TEST_RAX);
                    self.c.to(JUMP_IF_ZERO, end);
                    self.block(body);
                    self.c.to(JUMP, again);
                    self.c.here(end);
                }
                StmtKind::Return(value) => {
                    if arrays::is_array(value) { self.return_array(value) } else { self.expr(value) }
                    self.c.put(&[0xC9, 0xC3]); // leave, ret
                }
                StmtKind::Print(pieces) => {
                    for p in pieces {
                        match p {
                            Piece::Text(t) => self.text(t.as_bytes()),
                            Piece::Value(e) if e.ty == Ty::Bool => {
                                let (no, end) = (self.c.label(), self.c.label());
                                self.expr(e);
                                self.c.put(TEST_RAX);
                                self.c.to(JUMP_IF_ZERO, no);
                                self.text(b"true");
                                self.c.to(JUMP, end);
                                self.c.here(no);
                                self.text(b"false");
                                self.c.here(end);
                            }
                            Piece::Value(e) => {
                                self.expr(e);
                                let how = if matches!(e.ty, Ty::Num(true, _)) { self.print_negative } else { self.print_number };
                                self.c.to(CALL, how);
                            }
                        }
                    }
                    self.text(b"\n");
                    self.c.to(CALL, self.flush);
                }
            }
        }
    }

    fn text(&mut self, t: &'a [u8]) {
        for part in t.chunks(BUFFER as usize / 2) {
            let l = self.c.label();
            self.texts.push((l, part));
            self.c.to(&[0x48, 0x8D, 0x35], l); // lea rsi, [text]
            self.c.put32(&[0xBA], part.len() as i32); // mov edx, length
            self.c.to(CALL, self.append);
        }
    }

    fn function(&mut self, f: &'a Function) {
        fn count(b: &Block) -> i32 {
            b.iter().map(|s| match &s.kind {
                StmtKind::Let { .. } => 1,
                StmtKind::If(_, a, b) => count(a) + count(b),
                StmtKind::While { body, .. } => count(body),
                _ => 0,
            }).sum()
        }
        self.taken = 0;
        self.places = f.params.iter().enumerate().map(|(i, p)| (p.0.as_str(), 16 + 8 * i as i32)).collect();
        self.start_arrays(f);
        self.c.here(self.functions[f.name.as_str()]);
        self.c.put32(&[0x55, 0x48, 0x89, 0xE5, 0x48, 0x81, 0xEC], 8 * count(&f.body)); // push rbp; mov rbp, rsp; sub rsp, n
        if f.name == "main" {
            for r in &f.requires {
                self.expr(r);
                self.c.put(TEST_RAX);
                self.c.to(JUMP_IF_ZERO, self.refuse);
            }
        }
        self.block(&f.body);
        if f.result.is_none() {
            self.c.put(&[0xC9, 0xC3]);
        }
    }

    /// Give `main` the texts that the program was started with, as the values it asks for, or end the program.
    fn inputs(&mut self, main: &'a Function, usage: &'a [u8]) {
        let digits = self.c.label();
        self.c.put32(&[0x49, 0x81, 0x3E], main.params.len() as i32 + 1); // cmp qword [r14], n: the name of the program counts too
        self.c.to(JUMP_IF_NOT_ZERO, self.refuse);
        // The last one first, as for every call.
        for (i, (_, ty, _)) in main.params.iter().enumerate().rev() {
            self.c.put32(&[0x49, 0x8B, 0xB6], 16 + 8 * i as i32); // mov rsi, [r14 + n]
            let end = self.c.label();
            match ty {
                Ty::Bool => {
                    let no = self.c.label();
                    self.c.put(&[0x81, 0x3E, b't', b'r', b'u', b'e']); // cmp dword [rsi], "true"
                    self.c.to(JUMP_IF_NOT_ZERO, no);
                    self.c.put(&[0x80, 0x7E, 4, 0]); // cmp byte [rsi + 4], 0
                    self.c.to(JUMP_IF_NOT_ZERO, self.refuse);
                    self.c.put32(&[0xB8], 1);
                    self.c.to(JUMP, end);
                    self.c.here(no);
                    self.c.put(&[0x81, 0x3E, b'f', b'a', b'l', b's']);
                    self.c.to(JUMP_IF_NOT_ZERO, self.refuse);
                    self.c.put(&[0x66, 0x81, 0x7E, 4, b'e', 0]); // cmp word [rsi + 4], "e" and the end
                    self.c.to(JUMP_IF_NOT_ZERO, self.refuse);
                    self.c.put(&[0x31, 0xC0]); // xor eax, eax
                }
                Ty::Num(signed, _) => {
                    let (plus, fits) = (self.c.label(), self.c.label());
                    if *signed {
                        self.c.put(&[0x80, 0x3E, b'-']); // cmp byte [rsi], '-'
                        self.c.to(JUMP_IF_NOT_ZERO, plus);
                        self.c.put(&[0x48, 0xFF, 0xC6]); // inc rsi
                        self.c.to(CALL, digits);
                        self.c.put(&[0x48, 0xF7, 0xD8, 0x48, 0x85, 0xC0]); // neg rax; test rax, rax
                        self.c.to(&[0x0F, 0x8F], self.refuse); // jg: it was more than 2^63
                        self.c.to(JUMP, fits);
                    }
                    self.c.here(plus);
                    self.c.to(CALL, digits);
                    if *signed {
                        self.c.put(TEST_RAX);
                        self.c.to(&[0x0F, 0x88], self.refuse); // js: 2^63 or more
                    }
                    self.c.here(fits);
                    let stop = std::mem::replace(&mut self.stop, self.refuse);
                    self.in_type(*ty, false);
                    self.stop = stop;
                }
                Ty::Open(_) | Ty::Array(..) => unreachable!("types.rs lets only numbers and `bool` through here"),
            }
            self.c.here(end);
            self.c.put(PUSH_RAX);
        }
        let started = self.c.label();
        self.c.to(JUMP, started);

        // The digits at rsi, up to the end of the text, as a number in rax. There has to be at least one.
        self.c.here(digits);
        let (next, done) = (self.c.label(), self.c.label());
        self.c.put(&[0x31, 0xC0, 0x41, 0xB8, 10, 0, 0, 0]); // xor eax, eax; mov r8d, 10
        self.c.put(&[0x80, 0x3E, 0]); // cmp byte [rsi], 0
        self.c.to(JUMP_IF_ZERO, self.refuse);
        self.c.here(next);
        self.c.put(&[0x0F, 0xB6, 0x0E, 0x85, 0xC9]); // movzx ecx, byte [rsi]; test ecx, ecx
        self.c.to(JUMP_IF_ZERO, done);
        self.c.put(&[0x83, 0xE9, b'0', 0x83, 0xF9, 9]); // sub ecx, '0'; cmp ecx, 9
        self.c.to(&[0x0F, 0x87], self.refuse); // ja
        self.c.put(&[0x49, 0xF7, 0xE0]); // mul r8
        self.c.to(&[0x0F, 0x82], self.refuse); // jc
        self.c.put(&[0x48, 0x01, 0xC8]); // add rax, rcx
        self.c.to(&[0x0F, 0x82], self.refuse); // jc
        self.c.put(&[0x48, 0xFF, 0xC6]); // inc rsi
        self.c.to(JUMP, next);
        self.c.here(done);
        self.c.put(&[0xC3]); // ret

        // Say on the error output what is needed, and end.
        self.c.here(self.refuse);
        let text = self.c.label();
        self.texts.push((text, usage));
        self.c.to(&[0x48, 0x8D, 0x35], text); // lea rsi, [text]
        self.c.put32(&[0xBA], usage.len() as i32); // mov edx, length
        self.c.put32(&[0xBF], 2); // to the error output
        self.c.put32(&[0xB8], 1); // write
        self.c.put(SYSCALL);
        self.c.put32(&[0xBF], WRONG_INPUTS); // mov edi, n
        self.c.put32(&[0xB8], 231); // exit_group
        self.c.put(SYSCALL);
        self.c.here(started);
    }

    /// The parts that every program has: starting, printing and stopping.
    fn runtime(&mut self, main: &'a Function, usage: &'a [u8]) {
        let c = &mut self.c;
        // Start: make the print buffer on the stack, run main, and end with 0 when everything was written.
        if !main.params.is_empty() {
            c.put(&[0x49, 0x89, 0xE6]); // mov r14, rsp: how many texts the program was started with, and then where each is
        }
        c.put32(&[0x31, 0xED, 0x48, 0x81, 0xEC], BUFFER); // xor ebp, ebp; sub rsp, n
        c.put(&[0x49, 0x89, 0xE4, 0x31, 0xDB, 0x45, 0x31, 0xED]); // mov r12, rsp; xor ebx, ebx; xor r13d, r13d
        if !main.params.is_empty() {
            self.inputs(main, usage);
        }
        let c = &mut self.c;
        c.to(CALL, self.functions["main"]);
        c.put(&[0x44, 0x89, 0xEF]); // mov edi, r13d
        c.put32(&[0xB8], 231); // exit_group
        c.put(SYSCALL);

        c.here(self.stop);
        c.put(&[0x0F, 0x0B]); // ud2

        // Add rdx bytes from rsi to what is waiting.
        c.here(self.append);
        let room = c.label();
        c.put(&[0x48, 0x8D, 0x04, 0x13]); // lea rax, [rbx + rdx]
        c.put32(&[0x48, 0x3D], BUFFER); // cmp rax, n
        c.to(&[0x0F, 0x86], room); // jbe
        c.put(&[0x56, 0x52]); // push rsi; push rdx
        c.to(CALL, self.flush);
        c.put(&[0x5A, 0x5E]); // pop rdx; pop rsi
        c.here(room);
        c.put(&[0x49, 0x8D, 0x3C, 0x1C]); // lea rdi, [r12 + rbx]
        c.put(&[0x48, 0x01, 0xD3]); // add rbx, rdx
        c.put(&[0x48, 0x89, 0xD1, 0xF3, 0xA4, 0xC3]); // mov rcx, rdx; rep movsb; ret

        // Write everything that is waiting. When that fails it is dropped, and the program ends with NOT_WRITTEN.
        c.here(self.flush);
        let (again, failed, done) = (c.label(), c.label(), c.label());
        c.put(&[0x4C, 0x89, 0xE6, 0x48, 0x89, 0xDA]); // mov rsi, r12; mov rdx, rbx
        c.here(again);
        c.put(&[0x48, 0x85, 0xD2]); // test rdx, rdx
        c.to(JUMP_IF_ZERO, done);
        c.put32(&[0xB8], 1); // write
        c.put32(&[0xBF], 1); // to the standard output
        c.put(SYSCALL);
        c.put(&[0x48, 0x83, 0xF8, 0xFC]); // cmp rax, -4: interrupted, so try again
        c.to(JUMP_IF_ZERO, again);
        c.put(TEST_RAX);
        c.to(&[0x0F, 0x8E], failed); // jle
        c.put(&[0x48, 0x01, 0xC6, 0x48, 0x29, 0xC2]); // add rsi, rax; sub rdx, rax
        c.to(JUMP, again);
        c.here(failed);
        // An output that does not wait is full for now: poll it until there is room.
        let lost = c.label();
        c.put(&[0x48, 0x83, 0xF8, 0xF5]); // cmp rax, -11
        c.to(JUMP_IF_NOT_ZERO, lost);
        c.put(&[0x56, 0x52]); // push rsi; push rdx
        c.put(&[0x48, 0xB8, 1, 0, 0, 0, 4, 0, 0, 0, 0x50]); // push { fd: 1, events: POLLOUT }
        c.put(&[0x48, 0x89, 0xE7]); // mov rdi, rsp
        c.put32(&[0xBE], 1); // mov esi, 1
        c.put32(&[0xBA], -1); // mov edx, -1: for as long as it takes
        c.put32(&[0xB8], 7); // poll
        c.put(SYSCALL);
        c.put(&[0x58, 0x5A, 0x5E]); // pop rax; pop rdx; pop rsi
        c.to(JUMP, again);
        c.here(lost);
        c.put32(&[0x41, 0xBD], NOT_WRITTEN); // mov r13d, n
        c.here(done);
        c.put(&[0x31, 0xDB, 0xC3]); // xor ebx, ebx; ret

        // Print rax, which has a sign: a "-" first when it is below zero.
        c.here(self.print_negative);
        c.put(TEST_RAX);
        c.to(&[0x0F, 0x89], self.print_number); // jns
        c.put(&[0x48, 0xF7, 0xD8, 0x50]); // neg rax; push rax
        let minus = c.label();
        self.texts.push((minus, b"-"));
        c.to(&[0x48, 0x8D, 0x35], minus);
        c.put32(&[0xBA], 1);
        c.to(CALL, self.append);
        c.put(POP_RAX);

        // Print rax, which has no sign. The digits are made from the last to the first, below the return address.
        c.here(self.print_number);
        let digit = c.label();
        c.put(&[0x49, 0x89, 0xE0, 0x48, 0x83, 0xEC, 0x18]); // mov r8, rsp; sub rsp, 24
        c.put32(&[0xB9], 10); // mov ecx, 10
        c.here(digit);
        c.put(&[0x31, 0xD2, 0x48, 0xF7, 0xF1]); // xor edx, edx; div rcx
        c.put(&[0x80, 0xC2, b'0']); // add dl, '0'
        c.put(&[0x49, 0xFF, 0xC8, 0x41, 0x88, 0x10]); // dec r8; mov [r8], dl
        c.put(TEST_RAX);
        c.to(JUMP_IF_NOT_ZERO, digit);
        c.put(&[0x4C, 0x89, 0xC6]); // mov rsi, r8
        c.put(&[0x48, 0x8D, 0x54, 0x24, 0x18, 0x4C, 0x29, 0xC2]); // lea rdx, [rsp + 24]; sub rdx, r8
        c.to(CALL, self.append);
        c.put(&[0x48, 0x83, 0xC4, 0x18, 0xC3]); // add rsp, 24; ret
    }
}

/// What to say to someone who starts the program with other inputs than it asks for.
fn usage(main: &Function) -> String {
    let mut out = String::from("this program needs:");
    main.params.iter().for_each(|p| out += &format!(" <{}>", p.0));
    for (n, ty, _) in &main.params {
        out += &match ty {
            Ty::Bool => format!("\n    {n}: true or false"),
            _ => format!("\n    {n}: a whole number from {} to {}", ty.range().0, ty.range().1),
        };
    }
    main.requires.iter().for_each(|r| out += &format!("\n    and {r}"));
    out + "\n"
}

/// The program file. It can be loaded anywhere in memory, and no part of it can be both written and run.
pub fn linux(program: &[Function]) -> Vec<u8> {
    try_linux(program).unwrap_or_else(|e| panic!("{e}"))
}

/// The same, or why this program cannot be made.
pub fn try_linux(program: &[Function]) -> Result<Vec<u8>, String> {
    // With the names that the source has, and not one for each length.
    let usage = usage(program.iter().find(|f| f.name == "main").expect("a program starts at `main`"));
    let Some(program) = crate::lengths::fixed(program) else {
        return Err("its functions are called with too many different lengths of arrays".into());
    };
    let program = &program[..];
    let mut c = Code::default();
    let functions = program.iter().map(|f| (f.name.as_str(), c.label())).collect();
    let [stop, refuse, append, print_number, print_negative, flush] = [(); 6].map(|_| c.label());
    let main = program.iter().find(|f| f.name == "main").expect("a program starts at `main`");
    let mut w = Writer { c, functions, places: HashMap::new(), taken: 0, stop, refuse, append, print_number, print_negative, flush, texts: Vec::new(),
        arrays: HashMap::new(), types: HashMap::new(), same: None, changed: None, body: None, memory: 0, far: Vec::new(), tables: HashMap::new(), data: Vec::new(),
        in_place: program.iter().filter_map(|f| Some((f.name.as_str(), arrays::in_place(f)?.0))).collect() };
    w.runtime(main, usage.as_bytes());
    program.iter().for_each(|f| w.function(f));
    for (l, t) in std::mem::take(&mut w.texts) {
        w.c.here(l);
        w.c.put(t);
    }
    for (l, t) in std::mem::take(&mut w.data) {
        w.c.here(l);
        w.c.put(&t);
    }
    if w.memory + w.c.bytes.len() as i64 > MOST {
        return Err(format!("its arrays need {} bytes, and {MOST} is the most", w.memory + w.c.bytes.len() as i64));
    }
    w.c.put(MARK.as_bytes());
    let (memory, far) = (w.memory as u64, std::mem::take(&mut w.far));
    let mut code = w.c.finish();

    let parts = 2 + (memory > 0) as u64;
    let head = 64 + parts * 56;
    let size = head + code.len() as u64;
    // The memory for the arrays is not in the file. It comes after it, on a page of its own.
    let start = size.div_ceil(4096) * 4096;
    for (at, to) in far {
        let distance = i32::try_from(start as i64 + to - (head as i64 + at as i64 + 4)).expect("a program is smaller than 2 GB");
        code[at..at + 4].copy_from_slice(&distance.to_le_bytes());
    }
    let mut out = b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0".to_vec();
    let mut n = |value: u64, bytes: usize| out.extend(&value.to_le_bytes()[..bytes]);
    // ELF header: position independent, x86-64, starts right after the headers, two or three parts, no sections.
    for (value, bytes) in [(3, 2), (62, 2), (1, 4), (head, 8), (64, 8), (0, 8), (0, 4), (64, 2), (56, 2), (parts, 2), (64, 2), (0, 2), (0, 2)] {
        n(value, bytes);
    }
    // Part 1: this whole file, to read and run. Part 2: the stack, to read and write only. Part 3: memory for arrays, all 0.
    for part in [[1, 5, 0, 0, 0, size, size, 4096], [0x6474e551, 6, 0, 0, 0, 0, 0, 16], [1, 6, 0, start, start, 0, memory, 4096]].into_iter().take(parts as usize) {
        for (i, value) in part.into_iter().enumerate() {
            n(value, if i < 2 { 4 } else { 8 });
        }
    }
    out.extend(code);
    Ok(out)
}
