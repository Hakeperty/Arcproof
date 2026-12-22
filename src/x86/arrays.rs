//! The part of x86.rs that is about arrays. Trusted.
//!
//! An array is a value: `b = a` gives b its own elements. Each `let` with an array has a place of its own in memory that the
//! system gives when the program starts, not on the stack, so a large one cannot break it. A function never calls itself, so
//! one place for each is enough. An input is passed as the address of its elements, which the function cannot change.
//!
//! Most functions that change an array start with `let mut r = a;` and end with `return r;`. When nothing looks at `a` after
//! that `let`, r is made in the place of a, and the caller gives an array that nobody else looks at (`in_place`). For `x = f(x)`
//! that is x itself, so nothing is copied. Whatever such a function returns, it puts it in that place.

use super::*;
use crate::forall::needs;

/// Where the elements of an array are.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Place {
    /// So many bytes into the memory for arrays.
    Own(i64),
    /// The address is this far from rbp.
    Given(i32),
}

const RAX: u8 = 0;
const RDX: u8 = 2;
const RSI: u8 = 6;
const RDI: u8 = 7;

fn width(ty: Ty) -> i64 {
    match ty { Ty::Bool => 1, Ty::Num(_, bits) => bits as i64 / 8, _ => unreachable!("an array holds no arrays") }
}

/// The type of an element, how many there are, and the bytes of all.
fn shape(ty: Ty) -> (Ty, i64, i64) {
    let Ty::Array(of, Length::Fixed(n)) = ty else { unreachable!("every array has a fixed length here") };
    (of.ty(), n as i64, n as i64 * width(of.ty()))
}

pub(super) fn is_array(e: &Expr) -> bool {
    matches!(e.ty, Ty::Array(..))
}

fn is_name(e: &Expr, name: &str) -> bool {
    matches!(&e.kind, ExprKind::Name(n) if n == name)
}

/// Every expression in a block, not those in contracts.
fn each<'a>(b: &'a [Stmt], f: &mut dyn FnMut(&'a Stmt, &'a Expr)) {
    for s in b {
        match &s.kind {
            StmtKind::Let { value, .. } | StmtKind::Set(_, value) | StmtKind::Return(value) => f(s, value),
            StmtKind::Put(_, i, value) => { f(s, i); f(s, value) }
            StmtKind::If(t, x, y) => { f(s, t); each(x, f); each(y, f) }
            StmtKind::While { test, body, .. } => { f(s, test); each(body, f) }
            StmtKind::Print(ps) => ps.iter().for_each(|p| if let Piece::Value(e) = p { f(s, e) }),
        }
    }
}

/// Are the elements of this array looked at or changed anywhere in the block? Its length is known without them.
fn needed(b: &[Stmt], name: &str) -> bool {
    let mut yes = false;
    each(b, &mut |s, e| yes |= needs(e, name).is_some() || matches!(&s.kind, StmtKind::Put(n, ..) if n == name));
    yes
}

/// How many times a name is made in the block. It can be made again when the block that it was in has ended.
fn made(b: &Block, name: &str) -> usize {
    b.iter().map(|s| match &s.kind {
        StmtKind::Let { name: n, .. } => (n == name) as usize,
        StmtKind::If(_, x, y) => made(x, name) + made(y, name),
        StmtKind::While { body, .. } => made(body, name),
        StmtKind::Set(..) | StmtKind::Put(..) | StmtKind::Return(_) | StmtKind::Print(_) => 0,
    }).sum()
}

/// `let mut r = a;` at the start of a function that gives r back, where `a` is an input: which one, r, and what comes after it.
fn changes(f: &Function) -> Option<(usize, &str, &[Stmt])> {
    let mut returned = false;
    f.body.iter().enumerate().find_map(|(at, s)| {
        let StmtKind::Let { name, value, .. } = &s.kind else { return None };
        let i = f.params.iter().position(|p| is_name(value, &p.0) && is_array(value))?;
        each(&f.body, &mut |s, e| returned |= matches!(s.kind, StmtKind::Return(_)) && is_name(e, name));
        returned.then_some((i, name.as_str(), &f.body[at + 1..]))
    })
}

/// Which input a function can change in its place, and the name that it has then.
pub(super) fn in_place(f: &Function) -> Option<(usize, &str)> {
    let (i, name, after) = changes(f)?;
    // With another array of the same name, it would not be clear which of them is in that place.
    (made(&f.body, name) == 1 && f.result.as_ref()?.1 == f.params[i].1 && !needed(after, &f.params[i].0)).then_some((i, name))
}

/// Why a function that changes an input has to copy all of it in every call: the input, and the place that needs the old one or
/// makes another array with the same name. Only for a remark.
pub fn copied(f: &Function) -> Option<(usize, Pos, bool)> {
    let (i, name, after) = changes(f)?;
    if in_place(f).is_some() {
        return None;
    }
    let mut at = None;
    each(after, &mut |_, e| at = at.or(needs(e, &f.params[i].0)));
    if let Some(p) = at {
        return Some((i, p, true));
    }
    let mut all = Vec::new();
    fn lets(b: &[Stmt], name: &str, out: &mut Vec<Pos>) {
        for s in b {
            match &s.kind {
                StmtKind::Let { name: n, .. } if n == name => out.push(s.pos),
                StmtKind::If(_, x, y) => { lets(x, name, out); lets(y, name, out) }
                StmtKind::While { body, .. } => lets(body, name, out),
                _ => {}
            }
        }
    }
    lets(&f.body, name, &mut all);
    let own = f.body.len() - after.len() - 1;
    Some((i, all.into_iter().find(|p| *p != f.body[own].pos)?, false))
}

impl<'a> Writer<'a> {
    /// Memory for an array.
    fn space(&mut self, bytes: i64) -> Place {
        let at = self.memory;
        self.memory += (bytes + 7) / 8 * 8;
        Place::Own(at)
    }

    fn address(&mut self, p: Place, reg: u8) {
        match p {
            Place::Own(at) => {
                self.c.put(&[0x48, 0x8D, 0x05 + 8 * reg]); // lea reg, [memory + at]
                self.far.push((self.c.bytes.len(), at));
                self.c.put(&[0; 4]);
            }
            Place::Given(at) => self.c.put32(&[0x48, 0x8B, 0x85 + 8 * reg], at), // mov reg, [rbp + at]
        }
    }

    /// The bytes of an array that is known now. The same constant is there once.
    fn table(&mut self, name: Option<&'a str>, e: &'a Expr) -> Label {
        if let Some(l) = name.and_then(|n| self.tables.get(n)) {
            return *l;
        }
        let (of, n, _) = shape(e.ty);
        let bytes = |e: &Expr| bits(e).expect("a constant is known").to_le_bytes()[..width(of) as usize].to_vec();
        let (there, size) = (self.data.iter().map(|d| d.1.len() as i64).sum::<i64>(), n as i64 * width(of) as i64);
        let data = match &e.kind {
            // Together more than a program can have. The size alone counts, for `program` to refuse it, and no memory is taken.
            _ if there + size > super::MOST => { self.memory += size; Vec::new() }
            ExprKind::List(all) => all.iter().flat_map(bytes).collect(),
            ExprKind::Fill(v, _) => bytes(v).repeat(n as usize),
            _ => unreachable!("only an array is made here"),
        };
        let l = self.c.label();
        self.data.push((l, data));
        name.map(|n| self.tables.insert(n, l));
        l
    }

    /// The address of an array that has a name.
    fn address_of(&mut self, e: &'a Expr, reg: u8) {
        match &e.kind {
            ExprKind::Name(n) => self.address(self.arrays[n.as_str()], reg),
            ExprKind::Const(n, v) => {
                let l = self.table(Some(n), v);
                self.c.to(&[0x48, 0x8D, 0x05 + 8 * reg], l);
            }
            _ => unreachable!("only a name has a place"),
        }
    }

    fn has_name(e: &Expr) -> bool {
        matches!(e.kind, ExprKind::Name(_) | ExprKind::Const(..))
    }

    /// Copy an array from rsi.
    fn copy(&mut self, to: Place, bytes: i64) {
        self.address(to, RDI);
        self.c.put32(&[0xB9], bytes as i32); // mov ecx, n
        self.c.put(&[0xF3, 0xA4]); // rep movsb
    }

    /// Work out an array and leave its elements at `to`. Nothing in `e` looks at `to`, except as the array that is changed.
    fn array_into(&mut self, e: &'a Expr, to: Place) {
        let (of, n, bytes) = shape(e.ty);
        match &e.kind {
            ExprKind::Name(_) | ExprKind::Const(..) => {
                if matches!(&e.kind, ExprKind::Name(n) if self.arrays[n.as_str()] == to) {
                    return;
                }
                self.address_of(e, RSI);
                self.copy(to, bytes);
            }
            ExprKind::List(all) if all.iter().all(|x| bits(x).is_some()) => {
                let l = self.table(None, e);
                self.c.to(&[0x48, 0x8D, 0x35], l); // lea rsi, [table]
                self.copy(to, bytes);
            }
            ExprKind::List(all) => {
                for (i, x) in all.iter().enumerate() {
                    self.expr(x);
                    self.address(to, RDX);
                    self.c.put32(&[0xB9], i as i32); // mov ecx, i
                    self.store(of);
                }
            }
            ExprKind::Fill(v, _) => {
                self.expr(v);
                self.address(to, RDI);
                self.c.put32(&[0xB9], n as i32);
                // rep stos of al, ax, eax or rax
                self.c.put(match width(of) { 1 => &[0xF3, 0xAA], 2 => &[0x66, 0xF3, 0xAB], 4 => &[0xF3, 0xAB], _ => &[0xF3, 0x48, 0xAB] });
            }
            ExprKind::If(test, a, b) => {
                let (no, end) = (self.c.label(), self.c.label());
                self.expr(test);
                self.c.put(TEST_RAX);
                self.c.to(JUMP_IF_ZERO, no);
                self.array_into(a, to);
                self.c.to(JUMP, end);
                self.c.here(no);
                self.array_into(b, to);
                self.c.here(end);
            }
            ExprKind::Call(f, args) => {
                let changed = self.in_place.get(f.as_str()).copied();
                self.call(f, args, Some(to));
                if changed.is_none() {
                    self.c.put(&[0x48, 0x89, 0xC6]); // mov rsi, rax
                    self.copy(to, bytes);
                }
            }
            _ => unreachable!("nothing else gives an array"),
        }
    }

    /// Leaves the address of an array in rax.
    pub(super) fn array(&mut self, e: &'a Expr) {
        if Self::has_name(e) {
            return self.address_of(e, RAX);
        }
        let to = self.space(shape(e.ty).2);
        self.array_into(e, to);
        self.address(to, RAX);
    }

    /// Call a function. `to`: where an array that it gives has to be; it is only there when the function works in place, and
    /// otherwise rax has its address, which is good until that function is called again.
    pub(super) fn call(&mut self, f: &'a str, args: &'a [Expr], to: Option<Place>) {
        let changed = self.in_place.get(f).copied();
        // The last one first, so that the first one is nearest to the called function.
        // Expressions change nothing, so nobody can see the order.
        for (i, a) in args.iter().enumerate().rev() {
            if Some(i) == changed {
                let to = to.expect("a function that works in place gives an array");
                self.array_into(a, to);
                self.address(to, RAX);
            } else if is_array(a) {
                self.array(a);
            } else {
                self.expr(a);
            }
            self.c.put(PUSH_RAX);
        }
        self.c.to(CALL, self.functions[f]);
        self.c.put32(&[0x48, 0x81, 0xC4], 8 * args.len() as i32); // add rsp, n
    }

    /// Stop unless the place in rax (0) or rcx (1) is inside. Below 0 is a very large number here.
    fn inside(&mut self, reg: u8, n: i64) {
        self.c.put32(&[0x48, 0x81, 0xF8 + reg], n as i32); // cmp reg, n
        self.c.to(&[0x0F, 0x83], self.stop); // jae
    }

    /// `a[i]`
    pub(super) fn element(&mut self, a: &'a Expr, i: &'a Expr) {
        let (of, n, _) = shape(a.ty);
        self.expr(i);
        self.inside(RAX, n);
        self.address_of(a, RDX);
        self.c.put(match of {
            Ty::Bool | Ty::Num(false, 8) => &[0x0F, 0xB6, 0x04, 0x02], // movzx eax, byte [rdx + rax]
            Ty::Num(true, 8) => &[0x48, 0x0F, 0xBE, 0x04, 0x02],
            Ty::Num(false, 16) => &[0x0F, 0xB7, 0x04, 0x42],
            Ty::Num(true, 16) => &[0x48, 0x0F, 0xBF, 0x04, 0x42],
            Ty::Num(false, 32) => &[0x8B, 0x04, 0x82],
            Ty::Num(true, 32) => &[0x48, 0x63, 0x04, 0x82],
            _ => &[0x48, 0x8B, 0x04, 0xC2],
        });
    }

    /// Put rax in element rcx of the array at rdx.
    fn store(&mut self, of: Ty) {
        self.c.put(match width(of) {
            1 => &[0x88, 0x04, 0x0A], // mov [rdx + rcx], al
            2 => &[0x66, 0x89, 0x04, 0x4A],
            4 => &[0x89, 0x04, 0x8A],
            _ => &[0x48, 0x89, 0x04, 0xCA],
        });
    }

    /// `a[i] = value;`
    pub(super) fn put_element(&mut self, name: &'a str, i: &'a Expr, value: &'a Expr) {
        let (place, ty) = (self.arrays[name], self.types[name]);
        let (of, n, _) = shape(ty);
        self.expr(i);
        self.c.put(PUSH_RAX);
        self.expr(value);
        self.c.put(&[0x59]); // pop rcx
        self.inside(1, n);
        self.address(place, RDX);
        self.store(of);
    }

    /// The inputs that are arrays, and which name is made in the place of one.
    pub(super) fn start_arrays(&mut self, f: &'a Function) {
        self.arrays.clear();
        self.types.clear();
        for (n, ty, _) in f.params.iter().filter(|p| matches!(p.1, Ty::Array(..))) {
            self.arrays.insert(n, Place::Given(self.places[n.as_str()]));
            self.types.insert(n, *ty);
        }
        self.body = Some(&f.body);
        let place = in_place(f);
        self.changed = place.map(|(i, _)| f.params[i].0.as_str());
        self.same = place.map(|(i, name)| (name, self.arrays[f.params[i].0.as_str()]));
    }

    pub(super) fn let_array(&mut self, name: &'a str, value: &'a Expr) {
        self.types.insert(name, value.ty);
        match self.same {
            Some((n, p)) if n == name => { self.arrays.insert(name, p); }
            // Only contracts talk about it.
            _ if !needed(self.body.expect("a function has a body"), name) => {}
            _ => {
                let to = self.space(shape(value.ty).2);
                self.array_into(value, to);
                self.arrays.insert(name, to);
            }
        }
    }

    /// Leaves the address of what a function returns in rax.
    pub(super) fn return_array(&mut self, value: &'a Expr) {
        let Some((name, to)) = self.same else { return self.array(value) };
        // The input and the name that is made of it are both there.
        let input = self.changed.expect("it is an input that is changed");
        self.replace(&[name, input], value, to);
        self.address(to, RAX);
    }

    pub(super) fn set_array(&mut self, name: &'a str, value: &'a Expr) {
        // Nothing looks at an array that has no place.
        let Some(to) = self.arrays.get(name).copied() else { return };
        self.replace(&[name], value, to);
    }

    /// Put an array where these names have theirs.
    fn replace(&mut self, names: &[&str], value: &'a Expr, to: Place) {
        let needed = |e: &Expr| names.iter().any(|n| needs(e, n).is_some());
        let is = |e: &Expr| names.iter().any(|n| is_name(e, n));
        // `x = f(x)`, where nothing else that is given to f is x.
        let itself = matches!(&value.kind, ExprKind::Call(f, args) if self.in_place.get(f.as_str()).is_some_and(|c| {
            args.iter().enumerate().all(|(i, a)| if i == *c { is(a) } else { !needed(a) })
        }));
        if itself || is(value) || !needed(value) {
            return self.array_into(value, to);
        }
        let near = self.space(shape(value.ty).2);
        self.array_into(value, near);
        self.address(near, RSI);
        self.copy(to, shape(value.ty).2);
    }
}
