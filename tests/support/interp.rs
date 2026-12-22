//! Runs a program from its tree, checking everything that a proof promises. Only for tests: it is the second opinion on
//! vcgen.rs and emit.rs, so it shares no code with them.

use arcproof::ast::*;
use std::collections::HashMap;

/// What went wrong: the error code that the compiler should have given, and where.
pub type Failure = (&'static str, Pos);

pub struct Machine<'a> {
    pub functions: HashMap<&'a str, &'a Function>,
    pub printed: String,
    /// A contract used a number beyond 128 bits, which this interpreter cannot hold, so its answer says nothing.
    pub too_big: bool,
    /// How many passes loops may still make. A proven loop ends, but that can take years.
    pub passes: u64,
    /// The arrays. In a name an array is its number here. Only the name that made it can change it.
    pub arrays: Vec<Vec<i128>>,
    /// How long the inputs of the running function are.
    lengths: Vec<usize>,
}

/// Not a failure of the program: the test does not want to wait longer.
pub const LONG: &str = "too long";

pub type Names = Vec<(String, i128)>;

fn limits(ty: Ty) -> (i128, i128) {
    match ty {
        Ty::Num(true, 8) => (i8::MIN as i128, i8::MAX as i128),
        Ty::Num(true, 16) => (i16::MIN as i128, i16::MAX as i128),
        Ty::Num(true, 32) => (i32::MIN as i128, i32::MAX as i128),
        Ty::Num(true, 64) => (i64::MIN as i128, i64::MAX as i128),
        Ty::Num(false, 8) => (0, u8::MAX as i128),
        Ty::Num(false, 16) => (0, u16::MAX as i128),
        Ty::Num(false, 32) => (0, u32::MAX as i128),
        Ty::Num(false, 64) => (0, u64::MAX as i128),
        _ => (0, 1),
    }
}

fn fits(n: i128, ty: Ty, code: &'static str, pos: Pos) -> Result<i128, Failure> {
    let (lo, hi) = limits(ty);
    if lo <= n && n <= hi { Ok(n) } else { Err((code, pos)) }
}

impl<'a> Machine<'a> {
    pub fn new(program: &'a [Function]) -> Self {
        Machine { functions: program.iter().map(|f| (f.name.as_str(), f)).collect(), printed: String::new(), too_big: false, passes: 100_000, arrays: Vec::new(), lengths: Vec::new() }
    }

    pub fn array(&mut self, all: Vec<i128>) -> i128 {
        self.arrays.push(all);
        self.arrays.len() as i128 - 1
    }

    /// A new array with the same elements, for a name of its own.
    fn own(&mut self, v: i128, ty: Ty) -> i128 {
        if matches!(ty, Ty::Array(..)) { let all = self.arrays[v as usize].clone(); self.array(all) } else { v }
    }

    fn place(&self, a: i128, i: i128, pos: Pos) -> Result<usize, Failure> {
        if 0 <= i && i < self.arrays[a as usize].len() as i128 { Ok(i as usize) } else { Err(("AP0311", pos)) }
    }

    /// Is the test true for all values of the names?
    fn all(&mut self, bound: &[(String, Expr, Expr)], test: &Expr, names: &mut Names) -> Result<bool, Failure> {
        let Some(((n, lo, hi), rest)) = bound.split_first() else { return Ok(self.eval(test, names, true)? == 1) };
        let (lo, hi) = (self.eval(lo, names, true)?, self.eval(hi, names, true)?);
        if hi - lo > 20_000 {
            self.too_big = true;
            return Ok(true);
        }
        for i in lo..hi {
            names.push((n.clone(), i));
            let is = self.all(rest, test, names)?;
            names.pop();
            if !is {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn eval(&mut self, e: &Expr, names: &Names, contract: bool) -> Result<i128, Failure> {
        let sized = |n: i128| if contract { Ok(n) } else { fits(n, e.ty, "AP0301", e.pos) };
        Ok(match &e.kind {
            ExprKind::Num(n) => n.to_string().parse().unwrap(),
            ExprKind::Bool(b) => *b as i128,
            ExprKind::Name(n) => names.iter().rev().find(|x| x.0 == *n).unwrap().1,
            ExprKind::Neg(a) => sized(-self.eval(a, names, contract)?)?,
            ExprKind::Not(a) => 1 - self.eval(a, names, contract)?,
            ExprKind::If(t, a, b) => { let way = if self.eval(t, names, contract)? == 1 { a } else { b }; self.eval(way, names, contract)? }
            // Only from a one-line function that a contract calls: its numbers have no size there.
            ExprKind::As(a, _) if contract => self.eval(a, names, true)?,
            ExprKind::As(a, ty) => fits(self.eval(a, names, contract)?, *ty, "AP0305", e.pos)?,
            ExprKind::Two(op, a, b) => {
                let x = self.eval(a, names, contract)?;
                match (op, x) {
                    (Op::And, 0) => return Ok(0),
                    (Op::Or, 1) | (Op::Implies, 0) => return Ok(1),
                    _ => {}
                }
                let y = self.eval(b, names, contract)?;
                match op {
                    Op::Add => sized(x + y)?,
                    Op::Sub => sized(x - y)?,
                    Op::Mul => sized(x.checked_mul(y).or_else(|| { self.too_big |= contract; None }).ok_or(("AP0301", e.pos))?)?,
                    Op::Div | Op::Rem if y == 0 => return Err(("AP0306", e.pos)),
                    Op::Div => sized(x / y)?,
                    Op::Rem => { sized(x / y)?; x % y }
                    Op::Eq => (x == y) as i128,
                    Op::Ne => (x != y) as i128,
                    Op::Lt => (x < y) as i128,
                    Op::Le => (x <= y) as i128,
                    Op::Gt => (x > y) as i128,
                    Op::Ge => (x >= y) as i128,
                    Op::And | Op::Or | Op::Implies => y,
                }
            }
            ExprKind::Const(_, v) => self.eval(v, names, contract)?,
            ExprKind::At(a, i) => {
                let (a, i) = (self.eval(a, names, contract)?, self.eval(i, names, contract)?);
                self.arrays[a as usize][self.place(a, i, e.pos)?]
            }
            ExprKind::Len(a) => { let a = self.eval(a, names, contract)?; self.arrays[a as usize].len() as i128 }
            ExprKind::List(all) => {
                let all = all.iter().map(|x| self.eval(x, names, contract)).collect::<Result<_, _>>()?;
                self.array(all)
            }
            ExprKind::Fill(v, n) => {
                let v = self.eval(v, names, contract)?;
                let n = match n { Length::Fixed(n) => *n as usize, Length::Of(i) => self.lengths[*i] };
                self.array(vec![v; n])
            }
            ExprKind::Forall(bound, test) => self.all(bound, test, &mut names.clone())? as i128,
            ExprKind::Call(n, args) => {
                let values = args.iter().map(|a| self.eval(a, names, contract)).collect::<Result<Vec<_>, _>>()?;
                let g = self.functions[n.as_str()];
                if contract {
                    let [Stmt { kind: StmtKind::Return(value), .. }] = &g.body[..] else { panic!("{n} is not one line") };
                    let inputs: Names = g.params.iter().map(|p| p.0.clone()).zip(values).collect();
                    // What is wrong in it is wrong at the call: there the values come from.
                    return self.for_inputs(g, &inputs, |m| m.eval(value, &inputs, true)).map_err(|(code, _)| (code, e.pos));
                }
                if !self.allows(g, &values) {
                    return Err(("AP0302", e.pos));
                }
                self.call(g, &values)?
            }
        })
    }

    pub fn allows(&mut self, f: &Function, args: &[i128]) -> bool {
        let names: Names = f.params.iter().map(|p| p.0.clone()).zip(args.iter().copied()).collect();
        self.for_inputs(f, &names, |m| f.requires.iter().all(|r| m.eval(r, &names, true) == Ok(1)))
    }

    /// With the lengths of these inputs, for something that is written in this function.
    fn for_inputs<T>(&mut self, f: &Function, inputs: &Names, go: impl FnOnce(&mut Self) -> T) -> T {
        let lengths = f.params.iter().zip(inputs).map(|(p, a)| if matches!(p.1, Ty::Array(..)) { self.arrays[a.1 as usize].len() } else { 0 }).collect();
        let outside = std::mem::replace(&mut self.lengths, lengths);
        let out = go(self);
        self.lengths = outside;
        out
    }

    pub fn call(&mut self, f: &Function, args: &[i128]) -> Result<i128, Failure> {
        let inputs: Names = f.params.iter().map(|p| p.0.clone()).zip(args.iter().copied()).collect();
        let before = self.arrays.len();
        let mut r = self.for_inputs(f, &inputs, |m| m.block(f, &f.body, &mut inputs.clone(), &inputs))?.unwrap_or(0);
        if matches!(f.result, Some((_, Ty::Array(..), _))) {
            let all = self.arrays[r as usize].clone();
            self.arrays.truncate(before);
            r = self.array(all);
        } else {
            self.arrays.truncate(before);
        }
        Ok(r)
    }

    /// The part of a contract that is false, if there is one.
    fn broken(&mut self, e: &Expr, names: &Names) -> Result<Option<Pos>, Failure> {
        if let ExprKind::Two(Op::And, a, b) = &e.kind {
            return match self.broken(a, names)? { None => self.broken(b, names), wrong => Ok(wrong) };
        }
        Ok((self.eval(e, names, true)? != 1).then_some(e.pos))
    }

    /// One time through a loop from these values. None: the condition is false. Otherwise what a `return` gave.
    pub fn pass(&mut self, f: &Function, s: &Stmt, names: &mut Names, inputs: &Names) -> Result<Option<Option<i128>>, Failure> {
        let StmtKind::While { test, invariants, decreases, body, .. } = &s.kind else { panic!("not a loop") };
        if self.eval(test, names, false)? == 0 {
            return Ok(None);
        }
        if self.passes == 0 {
            return Err((LONG, s.pos));
        }
        self.passes -= 1;
        let before = self.eval(decreases, names, true)?;
        if before < 0 {
            return Err(("AP0308", decreases.pos));
        }
        if let Some(r) = self.block(f, body, names, inputs)? {
            return Ok(Some(Some(r)));
        }
        for e in invariants {
            if let Some(pos) = self.broken(e, names)? {
                return Err(("AP0307", pos));
            }
        }
        if self.eval(decreases, names, true)? >= before {
            return Err(("AP0309", decreases.pos));
        }
        Ok(Some(None))
    }

    fn block(&mut self, f: &Function, block: &Block, names: &mut Names, inputs: &Names) -> Result<Option<i128>, Failure> {
        let outside = names.len();
        for s in block {
            match &s.kind {
                StmtKind::Let { name, value, .. } => { let v = self.eval(value, names, false)?; let v = self.own(v, value.ty); names.push((name.clone(), v)) }
                StmtKind::Put(name, i, value) => {
                    let (i, v) = (self.eval(i, names, false)?, self.eval(value, names, false)?);
                    let a = names.iter().find(|x| x.0 == *name).unwrap().1;
                    let i = self.place(a, i, s.pos)?;
                    self.arrays[a as usize][i] = v;
                }
                StmtKind::Set(name, value) => {
                    let v = self.eval(value, names, false)?;
                    let v = self.own(v, value.ty);
                    names.iter_mut().find(|x| x.0 == *name).unwrap().1 = v;
                }
                StmtKind::If(test, then, other) => {
                    let way = if self.eval(test, names, false)? == 1 { then } else { other };
                    if let Some(r) = self.block(f, way, names, inputs)? {
                        return Ok(Some(r));
                    }
                }
                StmtKind::While { invariants, .. } => {
                    for e in invariants {
                        if let Some(pos) = self.broken(e, names)? {
                            return Err(("AP0310", pos));
                        }
                    }
                    while let Some(r) = self.pass(f, s, names, inputs)? {
                        if r.is_some() {
                            return Ok(r);
                        }
                    }
                }
                StmtKind::Return(value) => {
                    let v = self.eval(value, names, false)?;
                    let mut said = inputs.clone();
                    said.push((f.result.as_ref().unwrap().0.clone(), v));
                    for x in &f.ensures {
                        if self.eval(x, &said, true)? != 1 {
                            return Err(("AP0303", s.pos));
                        }
                    }
                    return Ok(Some(v));
                }
                StmtKind::Print(pieces) => {
                    for p in pieces {
                        let t = match p {
                            Piece::Text(t) => t.clone(),
                            Piece::Value(e) => match (self.eval(e, names, false)?, e.ty) {
                                (n, Ty::Bool) => (n == 1).to_string(),
                                (n, _) => n.to_string(),
                            },
                        };
                        self.printed.push_str(&t);
                    }
                    self.printed.push('\n');
                }
            }
        }
        names.truncate(outside);
        Ok(None)
    }
}
