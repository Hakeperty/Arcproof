//! Before machine code is written, a function that takes arrays of any length is made once for each length that the program
//! calls it with. After that every array has a length that is known, and so has the memory it needs. Trusted.

use crate::ast::*;
use std::collections::HashMap;

/// No program written by a person comes near this.
const MOST: usize = 5000;

fn open(f: &Function) -> bool {
    f.params.iter().any(|p| matches!(p.1, Ty::Array(_, Length::Of(_))))
}

fn length(n: Length, of: &[u64]) -> Length {
    match n { Length::Of(i) => Length::Fixed(of[i]), n => n }
}

fn ty(t: &mut Ty, of: &[u64]) {
    if let Ty::Array(_, n) = t { *n = length(*n, of) }
}

struct Maker<'a> {
    from: HashMap<&'a str, &'a Function>,
    names: HashMap<(String, Vec<u64>), String>,
    /// Still to be made: which function, its lengths, and its new name.
    left: Vec<(&'a Function, Vec<u64>, String)>,
}

impl Maker<'_> {
    fn expr(&mut self, e: &mut Expr, of: &[u64]) {
        ty(&mut e.ty, of);
        match &mut e.kind {
            ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Name(_) | ExprKind::Const(..) => {}
            ExprKind::Neg(a) | ExprKind::Not(a) | ExprKind::As(a, _) | ExprKind::Len(a) => self.expr(a, of),
            ExprKind::Two(_, a, b) | ExprKind::At(a, b) => { self.expr(a, of); self.expr(b, of) }
            ExprKind::If(t, a, b) => [t, a, b].into_iter().for_each(|e| self.expr(e, of)),
            ExprKind::List(all) => all.iter_mut().for_each(|e| self.expr(e, of)),
            ExprKind::Fill(v, n) => { self.expr(v, of); *n = length(*n, of) }
            ExprKind::Forall(..) => unreachable!("only in contracts"),
            ExprKind::Call(name, args) => {
                args.iter_mut().for_each(|a| self.expr(a, of));
                let g = self.from[name.as_str()];
                if open(g) {
                    let mine: Vec<u64> = args.iter().map(|a| match a.ty { Ty::Array(_, Length::Fixed(n)) => n, _ => 0 }).collect();
                    let new = mine.iter().fold(name.clone(), |s, n| format!("{s} {n}"));
                    if self.names.insert((name.clone(), mine.clone()), new.clone()).is_none() {
                        self.left.push((g, mine, new.clone()));
                    }
                    *name = new;
                }
            }
        }
    }

    fn block(&mut self, b: &mut Block, of: &[u64]) {
        for s in b {
            match &mut s.kind {
                StmtKind::Let { value, .. } | StmtKind::Set(_, value) | StmtKind::Return(value) => self.expr(value, of),
                StmtKind::Put(_, i, value) => { self.expr(i, of); self.expr(value, of) }
                StmtKind::If(t, a, b) => { self.expr(t, of); self.block(a, of); self.block(b, of) }
                StmtKind::While { test, body, .. } => { self.expr(test, of); self.block(body, of) }
                StmtKind::Print(pieces) => pieces.iter_mut().for_each(|p| if let Piece::Value(e) = p { self.expr(e, of) }),
            }
        }
    }
}

/// The program with only fixed lengths. A function of any length that nothing calls is left out. None: it would get too long.
pub fn fixed(program: &[Function]) -> Option<Vec<Function>> {
    let mut m = Maker { from: program.iter().map(|f| (f.name.as_str(), f)).collect(), names: HashMap::new(), left: Vec::new() };
    m.left = program.iter().rev().filter(|f| !open(f)).map(|f| (f, Vec::new(), f.name.clone())).collect();
    let mut out = Vec::new();
    while let Some((f, of, name)) = m.left.pop() {
        // Contracts are proven and not needed any more, but what `main` requires is code: the program checks it when it starts.
        let requires = if f.name == "main" { f.requires.clone() } else { Vec::new() };
        let mut f = Function { name, requires, ensures: Vec::new(), ..f.clone() };
        f.requires.iter_mut().for_each(|r| m.expr(r, &of));
        f.params.iter_mut().map(|p| &mut p.1).chain(f.result.as_mut().map(|r| &mut r.1)).for_each(|t| ty(t, &of));
        m.block(&mut f.body, &of);
        out.push(f);
        if out.len() > MOST {
            return None;
        }
    }
    Some(out)
}
