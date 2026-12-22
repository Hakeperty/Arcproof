//! Writes a proven program as Rust, to compare its results and speed with those of our own machine code. Only for tests.
//!
//! No text of the user reaches the output as it is: names consist of letters, digits and `_` and get a prefix, numbers are
//! printed from their value, and every other character of a text is written as its number.

use arcproof::ast::*;
use std::fmt::Write;

fn text(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        if c.is_ascii_alphanumeric() || c == ' ' { out.push(c) } else { write!(out, "\\u{{{:x}}}", c as u32).unwrap() }
    }
    out + "\""
}

fn expr(e: &Expr) -> String {
    match &e.kind {
        ExprKind::Num(n) => format!("({n}{})", e.ty),
        ExprKind::Bool(b) => b.to_string(),
        ExprKind::Name(n) => format!("v_{n}"),
        ExprKind::Neg(a) => format!("(-{})", expr(a)),
        ExprKind::Not(a) => format!("(!{})", expr(a)),
        ExprKind::Two(op, a, b) => {
            let op = match op {
                Op::And => "&&",
                Op::Or => "||",
                Op::Implies => unreachable!("only in contracts"),
                op => op.text(),
            };
            format!("({} {op} {})", expr(a), expr(b))
        }
        ExprKind::Call(n, args) => format!("f_{n}({})", args.iter().map(expr).collect::<Vec<_>>().join(", ")),
        ExprKind::If(t, a, b) => format!("(if {} {{ {} }} else {{ {} }})", expr(t), expr(a), expr(b)),
        ExprKind::As(a, ty) => format!("({} as {ty})", expr(a)),
    }
}

fn block(b: &Block, indent: usize, out: &mut String) {
    let pad = "    ".repeat(indent);
    for s in b {
        match &s.kind {
            StmtKind::Let { name, mutable, value, .. } => {
                writeln!(out, "{pad}let {}v_{name}: {} = {};", if *mutable { "mut " } else { "" }, value.ty, expr(value))
            }
            StmtKind::Set(name, value) => writeln!(out, "{pad}v_{name} = {};", expr(value)),
            StmtKind::If(test, then, other) => {
                writeln!(out, "{pad}if {} {{", expr(test)).unwrap();
                block(then, indent + 1, out);
                if !other.is_empty() {
                    writeln!(out, "{pad}}} else {{").unwrap();
                    block(other, indent + 1, out);
                }
                writeln!(out, "{pad}}}")
            }
            StmtKind::While { test, body, .. } => {
                writeln!(out, "{pad}while {} {{", expr(test)).unwrap();
                block(body, indent + 1, out);
                writeln!(out, "{pad}}}")
            }
            StmtKind::Return(value) => writeln!(out, "{pad}return {};", expr(value)),
            StmtKind::Print(pieces) => {
                let parts: Vec<String> = pieces.iter().map(|p| match p { Piece::Text(t) => text(t), Piece::Value(e) => expr(e) }).collect();
                // `print!` would stop the program when nobody reads its output.
                writeln!(out, "{pad}let _ = std::io::Write::write_fmt(&mut std::io::stdout(), format_args!(\"{}\\n\", {}));", "{}".repeat(parts.len()), parts.join(", "))
            }
        }
        .unwrap();
    }
}

pub fn rust(program: &[Function]) -> String {
    let mut out = String::from("#![forbid(unsafe_code)]\n#![allow(warnings, arithmetic_overflow, unconditional_panic)]\n\n");
    for f in program {
        let params: Vec<String> = f.params.iter().map(|(n, ty, _)| format!("v_{n}: {ty}")).collect();
        match &f.result {
            Some((_, ty, _)) => writeln!(out, "\nfn f_{}({}) -> {ty} {{", f.name, params.join(", ")),
            None => writeln!(out, "\nfn main() {{"),
        }
        .unwrap();
        block(&f.body, 1, &mut out);
        out.push_str("}\n");
    }
    out
}
