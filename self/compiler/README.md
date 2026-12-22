# The first whole compiler in ArcProof

On 2026-12-22 the first programs went all the way through a compiler that is written in ArcProof: text, tokens, tree, types, conditions,
prover, checker, machine code. It is 14,796 lines, and every one of its functions is proven never to read outside an array, never to
overflow and always to end. That was proven with the repaired arrays. It does not say that the compiler is right: for that it is
compared with the Rust version.

```
fn main() {
  let speed: u16 = 1200;
  print(speed + 34);
}
```

The program that comes out has the same bytes as the one from the Rust version.

## What it can do

Tried on 32 small programs, next to the Rust version:

| Result | Programs |
|---|---|
| The same program, byte for byte | 6 |
| The same error at the same place | 12 |
| Not yet: refused, although the Rust version builds it or names another error | 14 |
| Accepted, although it is wrong | 0 |

It knows whole numbers, `let`, plus, contracts and `print`. Minus and products, calls with more than the simplest contracts, `if`,
`while` and arrays mostly stop it still. What it does not know it refuses; it never skips a question.

It cannot compile itself yet. That is the goal, see [TODO.md](../../TODO.md).

## Building it

It needs arrays, texts and files, which are not merged into `src` yet. So the version in this repository refuses it for now. With them:

```
arcproof build main.arcp -o arc
./arc build tests/5-speed.arcp speed
```

`arc` ends with 0 when all is proven, 1 when something is false, 2 for a text that is not ArcProof, 3 when it does not know, and 70 when
one of its tables is full. Errors have the same numbers as in SPEC.md, without words for now: `3:11: error 301`.

## The files

| Files | Part |
|---|---|
| `p_*.arcp` | Tokens, words and tree |
| `t_types.arcp` | Types |
| `c_conditions.arcp` | What has to be proven |
| `s_*.arcp` | The prover. Nothing trusts it |
| `k_checker.arcp`, `question.arcp` | The checker, and that it was asked the right question |
| `w_*.arcp` | Machine code and the finished file |
| `main.arcp`, `bridge.arcp`, `usage.arcp` | What holds the parts together |

The letters in front keep the names of the parts apart. The lexer and the checker are also in the folder above, as single files.
