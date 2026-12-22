# ArcProof

A small programming language where a program has to be proven before it compiles.

You write what a function promises. The compiler proves that the promise holds for every possible input, or shows an input
where it fails. Only a proven program becomes an executable.

```
// Keeps a number between two others.
fn clamp(x: i32, low: i32, high: i32) -> (r: i32)
  requires low <= high
  ensures  low <= r and r <= high
  ensures  (low <= x and x <= high) implies r == x
{
  if x < low { return low; }
  if x > high { return high; }
  return x;
}

fn main() {
  print("500 becomes ", clamp(500, 0, 255));
}
```

And this is what happens to a wrong one:

```
$ arcproof check examples/wrong.arcp
examples/wrong.arcp:5:13: AP0301 `a + b` may not fit i32
     5 |   return (a + b) / 2;
       |             ^
    for example when a = -2147483648, b = -1
    i32 goes from -2147483648 to 2147483647. Write `a as i64 + b as i64` to calculate in i64
not proven
```

## Try it

You need [Rust](https://rustup.rs) to build ArcProof itself. Programs written in ArcProof do not need it.

```
cargo build --release
target/release/arcproof check examples/clamp.arcp
target/release/arcproof run examples/clamp.arcp
target/release/arcproof run examples/change.arcp 287
target/release/arcproof run examples/files/parcel.arcp 300 200 90
```

| Command | What it does |
|---|---|
| `arcproof check file.arcp` | Proves the program, or says what is wrong |
| `arcproof build file.arcp -o program` | Also makes an executable |
| `arcproof run file.arcp 1 2` | Also starts it, here with 1 and 2 as the inputs of `main` |
| `arcproof library math` | Shows the library that comes with it |

## What works today

This is an early version. It has whole numbers of fixed sizes, `bool`, `if`, `while`, functions, contracts, `print`, inputs for `main`,
constants and arrays, programs of more than one file (`use "shapes.arcp";`) and a small proven library (`use math;`). It does not
have structs or recursion yet. [TODO.md](TODO.md) lists what is left until the compiler is written in ArcProof itself. `check` works on any system that Rust supports; `build` and `run` need Linux on x86-64.

## What a proof does not say

- It says that the code keeps its contract, not that the contract is what you meant.
- A right program can be refused when the proof takes more work than the limit allows.
- The compiler itself is tested, not proven. [SPEC.md](SPEC.md) lists the parts you have to trust.

## How it stays honest

The part that searches for proofs is not trusted. It has to hand over a proof that a small separate checker
(`src/kernel.rs`) goes through step by step. There is no way to skip a proof or to assume something without one.

[SPEC.md](SPEC.md) defines the whole language. ArcProof is not open source: see [LICENSE](LICENSE). Programs you write in it are yours.
