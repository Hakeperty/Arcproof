# ArcProof

A small programming language where a program has to be proven before it is built. The compiler is written in ArcProof and builds itself.

You write what a function promises. The compiler proves that the promise holds for every possible input. If it cannot, there is no
program.

```arcp file=clamp.arcp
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

This is what happens to a wrong one. The average of two numbers always fits, but `a + b` on the way to it may not:

```console
$ arcproof check examples/wrong.arcp
examples/wrong.arcp:5:13: AP0301 `a + b` may not fit i32
     5 |   return (a + b) / 2;
       |             ^
    for example when a = -2147483648, b = -1
    i32 goes from -2147483648 to 2147483647. Write `a as i64 + b as i64` to calculate in i64
not proven. `arcproof explain AP0301` says more
(ends with 1)
```

## Start

You need Linux on x86-64, and nothing else: no other compiler, no libraries. The finished compiler is `bootstrap/arcproof`.

```console
$ bootstrap/arcproof check examples/clamp.arcp
proven
$ bootstrap/arcproof run examples/clamp.arcp
500 becomes 255
-20 becomes 0
77 stays 77
$ bootstrap/arcproof build examples/clamp.arcp -o clamp
proven and built: clamp
```

A program checks its calculations and indexes once more while it runs, although they are proven. `build --fast` leaves that out, and the program is
faster. What you give up: if ArcProof itself has a mistake, the running program no longer notices it. [SPEC.md](SPEC.md) says more under "What `build` makes".

Then read [docs/learn.md](docs/learn.md). It goes step by step from a first function to loops, arrays and files.

## What "proven" means

For every function, and for every input that its `requires` allows:

- it keeps each promise that its `ensures` makes;
- no calculation leaves the range of its type, and nothing is divided by zero;
- every index is inside its array;
- every loop ends;
- every function that it calls gets what that function requires.

## What it does not mean

- **The contract can say something else than you meant.** A function that promises little is easily proven. `arcproof contract`
  shows an input for which a contract allows more than one answer. That can be right, or something was forgotten.
- **The compiler itself can have mistakes.** It is proven too, but only for the list above: it never uses an index outside an array, never
  overflows, and always ends. That it understands your program correctly, asks the right questions and writes the right machine code is
  tested, not proven. Some of those tests are still to be done: see [docs/compiler.md](docs/compiler.md).
- **A right program can be refused**, when no proof is found within the limits. Then the compiler says that it does not know. It never takes that for
  proven.
- It says nothing about how fast a program is, or whether the computer and its system do what they should.

Do not use it yet for anything that people's safety, money or data depend on.

## Building the compiler

The source is in `compiler/`. The compiler in `bootstrap/` proves it and builds it:

```console norun
$ bootstrap/arcproof build compiler/main.arcp -o arcproof
$ ./arcproof build compiler/main.arcp -o arcproof2
$ cmp arcproof arcproof2
```

Each build takes about half a minute and about 410 MB of memory. `cmp` says nothing when the two files are the same, byte for byte, and they have to
be. `bootstrap/SHA256.txt` has the checksum of the program in `bootstrap/`.

You have to trust that first program, as with every compiler that is written in its own language. This is how it was made: the first version
of ArcProof was written in Rust. It built the compiler in this repository, which then built itself twice. All three results were the same, byte
for byte. The Rust version is no longer part of this repository. It is kept as a second opinion, to compare new versions with.

## What works today

This is an early version.

| | |
|---|---|
| Works | `check`, `build`, `run` and `contract`, for programs of one or more files; `fmt`, `explain`, `library`; whole numbers up to 64 bits, `bool`, `if`, `while`, functions, contracts, constants, operations on the bits of unsigned numbers (`bit_and`, `bit_or`, `bit_xor`, `bit_not`, `shift_right`, and `shift_left` by a fixed amount), structs with rules, enums and `match`, arrays (also of structs and enums, and changed in place), texts, reading and writing files, starting other programs and talking to those of the same computer, a clock, inputs and an exit number for `main`, and a library for texts, numbers, sorting, searching, environment variables, dates, JSON, HTTP/1.1 heads, lists, queues, heaps, tables, text builders, UTF-8, base64, CSV, regular expressions, paths, command-line options, DNS and WebSocket messages, HTML escaping, number theory and graphs |
| Not there yet | structs with arrays in them, functions that give back an array of structs, recursion, `shift_left` by a variable, 128-bit numbers; remarks about weak contracts |
| Other machines | `build --target linux-arm64` writes programs for Linux on ARM64, for now only programs of whole numbers and `bool` (no arrays, texts or files); they are tested on GitHub's ARM64 machines. The compiler itself runs on Linux on x86-64 only. macOS and Windows: not yet |
| Limits | 2,200,000 bytes for all files of a program together; 1 GB for all its arrays together; Linux on x86-64 only |
| Slow | Most small programs are proven in less than a second. Some questions with products or `forall` take much longer |

## Where to find what

| | |
|---|---|
| [docs/learn.md](docs/learn.md) | The language step by step |
| [SPEC.md](SPEC.md) | Everything the language has, exactly |
| [docs/errors.md](docs/errors.md) | Each error code, with a wrong and a right program |
| [docs/compiler.md](docs/compiler.md) | The parts of the compiler, and which of them you have to trust |
| [TODO.md](TODO.md) | What is done and what comes next |
| `examples/` | Programs to read and try. Those in `examples/refused/` are wrong on purpose |
| [docs/library.md](docs/library.md) | The library: texts, numbers, sorting, searching, with an example for each function |
| `library/` | The library. Copy this folder beside your program. An older `text` and `math` are also inside the compiler |

## Help and contact

Questions and help: [arcflare.owner@gmail.com](mailto:arcflare.owner@gmail.com). News: [Bluesky](https://bsky.app/profile/arc-flare.bsky.social). Bugs: [arcflare.net/report](https://arcflare.net/report).

## Licence

ArcProof is free to use, also at work, and the programs that you write in it are yours. It is not open source: the compiler may
not be sold or shared as your own. See [LICENSE](LICENSE).
