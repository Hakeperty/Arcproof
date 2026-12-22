# From Rust to ArcProof

The goal: ArcProof is self-sustained. Its compiler, library, tests and tools are written in ArcProof, it builds itself, and it needs no other
language, compiler or linker. Today it is 10,437 lines of Rust in 24 files
(counted on 2026-12-22), plus one library in ArcProof.

`[x]` is done and in this repository. `[~]` is being built or merged. `[ ]` has not started.

## How it will be written

The compiler in ArcProof uses flat arrays with a fixed largest size, and numbers that point into them, instead of a tree with memory of
its own. Where the Rust version calls itself, it has a stack in an array. So these are **not** needed: a heap, types that hold
themselves, generic types, functions as values, hash tables from a library, threads.

Each part first runs beside the Rust part it replaces, on every program in the tests, and has to give the same answer. Only then does it
take over.

## 1. What the language needs

- [x] Whole numbers up to 64 bits, `if`, `while`, functions, contracts
- [x] Inputs for `main`
- [x] More than one file, and a library
- [x] Products of variables
- [x] Several errors per run, `+=`, one-line functions that contracts can call
- [x] Arrays, constants, `forall`
- [~] Structs, enums, `match`
- [~] Operations on bits
- [~] 128-bit numbers
- [x] A limit that counts work instead of seconds
- [~] The optimiser, so that a prover in ArcProof is fast enough. Working comes first, speed after that
- [ ] Arrays of structs, and structs with arrays in them, or another way to return more than one array
- [~] Reading a file into an array, and writing an array to a file. What comes from outside can be any value, and is never seen as
      the same twice
- [~] Texts as arrays of bytes: `"fn"` as a constant array, comparing, printing a part of an array
- [~] More than one argument of text for `main`, and ending with a chosen number
- [ ] Printing to the error output
- [ ] Recursion with `decreases`, if the stacks in arrays turn out hard to read
- [ ] Private functions, so that files do not get in each other's way
- [ ] Products of three factors settle fast: `y *= y * b` with values from -3 to 3 takes up to two minutes
- [ ] A `forall` over a large array after many branches settles fast
- [ ] No silent copies of whole arrays, or a remark that says where one is made

## 2. Library parts, written and proven in ArcProof

- [~] Whole numbers of any size, in an array (`bigint.rs`, 338 lines)
- [~] A table that finds a name (replaces `HashMap`)
- [ ] Sorted sums: variables with factors (`Lin` in `logic.rs`)
- [x] Sorting: in order is proven, that it keeps the same elements cannot be said yet
- [ ] A list of texts, for names and messages

## 3. The compiler, part by part

What is written so far is in [self](self/README.md).

| | Part | Rust lines | Trusted | Needs from above | Finished when |
|---|---|---|---|---|---|
| [~] | Checker (`kernel.rs`) | 124 | yes | arrays | it agrees on every proof in the tests, and on thousands of damaged ones |
| [~] | Lexer (first half of `parser.rs`) | about 130 | yes | arrays, reading files, texts | written, and the same tokens for every test program and for random text; becomes part of the tests after arrays |
| [~] | Parser | about 400 | yes | structs, name table | same tree, same errors at the same place |
| [~] | Types (`types.rs`) | 396 | yes | name table | same answer for every program that is right or wrong |
| [~] | Condition generator (`vcgen.rs`, `products.rs`, `logic.rs`) | 1,190 | yes | sums, any size of number | same conditions, one by one |
| [~] | Machine code writer (`x86.rs`) | 590 | yes | bits, writing files | same bytes |
| [~] | Prover (`prove.rs`, `simplex.rs`) | 1,172 | no | any size of number, optimiser | proves all that the Rust one proves, at most 3 times slower |
| [~] | Command, files, messages (`main.rs`, `files.rs`, `lib.rs`, `ast.rs`, `explain.rs`) | 958 | in part | texts, arguments | same text and same exit codes |
| [ ] | Search for invariants (`suggest.rs`) | 687 | no | all of it | offers the same lines; can come last |

The features that are being merged now make these parts larger, so the numbers will grow.

## 4. Letting go of Rust

- [ ] The compiler in ArcProof is proven by the Rust version: every index inside, no overflow, every loop ends
- [ ] Rust version builds it: compiler 1
- [ ] Compiler 1 builds the same source: compiler 2
- [ ] Compiler 2 builds it again: compiler 3, the same as compiler 2 byte for byte
- [ ] All tests pass with compiler 2, and it is not more than 3 times slower
- [ ] The tests, which are in Rust too, run without Rust
- [ ] A way to build without Rust: a finished compiler to start from, with its checksum and a description of how it was made
- [ ] The Rust version moves out of this repository and stays as a second opinion, so that a mistake cannot hide by compiling itself.
      The owner decides when

## 5. Better than only the same

- [ ] The checker is proven to accept only right proofs, not only to be free of crashes
- [ ] The machine code writer is proven for single instructions
- [ ] macOS, Windows and ARM

## What GitHub shows

GitHub calls the repository Rust because it does not know `.arcp`. When the Rust files are gone it will no longer say Rust. It says
"ArcProof" only after the language is added to its list, which asks for wide use in public repositories.

## Next

1. Merge texts and files, then arrays that are changed in place. Structs, operations on bits, 128-bit numbers and the optimiser come after the
   compiler has built itself: its own source does not use them.
2. The checker in ArcProof is written and gives the same answers as the Rust one on 217,000 questions. It is in `self`,
   next to a lexer and 46 small functions, and becomes part of the tests after arrays.
3. The lexer is written too and gives the same answers. Parser, types, conditions, prover, machine code writer and command line are
   being written. Joined, they build their first small programs, with the same bytes as the Rust version
   ([self/compiler](self/compiler/README.md)). Next: calls, `if`, `while` and arrays, and then its own files, the smallest first.
