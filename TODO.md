# What is done and what comes next

`[x]` is done and in this repository. `[~]` is being worked on. `[ ]` has not started.

The first goal was a language that needs no other one: its compiler and library are written in ArcProof, and the compiler builds itself without
another compiler, assembler or linker. That is reached. What comes now, in this order: make sure of the trusted parts, make it fast and small, make it
useful for more programs.

## 1. The compiler builds itself

- [x] All parts are written in ArcProof: words, tree, types, questions, prover, checker, machine code writer, command
- [x] The Rust version proves and builds it: compiler 1
- [x] Compiler 1 proves and builds the same source: compiler 2
- [x] Compiler 2 does it again: compiler 3, the same file byte for byte
- [x] A finished compiler to start from, with its checksum, in `bootstrap/`
- [x] The Rust version is no longer part of this repository. It is kept outside as a second opinion
- [ ] The tests run without any other language

## 2. Before it can be called safe

[docs/compiler.md](docs/compiler.md) says which parts are trusted. These checks of them are open:

- [ ] Take out each kind of question on purpose, one by one, and see that the tests notice. Done for a part of them, not for arrays, `forall`,
      calls and loops
- [ ] The same for each fact about arrays, and for each fact about products
- [ ] Make certain that the choice of facts cannot change a fact: write them down a second time and compare, before a question counts
- [ ] Check the part behind AP0304 by hand and by comparison
- [x] All programs of the Rust version's tests, 11,197 of them, with both compilers: nothing accepted that Rust refuses
- [ ] Longer random comparisons with the Rust version, for the whole compiler: parser with long texts, products, `forall` with two names, functions
      for each length of an array
- [ ] The checker is proven to accept only right proofs, not only to be free of crashes
- [ ] The machine code writer is proven for single instructions

## 3. What the first version could do, and this one cannot yet

- [ ] `run`: build and start in one step
- [ ] `contract`: shows where a contract allows more than one answer
- [ ] Values for which a program goes wrong, in the message of an error
- [ ] Hints, and more exact messages
- [ ] Remarks about programs that are proven but promise too little (AP0401 to AP0404)
- [ ] The search for missing invariants
- [ ] Constants of more than 64 bits
- [ ] Links in the file system: refuse those that lead out of the folder of the program
- [ ] One limit for a whole program, not only for each search
- [ ] Some questions with products next to a `forall` that are not settled now

## 4. Fast and small

- [~] The compiler needs less time and memory for itself. Today that is about a minute and 700 MB
- [~] Faster and shorter machine code for all programs
- [ ] Products of three factors settle fast
- [ ] A `forall` over a large array after many branches settles fast
- [ ] More than 880,000 bytes of source in one program

## 5. The language

- [x] Whole numbers up to 64 bits, `if`, `while`, functions, contracts, one-line functions, constants
- [x] Arrays, `forall`, arrays changed in place with `mut`
- [x] Texts, reading and writing files, inputs and an exit number for `main`
- [x] Programs of more than one file, and a library
- [ ] Structs, enums, `match`
- [ ] Arrays of structs, and structs with arrays in them
- [ ] Operations on bits
- [ ] 128-bit numbers
- [ ] Recursion with `decreases`
- [ ] Private functions, so that files do not get in each other's way
- [ ] macOS, Windows and ARM

## 6. The library

- [x] `math`: smallest, largest, roots, powers and more
- [x] `text`: comparing and searching in texts
- [ ] Whole numbers of any size, for all programs. The compiler has its own
- [ ] A table that finds a name
- [ ] A list of texts
- [ ] Sorting. That the result is in order can be proven; that it has the same elements cannot be said yet

## What GitHub shows

GitHub does not know `.arcp` files, so it shows no language for this repository. It would show ArcProof only after the language is added to its list,
which asks for wide use in public repositories.
