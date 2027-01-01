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
- [~] The same for each fact about arrays (done), and for each fact about products (not yet)
- [x] A part that is not trusted cannot change a fact or a question: the choice of facts and the prover have arrays of their own
- [x] AP0304 says yes only when a small trusted part of its own has looked at the example once more
- [x] That part was compared with 1,000 random functions for which all values were tried
- [x] All programs of the Rust version's tests, 11,197 of them, with both compilers: nothing accepted that Rust refuses
- [ ] Longer random comparisons with the Rust version, for the whole compiler: parser with long texts, products, `forall` with two names, functions
      for each length of an array
- [ ] The checker is proven to accept only right proofs, not only to be free of crashes
- [ ] The machine code writer is proven for single instructions

## 3. What the first version could do, and this one cannot yet

- [x] `run`: build and start in one step
- [x] `contract`: shows where a contract allows more than one answer
- [x] `fmt`: writes a file in the one layout there is
- [x] Values for which a program goes wrong, in the message of an error
- [x] Hints, and more exact messages
- [x] All errors of names and types in one run
- [ ] The same for errors of the text (AP0001): only the first is shown
- [~] Remarks about programs that are proven but promise too little: AP0403 (a contract that promises nothing about the result) and AP0404
      (a copy of a whole array that could be changed in its place) are given; AP0401 and AP0402 need the prover and come next
- [x] The search for missing invariants
- [ ] Constants of more than 64 bits
- [ ] Links in the file system: refuse those that lead out of the folder of the program
- [ ] One limit for a whole program, not only for each search
- [ ] Some questions with products next to a `forall` that are not settled now

## 4. Fast and small

- [~] The compiler needs less time and memory for itself. Today that is half a minute and 400 MB
- [x] Names in registers, short functions written in place (also with several results or a `return` in the middle), several passes of a loop at once, and `--fast`
- [~] Faster and shorter machine code for all programs
- [ ] Products of three factors settle fast
- [ ] A `forall` over a large array after many branches settles fast
- [ ] More than 2,200,000 bytes of source in one program

### Compile speed

The goal: the compiler proves and builds itself in about half a second, without leaving out or weakening a single proof, and without
making the programs that it writes slower. Measured on the compiler itself (55,477 lines), cold (nothing remembered in `.arcproof/store/`),
warm (everything remembered) and after a change of one line. Every faster way has to give the same verdicts and the same bytes as the
ordinary one, and the compiler still has to build itself byte for byte.

- [x] Proven functions are remembered in `.arcproof/store/`: `check` of the compiler 33 s cold, 2.8 s warm, 5.3 s after a change of one line
- [ ] G1: cold `check` and `build` in at most 5 s, warm in at most 1 s, with functions proven in up to 8 processes at once (`--jobs`).
      The first step is there: a program can split into processes, wait for them and end (`split_process`, `wait_process`,
      `end_program`). Next: the compiler in `bootstrap/` that knows them, then `--jobs` in the compiler itself
- [ ] G2: cold at most 2 s, warm and after a change of one line at most 0.5 s
- [ ] G3: cold at most 0.6 s (about 100,000 lines a second with every proof done); warm at least 1,000,000 lines a second

## 5. The language

- [x] Whole numbers up to 64 bits, `if`, `while`, functions, contracts, one-line functions, constants
- [x] Arrays, `forall`, arrays changed in place with `mut`
- [x] Texts, reading and writing files, inputs and an exit number for `main`
- [x] Programs of more than one file, and a library
- [x] Talking to other programs of the same computer (`connect`, `send_bytes`, `receive_bytes`), and a clock (`wait_until`)
- [x] Starting another program (`start_program`)
- [x] Splitting into processes, waiting for one, and ending the program at once (`split_process`, `wait_process`, `end_program`)
- [x] Structs, enums, `match`
- [x] Arrays of structs of numbers and `bool`
- [x] Arrays of enums and of structs with an `invariant`: their rules hold for every element, and are proven wherever an array goes into a function, comes out of one with `mut` or goes around in a loop
- [ ] Functions that give back an array of structs or enums (the machine code writer cannot give back more than one array yet; change it in place with `mut`), structs with arrays in them
- [x] Operations on bits: `bit_and`, `bit_or`, `bit_xor`, `bit_not`, `shift_right`, and `shift_left` by a fixed number
- [ ] `shift_left` by a name, and laws about single bits in proofs (`bit_and(a, bit_not(a)) == 0`)
- [ ] 128-bit numbers
- [~] Recursion with `decreases`: a function can call itself, with `decreases` asked at each such call, and a clean stop when the
      stack is full. Functions that call each other in a circle, and arrays in functions that call themselves, come next
- [x] Private functions (`private fn`), so that files do not get in each other's way
- [ ] `arcproof fmt` for files with a `private fn`, private constants and types, and names of a file, as in `use "shapes.arcp" as shapes;`
- [ ] macOS, Windows and ARM

## 6. The library

- [x] `math`: smallest, largest, roots, powers and more
- [x] `text`: comparing and searching in texts
- [x] `env`: environment variables; `time`: dates from 1 to 9999, weekdays and HTTP dates
- [x] `json`: reading JSON into a flat list of parts, and writing it; `http`: reading and writing HTTP/1.1 heads, paths
- [x] `vector` (a list of numbers that grows), `builder` (putting a text together), `queue` and `heap`; `time` now proves its round trip and the exact bytes of HTTP dates
- [x] `table` (a table that finds a name), `bitset`, `sort_search`, `utf8`, `hex`, `base64`, `path`, `args`, `csv`, `format`, `lines`, `log`, `search_text`, `regex`, `dns`, `websocket`, `form`, `html`, `number`, `graph`, `sets`, `compare`
- [x] `ranges`, `boxes` (collisions), `tiles` (flood fill, shortest ways), `motion` (physics steps), `sorted_map`, `wrap` (word wrap)
- [x] `crc32` (the check value of zip and PNG), `hash` (FNV-1a with 32 and 64 bits, and the mix of splitmix64)
- [ ] Whole numbers of any size, for all programs. The compiler has its own
- [x] A table that finds a name
- [ ] A list of texts
- [x] Numbers to text and back, also with a point
- [x] Sorting: the result is in order and has the same elements
- [x] Searching in ordered arrays
- [ ] These files inside the compiler, so that `use write;` is enough

## What GitHub shows

GitHub does not know `.arcp` files, so it shows no language for this repository. It would show ArcProof only after the language is added to its list,
which asks for wide use in public repositories.
