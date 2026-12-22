# The compiler, written in ArcProof

Here grows the compiler in its own language. The Rust version in `src` stays until this one does the same. See
[TODO.md](../TODO.md).

All parts joined into one compiler, which already builds its first small programs, are in [compiler](compiler/README.md).

These files need arrays, which are finished but not merged into `src` yet. Until then `arcproof check` in this repository
refuses them. With the version that has arrays, all of them are proven.

That version is still being repaired: it let false programs with arrays through. So these proofs are worth less than those about
numbers, and they are made again with the repaired version.

| File | What it is | Compared with the Rust version |
|---|---|---|
| `checker.arcp` | The proof checker (`kernel.rs`) | On 217,187 questions it never said yes where the Rust one said no. Numbers have up to 31 digits in base 2^31 |
| `lexer.arcp` | Splits a program into tokens (the first part of `parser.rs`) | The same tokens and the same slips on about 84,000 texts, right, damaged and random ones. About 6 times slower |
| `digits.arcp` | Large numbers, the lowest digit first | Tried on fixed examples |
| `text.arcp` | Names, lines, columns and numbers in a text | Tried on fixed examples |
| `bytes.arcp` | Numbers of 32 and 64 bits in an array of bytes | Tried on fixed examples |
| `arrays.arcp` | Copying, sorting, searching, tables and stacks | Tried on fixed examples |

Proven means here: never outside an array, no number too large, every loop ends, and each function keeps its contract. Some of
the contracts say less than the description above them. That is why each function is also tried on examples.
