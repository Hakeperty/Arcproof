# The compiler, written in ArcProof

Here grows the compiler in its own language. The Rust version in `src` stays until this one does the same. See
[TODO.md](../TODO.md).

These files need arrays, which are finished but not merged into `src` yet. Until then `arcproof check` in this repository
refuses them. With the version that has arrays, all of them are proven.

| File | What it is | Compared with the Rust version |
|---|---|---|
| `checker.arcp` | The proof checker (`kernel.rs`) | On 217,187 questions it never said yes where the Rust one said no. Numbers have up to 31 digits in base 2^31 |
| `lexer.arcp` | Splits a program into tokens (the first part of `parser.rs`) | Being compared. It does not know `#` and `'...'` as slips yet |
| `digits.arcp` | Large numbers, the lowest digit first | Tried on fixed examples |
| `text.arcp` | Names, lines, columns and numbers in a text | Tried on fixed examples |
| `bytes.arcp` | Numbers of 32 and 64 bits in an array of bytes | Tried on fixed examples |
| `arrays.arcp` | Copying, sorting, searching, tables and stacks | Tried on fixed examples |

Proven means here: never outside an array, no number too large, every loop ends, and each function keeps its contract. Some of
the contracts say less than the description above them. That is why each function is also tried on examples.
