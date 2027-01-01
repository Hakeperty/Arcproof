# The machine code writer

Takes the tree of a proven program and makes the bytes of the program file, for Linux on x86-64, or with `--target linux-arm64` (arm64.arcp,
arm64_walk.arcp: `a64_program`, `a64_close`, `a64_elf_head`) for Linux on ARM64. `w_program` in walk.arcp makes the code;
`w_close`, `w_file_size`, `w_file_byte` and `w_elf_head` in elf.arcp make the file.

| File | What |
|---|---|
| code.arcp | the array `c` with the code, labels, jumps, texts; c[3] says what went wrong |
| x86.arcp | one function for each kind of instruction |
| runtime.arcp | starting, the inputs of `main`, printing, stopping |
| short.arcp | jumps get two bytes instead of five or six where that is enough |
| elf.arcp | memory for arrays, the head of the file |
| arrays.arcp | places, elements, tables, what is changed in its place |
| outside.arcp | files, texts as inputs, a part of a text in `print` |
| tree.arcp | reading the tree |
| given.arcp | adds the functions for write_file, replace_file and write_program behind the tree; needs room for 36 nodes |
| usage.arcp | the text that a program prints when its inputs are wrong, with `requires` of `main` |
| walk.arcp | the walk over the tree, with a stack of things to do |
| inline.arcp | runs before the others: writes short functions where they are called, also those with several results or a `return` in the middle, and small arrays as names |
| facts.arcp | what numbers can be, and how to divide by a known number without a division |
| fast.arcp | keeps the names of a loop in registers |
| turns.arcp | does several passes of a loop with one question whether it goes on |
| arm64.arcp | for Linux on ARM64: the instructions, filling in jumps and addresses, the end of the code and the head of the file |
| arm64_walk.arcp | for Linux on ARM64: the walk over the tree, and the parts that every program has (made from an assembler text) |

## The tree
`n` has 4 numbers for each node: kind (+ 128 times anything), token, a, b, as in [the page of the parser](../parser/README.md), after every length is
fixed (one copy of a function for each length). Only what follows is read, so contracts can stay in the tree.

| Kind | What |
|---|---|
| 60 | a text |
| 61, 62 | `text[from..to]` in a `print` |
| 63 | `print_error` |
| 64, 65 | `text, size = read_file(path);` |
| 66 | `mut a` in a call |
| 68 | a call as a line |
| 69 | a `mut` input |
| 70 | an input of `main` that may be missing |
| 105 | the block of a write function (from given.arcp): a is 0 write_file, 1 replace_file, 2 write_program |

`s` has 4 numbers for each node: type (1 bool, 8 to 64 without a sign, 108 to 164 with, 1000 more for an array of it); 1 when the value is
known, or the length of an array; the value as 64 bits; and the node where a name is made (40, 41, 50, for a constant that is an
array 56, for a call the number of the function). `k`: kind, start, end of each token. `t`: the text.
