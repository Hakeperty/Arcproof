# The parser

`lexer.arcp` cuts the text into tokens, `words.arcp` gives each word and sign its number, and `parser.arcp` makes the tree. The parts behind it read this tree.

## One loop, one stack, one array of nodes

- `p_step` looks at the state, the next tokens and the top of the stack, and gives **one number** that says what to do. It changes nothing.
  All of the grammar is in it, one line for each rule.
- `p_parse` has the only loop. It does what the number says, always in the same order: note a slip, write a node, pop, push, go on in
  the tokens, next state. All arrays are changed here, at a handful of places, so the proof is about these places and not about the grammar.
- Nothing is copied: the arrays are names of `p_parse`, and `p_step` gets only numbers.
- A new rule changes only `p_step`, which has nothing to prove except that its number is not too large.

## Nodes

Node i has four numbers, from 4 * i on:

| Place | What |
|---|---|
| 4i | kind + 128 * size (how many expressions are in it, at most 200,000) |
| 4i + 1 | the token where it stands |
| 4i + 2 | a: an earlier node, or 0 |
| 4i + 3 | b: an earlier node, or 0 |

`a <= i` and `b <= i` is proven, and that all are inside. Node 0 is no node: it holds how many there are, the result (0 read, 1 a slip,
2 no room or steps left, 3 the parser itself is wrong; + 16 * the code of the first slip, such as 111 for AP0111), the root, and the place of the first slip (2 * token, + 1 when it is behind it).

Names and numbers are not copied: their token says where they stand in the text. One node can be used from two places: in
`0 <= x < 10` the x is one node, so walk over the tree and not over the array.

| Kind | a | b |
|---|---|---|
| 1 number, 2 true, 3 false, 4 name, 5 name of a constant, 6 text, 7 type, 8 end of a function (it ends before this token), 58 library | | |
| 9 number with a minus | | the number (1 or 9) |
| 10 minus, 11 not | | value |
| 12 + 13 - 14 * 15 / 16 % 17 == 18 != 19 < 20 <= 21 > 22 >= 23 and 24 or 25 implies | left | right |
| 26 as | value | type |
| 27 element | name (4 or 5) | index |
| 28 length | | name (4 or 5) |
| 29 call (its token is the name), 30 `[1, 2]` | | list |
| 31 `[0; 9]` | value | length |
| 32 if as a value, 45 if | test | 33 |
| 33 sides | then | else; for 45: a block, another 45, or 0 |
| 34 forall | list of 36 | test |
| 35 start of a range | name | from |
| 36 range | 35 | to |
| 37 list | the element | the rest of the list, or 0 |
| 38 type of an array | type of the elements | length, or 0 for `[u8]` |
| 39 name with type, 50 input, 51 result | name | type |
| 40 let, 41 let mut, 56 constant | 4 or 39 | value |
| 42 store (`x += y` has the 12 already in it) | 4, 5 or 27 | value |
| 43 print | | list of 6 and values |
| 44 return, 54 body of a one-line function | | value |
| 46 while | test | 47 |
| 47 its contract (its token is `decreases`) | list of invariants | 48 |
| 48 | decreases | block |
| 49 block | | list |
| 52 requires, 53 ensures | | value |
| 55 function (its token is the name) | | list of 50, 51, 52, 53, 86, 49 or 54, and 8, as they stand in the text |
| 57 use | | 6 or 58 |
| 59 file | | list of 55, 56, 57 |
| 60 a text as a value (`= "abc"`; 6 is a text in `print` and `use`) | | |
| 61 `t[a..b]` in a `print` (its token is the `[`) | name (4 or 5) | 62 |
| 62 the two ends | from | to |
| 63 print_error | | list of 6, 61 and values, as in 43 |
| 64 `text, size = read_file(path);` (its token is the first name) | 65 | path |
| 65 the two names | text (4) | size (4) |
| 66 `mut a` as an input of a call (its token is `mut`) | | name (4) |
| 67 `old(a)` (its token is `old`); it can stand wherever a name can: in 27, 28 or alone | | name (4) |
| 68 a call that stands alone, `f(mut a);` | | 29 |
| 69 input with `mut` | name | type |
| 70 input with a default, `= ""` (its token is the `=`) | | 50 or 69 |
| 86 `decreases` of a function (its token is `decreases`) | | value |

The list of a function holds 50, 69 or 70 for an input. A type in 26, 39, 50, 51 is 7 or 38.

## How large

A text of 4,000,000 bytes is proven (`p_tokens`); the other parts take more. How much there really is, the caller says with the size of its arrays:
for T bytes 3 T + 3 numbers for the tokens, T + 1 for the words, T + 1 bytes for the marks. Nodes and stack can be smaller: when one is
too small the result is 2, never a wrong tree.

A list is written from its last element to its first. So all places point back, and it is still read in the right order.
