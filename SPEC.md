# The ArcProof language

A small language whose compiler refuses a program until it has proven it. Files end in `.arcp`. This page defines the language and what
the compiler does today. To learn it step by step, start with [docs/learn.md](docs/learn.md).

Not in the language yet: structs with arrays in them, functions that give back an array of structs or enums, functions that call each other in a circle (a function can call itself), `shift_left` by a name, 128-bit numbers, numbers with a fraction.
Not in this compiler yet: the remarks AP0401 and AP0402.

```arcp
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
  print("clamped: ", clamp(500, 0, 255));
}
```

A program can have more files, and a small library comes with the compiler: see "More than one file".

`arcproof check file.arcp` proves it, and `arcproof build file.arcp -o program` also makes a program. See "Commands".

## What a proof means

When `check` says a file is proven, then for every function and every input that meets its `requires`:

- it returns, and each `ensures` is true of what it returns, as long as the computer has the memory to run it, also on the stack
  for calls inside each other (see "Functions that call themselves"). Every loop and every chain of calls ends, but that is not a
  promise that it ends soon;
- each `invariant` is true whenever its loop comes to its condition;
- no calculation leaves the range of its type, and nothing is divided by zero;
- each function it calls gets inputs that meet that function's `requires`;
- every index is inside its array, in the code and also in the contracts.

It does not mean that the contract says what you wanted. And it is only as good as the parts that are trusted, which means tested but not
proven right: what reads the program, checks its types, makes the questions, states what is true of arrays and products, checks the proofs, and
writes the machine code. The operating system and the processor are trusted too. The part that searches for proofs is not: its answer counts
only when the checker accepts it. [docs/compiler.md](docs/compiler.md) goes through all parts, and says which checks of the trusted ones are still
open.

## Commands

| Command | What it does |
|---|---|
| `arcproof check file.arcp` | Proves the program, or says what is wrong |
| `arcproof check file.arcp --json` | The same, for tools: see "Errors" |
| `arcproof build file.arcp -o program` | Proves it, and then makes an executable. `-o` has to be there |
| `arcproof build file.arcp -o program --fast` | The same, but the program does not check again what is proven: see "What `build` makes" |
| `arcproof run file.arcp 250 true` | Proves it, and then starts it with the inputs behind the file, at most 14. Leaves no file behind. Ends with the number that the program ends with. `arcproof run --fast file.arcp` is as `build --fast`, with at most 13 inputs |
| `arcproof contract file.arcp` | Shows for each function whether its contract allows more than one answer |
| `arcproof fmt file.arcp` | Writes the file in the one layout there is: spaces, line breaks and indentation |
| `arcproof explain AP0303` | Explains a code, with a wrong and a right program |
| `arcproof library math` | Shows the source of a library |

`arcproof contract` proves the program first, and then says for each function either `one answer for every input`, or shows an input for which the
contract allows two results, "such as 1 and 0". That is no error: `r <= 5` can be all that you want to promise. When it finds neither a proof nor an
example, it says so. When a proof takes long, a line
on the error output says every 20 seconds how far it is.

`arcproof fmt` changes the file itself, and only what stands between its words: before it writes, it looks whether the new text has the same words
and comments as the old one. It needs a text without errors of the kind AP0001, but proves nothing. A second time it changes nothing more.

## What `build` makes

One executable for Linux on x86-64, written directly by ArcProof. No other compiler, assembler or linker is used, and the
program needs no libraries. The compiler itself is such a program, so it runs on Linux on x86-64 only. Nothing is written until everything is
proven.

The calculations are proven to fit, and the program checks them again while it runs. If one ever fails, which would be a mistake
in ArcProof, the program stops instead of going on with a wrong number. Every index is checked again in the same way. Where such a check is
left out, the program itself has asked the same before; no contract is believed for that.

With `--fast` these checks are left out, and the program is faster. The proof is the same: `--fast` builds no program that would be refused
without it. What it gives up is the second look. If ArcProof itself has a mistake and proves something that is false, the program does not
notice. It can then go on with a wrong number, or read and change memory outside an array. Also the machine code is made in more ways, which
is more in which a mistake can be. So use `--fast` where speed counts more than that, and not for data that come from people you do not trust.

In both ways the program checks what nobody can prove: whether the inputs of `main` fit and meet its `requires`, and what the system answers when
it reads, writes or connects.

Arrays are not on the stack. Each `let` with an array has its own place, which is there from the start and takes nothing in the
file. All of them together can take 1 GB; for more, `build` says that the program cannot be written, and ends with 3. A function that takes an array of any length
is made once for each length that the program calls it with.

A program ends with 0 or with the number that its `main` returns, with 64 when it did not get the inputs that `main` asks for, with 71 when its
functions that call themselves need more stack than it may take (see "Functions that call themselves"), or with 74 when something it printed could not be
written, whatever `main` returned.

`-o` replaces a file only when that file is a program that ArcProof made. Otherwise `build` ends with 4 and changes nothing.

## Grammar

```text
file      = { "use" ( name | text ) ";" } { constant | struct | enum | function }
constant  = "const" name [ ":" type ] "=" expr ";"
struct    = "struct" name "{" name ":" type { "," name ":" type } [ "," ] "}" { "invariant" expr }
enum      = "enum" name "{" case { "," case } [ "," ] "}"
case      = name [ "(" type { "," type } ")" ]
function  = [ "private" ] "fn" name "(" [ params ] ")" [ "->" "(" name ":" type ")" ]
            { "requires" expr | "ensures" expr | "decreases" expr } ( block | "=" expr ";" )
          | "fn" "main" "(" [ params ] ")" [ "->" "(" name ":" "u8" ")" ] { "requires" expr } block
params    = param { "," param } [ "," ]
param     = [ "mut" ] name ":" type [ "=" text ]
type      = "bool" | "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | name
          | "[" type [ ";" length ] "]"
length    = a fixed expr | name ".len"
block     = "{" { statement } "}"
statement = "let" [ "mut" ] name [ ":" type ] "=" expr ";"
          | ( name { "." name } | name "[" expr "]" ) ( "=" | "+=" | "-=" | "*=" ) expr ";"
          | "match" expr "{" { pattern "=>" block [ "," ] } "}"
          | "if" expr block [ "else" ( block | if ) ]
          | "while" expr { "invariant" expr } "decreases" expr block
          | "return" expr ";"
          | ( "print" | "print_error" ) "(" piece { "," piece } ")" ";"
          | name "(" given { "," given } ")" ";"
          | name "," name "=" "read_file" "(" expr ")" ";"
given     = expr | "mut" name
piece     = expr | text | name "[" expr ".." expr "]"
pattern   = name "::" name [ "(" name { "," name } ")" ]
```

Expressions, from the loosest to the tightest: `implies` (contracts only, groups to the right), `or`, `and`, `not`,
comparisons `== != < <= > >=` or `is Enum::Case`, `+ -`, `* / %`, `as type`, unary `-`, `a[i]` and `a.len`, then numbers, `true`, `false`, names, calls,
parentheses, `if test { a } else { b }`, which gives a value and needs both sides, and arrays: `[1, 2, 3]` or `[0; 200]`, which is
200 times a 0. A text such as `"fn"` is an array too: see "Texts". Of structs and enums there are `Point { x: 1, y: 2 }`,
`Token::Number(3)`, `Token::Plus`, `p.x`, and `match t { Token::Number(n) => n, Token::Plus => 0 }`, which gives a value.
`forall i in 0..n: test` (contracts only) can stand where a comparison can, and right of `==` and `!=`. Its test goes
on as far as possible, so put it last or in parentheses. Comments start with `//`.
A number is written in digits, with single `_` between them where that helps: `1_000_000`. Its type can stand behind it: `5u8`.
`const`, `forall`, `match`, `struct` and `enum` cannot be names. Texts know the escapes `\n`, `\t`, `\"` and `\\`.

Comparisons can follow each other when all of them go the same way, only `<` and `<=` or only `>` and `>=`: `0 <= x < 10` is
`0 <= x and x < 10`. Others cannot: `a == b == c` is refused. `x += y;` is `x = x + y;`, and `-=` and `*=` work in the same way,
also for an element: `a[k] += 1;` is `a[k] = a[k] + 1;`.
A mark for the order of bytes at the start of a file, which some editors put there, is skipped.

## Meaning

- Numbers are whole numbers of a fixed size. A calculation that would not fit is a proof error, never a wrapped value.
- `/` rounds towards zero and `%` has the sign of its left side, as in C and Rust. The lowest number of a type cannot be
  divided by -1, and neither can its rest be taken, because processors fail on both.
- `as` changes the type and must keep the value.
- `and` and `or` look at the right side only when the left side does not settle it.
- In contracts, numbers have no size limit: `ensures r == a + b` means the true sum.
- Inputs cannot be changed, except arrays that are written with `mut`: see "Arrays changed in place". A name that can be seen cannot be made again. A name made in a block is gone when that block
  ends, and from there on it can be made again. The body may also use the name of the result: `let r = ...; return r;`.
- A number whose type nothing else decides is an `i64`, or a `u64` when it is too large for that. After `let x = ` such a large
  number is always a `u64`. A number that is written with its type, as in `5u8`, has exactly that type.
- After a call, the caller knows only what the called function's `ensures` says.
- `invariant` and `decreases` are contracts too: numbers have no size limit there, and they cannot use `as`. Contracts can call
  only one-line functions.
- `main` has no `ensures`. It returns nothing, or a `u8`: the number that the program ends with. Only `main` can print. It can
  take numbers, `bool`s and texts as inputs. See below.

## Inputs of a program

```arcp file=post.arcp
fn main(cents: u32, express: bool)
  requires cents <= 100_000
{
  print(if express { cents * 2 } else { cents }, " cents");
}
```

```console
$ arcproof build post.arcp -o post
proven and built: post
$ ./post 250 true
500 cents
$ ./post 200000 true
this program needs: <cents> <express>
    cents: a whole number from 0 to 4294967295
    express: true or false
    and cents <= 100000
(ends with 64)
```

The built program with `250 true` after its name gives `main` these values. When the
program starts it checks them: as many as `main` takes, each a whole number in digits (with a `-` in front where the type has a
sign) that fits its type, or `true` or `false`, or a text that is not too long, and every `requires` of `main` true. If not, nothing of `main` runs: the program
says on the error output what it needs, and ends with 64 (or, as with any output, by a signal when nobody reads it any more). So
the proof can count on the `requires`, whoever starts the program.

Because the program itself works out what `main` requires, that is code and not a contract: numbers there have the size of
their type, calculations are proven to fit (AP0301), functions and `as` can be used, and `implies` cannot. Each `requires` can
count on the ones before it. A `main` without inputs has no `requires`, and does not look at what it is started with.

A text is an array of bytes of a fixed length: `fn main(path: [u8; 4096])`. It takes any text of at most 4096 bytes, also an empty
one, and all places behind the text are 0. A text from outside never has a 0 in it, so the first 0 is its end. Nothing about it is
known before the program looks. An input of `main` cannot be `[u8]` without a length (AP0109).

The last texts may be left out by whoever starts the program: `fn main(command: [u8; 32], file: [u8; 4096] = "")`. A missing one is the
empty text, all 0, and that is the only default there is. **A program cannot tell a missing input from an empty one**: `prog check`
and `prog check ""` are the same for it. Inputs are missing from the end, so every input behind one with `= ""` needs it too, and numbers
and `bool`s cannot have it (AP0109). Too many inputs, or too few of the others, still end with 64.

## One-line functions

```arcp
fn is_leap(year: u32) -> (leap: bool) = year % 4 == 0 and (year % 100 != 0 or year % 400 == 0);

fn month_days(year: u32, month: u32) -> (days: u32)
  requires 1 <= month <= 12
  = if month == 2 { if is_leap(year) { 29 } else { 28 } } else if month == 4 or month == 6 or month == 9 or month == 11 { 30 } else { 31 };

fn day_after(year: u32, month: u32, day: u32) -> (next: u32)
  requires 1 <= month <= 12 and 1 <= day <= month_days(year, month)
  ensures  1 <= next <= month_days(year, month)
{ if day == month_days(year, month) { return 1; } return day + 1; }
```

`fn f(x: i32) -> (r: i32) = value;` is the same as `fn f(x: i32) -> (r: i32) ensures r == value { return value; }`. In the
contract an `as` is left out, because numbers have no size there. The body is proven like every other one: it stays in range, and
other `requires` and `ensures` hold.

So the contract of a one-line function says everything about it, and other contracts can call it. Such a call stands for the
value, with the inputs filled in, and for nothing else:

- Numbers have no size limit, as everywhere in a contract. With `fn twice(a: u8) -> (r: u8) requires a < 100 = a * 2;`, the
  contract `ensures r == twice(x)` means `r == x * 2`, also for x = 1000.
- The `requires` of the called function is not asked for and not assumed. It is about whether the function can run, and nothing
  runs here.
- Nothing is learned from it either: a call in a contract cannot make something else provable. Where the same call stands in a body
  its `requires` is proven, and then the body gives exactly that value, because its first `ensures` says so.
- A one-line function can call other one-line functions. It cannot call itself, and functions cannot call each other in a circle
  (AP0204), so filling in ends. More than 1000 calls
  inside each other for one contract are refused (AP0002).
- An array can be an input, and then every place that is read has to be inside it for the inputs that the contract gives (AP0311).
  The result is always one number or `bool`, and the value has no `forall` in it.
- The function can be in another file, or in a library, that this file uses.

## Constants

```arcp
const WIDTH = 10;
const HEIGHT = 20;
const CELLS = WIDTH * HEIGHT;
const START: [u8; 4] = [3, 1, 4, 1];

fn first_cell() -> (r: u8) ensures r < CELLS { return START[0]; }
```

A constant is made of numbers and earlier constants, and stands above its first use. In this version it has to fit in 64 bits: a larger one is
not settled (AP0390) when something uses it. It can be used everywhere: in types, contracts
and code. Without a type it is the same as writing the number at that place. A constant array needs its type. No function, input or
other name can be called the same where the constant can be seen (AP0102). A file sees the constants of the files that it uses, as it
sees their functions: see "More than one file".

## Arrays

```arcp
fn put(a: [i32], k: u64, v: i32) -> (r: [i32; a.len])
  requires k < a.len
  ensures  r[k] == v
  ensures  forall i in 0..a.len: i != k implies r[i] == a[i]
{
  let mut r = a;
  r[k] = v;
  return r;
}

fn main() {
  let mut x = [1, 2, 3];
  x = put(x, 1, 7);
  print(x[1]);
}
```

There is one rule: **an array is a value, like a number.** `b = a` makes a copy, and changing `b` never changes `a`. So there are
no two names for one array, and nothing that a function does to an array can be seen from outside, unless the word `mut` says so in
the call: see "Arrays changed in place". All else follows:

- An input without `mut` cannot be changed. A function that changes an array can take the old one, start with `let mut r = a;` and return the new
  one. In its contract `a` is the array before and `r` the array after. The caller writes `x = put(x, 1, 7);`.
- About elements that were not changed the caller knows what the contract says, and nothing more. The line for it is always the same:
  `ensures forall i in 0..a.len: i != k implies r[i] == a[i]`.
- In the same way a loop that changes an array has to say in an `invariant` what stays as it was.
- `x = f(x)` copies nothing when `f` starts with `let mut r = a;`, does not use `a` after it, and returns `r`. On other paths it can
  return something else, such as `return g(r);`. This is only faster. It never changes what a program does.

The rest:

- `[u8; 200]` has a fixed length, from 1 to 1073741824 (2 to the power 30). `[u8]` is an array of any length up to that, also 0. Only
  inputs can have it. The result and names in the body say whose length they have: `[u8; a.len]`.
- Elements are numbers or `bool`. There are no arrays in arrays: a grid is one array, and its cell is `a[y * WIDTH + x]`.
- The first element is `a[0]`, the last `a[a.len - 1]`. An index can have any number type. That it is inside has to be proven, where
  it stands in a contract too (AP0311).
- Only an array with a name can be asked for an element or its length: `let b = f(a); b[0]`, and not `f(a)[0]`.
- `a.len` is a `u64` when the length can be any, and otherwise the same as writing the number.
- Arrays cannot be compared with `==` or printed. Write a loop, or a `forall`.
- An array cannot be longer than the memory allows: see "What `build` makes".

### Arrays changed in place

```arcp
fn take(mut from: [u8], mut to: [u8], n: u64) -> (left: u64)
  requires n <= from.len and n <= to.len
  ensures  left == from.len - n
  ensures  forall i in 0..n: to[i] == old(from)[i] and from[i] == 0
  ensures  forall i in n..to.len: to[i] == old(to)[i]
{
  let mut k: u64 = 0;
  while k < n
    invariant k <= n
    invariant forall i in 0..k: to[i] == old(from)[i] and from[i] == 0
    invariant forall i in k..from.len: from[i] == old(from)[i]
    invariant forall i in k..to.len: to[i] == old(to)[i]
    decreases n - k
  {
    to[k] = from[k];
    from[k] = 0;
    k += 1;
  }
  return from.len - n;
}

fn main() {
  let mut box = [5u8, 6, 7, 8];
  let mut hand = [0u8; 3];
  let left = take(mut box, mut hand, 3);
  print(hand[0], " ", box[0], " ", left);
}
```

An input that is an array can be written with `mut`. Then the function changes the array of its caller. So it can give back more
than one thing, and fill a large array piece by piece without a copy.

- **At the call `mut` stands in front of each such array**, so that everyone sees what the call can change (AP0118). It is a name made
  with `let mut`, or an input of this function that has `mut` itself (AP0104).
- A function with a `mut` input can have a result or none. Without one it has no `return`, and its `ensures` are proven for the end
  of its body. The call is then a line of its own: `clear(mut table);`.
- A call with `mut` is all of a statement: that line, or the whole value of `let`, `=` or `return`. It cannot stand in a larger
  calculation, a test, a `print` or a contract, where the order would matter (AP0116). A result cannot be left unused.
- **No array is given twice to a call that changes it** (AP0115). `f(mut a, a)` is refused, and so is `f(mut a, g(a))`. Numbers from it can
  be given, as in `f(mut a, a[0], a.len)`: they are worked out before the call.
- In `requires`, `a` is the array as the function gets it. In `ensures` and `invariant`, `a` is the array as it is then, and `old(a)` is
  the array as the function got it (AP0117). An array never changes its length. A function cannot be called `old`.
- After the call only what the `ensures` say is known about the changed arrays, also when their elements stay what they were. The line
  for it is `ensures forall i in n..a.len: a[i] == old(a)[i]`. Everything else that the caller knows stays known.
- Two calls with the same inputs are not taken to give the same result, as they are for other functions.
- One-line functions and `main` have no `mut` inputs.

### `forall`

`forall i in 0..n: test` is true when the test is true for every i from 0 up to n - 1. The end does not count, so `0..a.len` is all
of an array, and when the end is not above the start it is true. With two names it is about pairs:
`forall i in 0..a.len, j in i..a.len: a[i] <= a[j]` says that the array is in order.

Inside it, three rules:

1. The names can be compared, added, subtracted, and multiplied or divided by a fixed number (also `%`). Not multiplied with each
   other or with another name. No `if` about them.
2. An index has at most one of the names in it. So not `a[y * WIDTH + x]` with both x and y from the `forall`: a rule
   about all cells is written with one name, with `i / WIDTH` for the row and `i % WIDTH` for the column. An element can stand in
   an index: `forall k in 0..wire.len: net[wire[k].a] == net[wire[k].b]` says that every wire joins two pads of the same net. That
   each such element is a place inside the array has to be known, for example from a `requires` with a `forall` in front of it. Where
   the second name starts and ends cannot be an element that depends on the first.
3. No `forall` in a `forall`. "For every row there is a cell" cannot be said. And no name of the `forall` goes into a function that is
   called: write out what that function calculates. `forall i in 0..half(n): ...` is allowed.

Say that an array is in order for every pair, as above. From `a[i] <= a[i + 1]` alone only elements that are close to each other can
be compared: what is known about element 0 and element 300 would need 300 steps, and is not settled (AP0393).

`not forall ...` is allowed, and means that there is a place where the test is false.

## Texts

```arcp
use text;

const WORD = "check";

fn main(command: [u8; 20]) -> (code: u8) {
  if is_word(command, 0, text_end(command), WORD) { return 0; }
  print_error("unknown: ", command[0..text_end(command)]);
  return 2;
}
```

A text is an array of bytes. `"fn"` is the same as `[102, 110]`, and its type is `[u8; 2]`. Letters outside ASCII take more than one byte
(UTF-8). It can stand wherever an array can. A constant that is a text needs no type. `""` is no array, because no array is empty.

- `print(text[from..to]);` prints the bytes from `from` up to `to - 1`, as they are. `0 <= from <= to <= text.len` has to be proven (AP0311).
  Only in `print` and `print_error`, and only for `u8`.
- `print_error(...)` is `print` for the error output.
- `use text;` gives what is needed to compare: see "The library".

## Files

```arcp
fn main(from: [u8; 4096], to: [u8; 4096]) -> (code: u8) {
  let mut data = [0u8; 1_000_000];
  let mut size = 0;
  data, size = read_file(from);
  if size < 0 { print_error("cannot read it"); return 1; }
  let failed = write_file(to, data, size as u64);
  if failed < 0 { print_error("cannot write it"); return 1; }
  return 0;
}
```

These reach outside of the program. A path is any array of bytes; it ends at its first 0, or else at the end of the array.

| | |
|---|---|
| `data, size = read_file(path);` | Reads a whole file. `data` is an array of `u8` that is there already, and `size` an `i64`, both `let mut`. A statement of its own |
| `write_file(path, data, n)` | Writes the first n bytes of `data` to a new file. Fails when something is there already |
| `replace_file(path, data, n)` | The same, and replaces an ordinary file that is there |
| `write_program(path, data, n)` | The same as `write_file`, and the new file can be started as a program |
| `start_program(data, n, from)` | The program in the first n bytes of `data` takes the place of this one. It comes back only when that failed |
| `split_process()` | Splits this process in two (Linux `fork`). Gives 0 in the new process, its process number in the old one, or below 0 when it failed |
| `wait_process(p)` | Waits until child process `p` ends. Gives 0..255 on normal exit, 256 + signal number (up to 383) when killed by a signal, or below 0 when it failed |
| `end_program(code)` | Writes out what was printed and ends this process immediately with `code` (`u8`). Statement only, no result |

**What is known.** What comes from outside can be anything, and is never the same twice. After `read_file` it is known that `size` is at least
-4095 and at most `data.len`. `data` keeps its length, and nothing is known about any element, also not about those behind `size`. The
others require `n <= data.len`, and give an `i64` from -4095 to 0. Reading the same file again, or calling the same function again, can give
something else, and a proof never takes the two for equal.

**When it fails**, that is an ordinary value: below 0, and it says why. 0 or more is how many bytes the file has, and 0 from the others means
written. `start_program` gives an `i64` from -4095 to -1, because it only comes back when it failed. The numbers are those of Linux with a `-`: -2 there is no such file or folder, -13 not allowed, -17 something is there already, -21 it is
a folder, -27 the file does not fit in `data`, -28 the disk is full, -36 the path is too long (more than 4095 bytes), -95 it can be opened, but is no ordinary file. A file that does not fit is
never cut off silently. Nothing makes a program look at `failed`, so look at it.

**Where such a call can stand.** A function that calls one of these, itself or through others, reaches outside too. A call of it has to be the whole
value of a `let`, of a `name = ...;` or of a `return` (AP0207), and nothing inside its brackets reaches outside. So `if load(p) > 0`, `load(p) + 1`
and `f(load(p))` are refused: give the result a name first. In contracts, in a `forall` and in what `main` requires no such call can stand, and
constants have no calls at all. So everything outside happens in the order in which the statements are written, each as often as it is written,
also when nothing looks at the result. This order is part of what a program means, and nothing that makes programs faster may change it.

**What is promised about files.**

- `write_file` never changes anything that is there already, also when it appears while the program writes.
- `write_file` gives the new file the permissions that the user allows by default (0666 without the umask), so it cannot be started.
  `write_program` also gives the right to run (0777 without the umask), and nothing else is different. It replaces nothing.
- `replace_file` replaces only an ordinary file, and only one that the user may write. A link, a folder or a device at that path stays as it is, with
  -17. Links to folders on the way there are followed, as everywhere. The new file keeps the permissions of the old one, but no other names
  (hard links), owner or extra attributes: another name of the old file still has the old bytes.
- Nobody ever sees half a file at that path. The bytes go to a new file beside it, called `.arcproof-` and eight letters, are written to the
  disk, and then that file gets the name. After a failure it is removed. When the program is killed or the power fails in between, the path has the old
  file or the whole new one, and the file beside it can stay.
- 0 means that the bytes are on the disk. The name itself can still be lost when the power fails right after, and then the path has the old file,
  or none. Some network folders cannot give a name only when it is free: there `write_file` fails with -22, and nothing is changed.
- Something else that changes the same path at the same moment can win or lose, but the two never mix.
- A read is not one moment: when somebody changes a file while it is read, the bytes can be partly old and partly new. Only ordinary files
  are read, so reading never waits for somebody at the other end: a pipe, a terminal or another device gives -95.
- When the system interrupts a call or does only a part of it, the program goes on with the rest.

**Starting another program.** `let failed = start_program(data, n, from);` ends this program and starts the one in `data`, in the same process.

- It gets the inputs of this program from number `from` on (0 is the name of this program), as they were typed, and the same environment, folder,
  input and outputs. The first of them is what it sees as its own name: in a program that was started as `go tool 5 7`, `from` 1
  gives it the name `tool` and the inputs 5 and 7. Without an input of that number it fails with -22.
- What it returns is what whoever started this program sees. A signal, such as that of Ctrl+C, reaches it like any other program.
- What was printed before is written out first. When that did not work, nothing is started (-5).
- The program stands in memory only and never in a folder, so nobody can change it in between and nothing stays behind. It has to be a program for
  Linux: other bytes give -8, and a script gives -2.
- Nothing is proven about what it does, and it can do everything that you can. So `check` and `build` say it (AP0405) when a program can start others.

**Splitting and waiting on processes.** `let p = split_process();`, `let code = wait_process(p);`, and `end_program(code);` let a program
run work in separate Linux processes.

- `split_process()` writes out what was printed first, so text printed before the split is never printed twice. If flushing fails, it does not
  split and returns -5. Its contract is `-4095 <= p`. After a split, both the parent and the child run the rest of the program from that
  line on. The child inherits copies of the parent's memory and shares open connections, files being written, and the output (stdout and
  stderr) with the parent.
- `wait_process(p)` rejects `p <= 0` or `p > 2147483647` with -10 (`-ECHILD`). Otherwise it waits for that child (retrying if interrupted)
  and gives its exit number `0..255`, `256 + (status & 0x7f)` when a signal ended it (up to 383), or `-errno` below 0. Its contract is
  `-4095 <= code and code <= 383`.
- `end_program(code)` is a statement with no result. It writes out what was printed first; if flushing fails it exits with 74, otherwise with
  `code`, via `exit_group`. Nothing behind `end_program` ever runs.

## Other programs, and the clock

```arcp
fn main() -> (code: u8) {
  let c = connect("/run/user/1000/pulse/native");
  if c < 0 { print_error("nobody is there: ", c); return 1; }
  let question = "hello\n";
  let sent = send_bytes(c, question, 0, 6);
  let mut answer = [0u8; 4096];
  let mut now = wait_until(0);
  let mut tries = 0;
  while tries < 100
    invariant 0 <= now
    decreases 100 - tries
  {
    let got = receive_bytes(c, mut answer);
    if got > 0 { print(answer[0..got]); return 0; }
    if got != -11 { print_error("it has gone"); return 1; }
    if now < 1_000_000_000_000_000 { now = wait_until(now + 10_000_000); }
    tries += 1;
  }
  return 1;
}
```

Four more reach outside, with the same rules for where they can stand. A window, sound and everything else that another program of this computer
offers at a socket can be written with them in ArcProof itself.

| | |
|---|---|
| `connect(path)` | Connects to the socket (a stream) with this path. `c`, an `i32`: the connection, or below 0 why there is none |
| `send_bytes(c, data, from, to)` | Sends `data[from..to]`, or the first part of it. An `i64`: how many bytes went, or below 0 |
| `receive_bytes(c, mut data)` | Puts what is there at the start of `data`, as much as fits. An `i64`: how many bytes came, 0 when the other side has ended, or below 0 |
| `wait_until(time)` | Waits until the clock says `time`. An `i64`: what it says then. With 0, or a time that is over, it only looks at the clock |

**What is known.** `connect` gives at least -4095. `send_bytes` requires `from <= to` and `to <= data.len`, and gives from -4095 to `to - from`.
`receive_bytes` gives from -4095 to `data.len`, and after it nothing is known about any element of `data`, also not about those that did not
change. `wait_until` gives 0 or more. That time goes forward is not known to a proof, also not that it waited long enough: say what to do when not.

**None of them waits, except `wait_until`.** -11 means that nothing is there yet, or that the other side has no room: try again later. Look at how
many bytes went, because it can be fewer. -2 there is no such path, -111 nobody listens there, -32 the other side has gone (this never ends the
program by a signal), -9 this is no connection, -88 it is something else, -36 the path has more than 107 bytes.

The clock counts nanoseconds from some moment before the program started, and never goes back. It says nothing about the date. When there is no clock,
`wait_until` gives 0 and does not wait.

A connection ends with the program, and no other program gets it. There is no network. The variables of the
environment are the file `/proc/self/environ`.

## Operations on bits

For unsigned numbers (`u8`, `u16`, `u32`, `u64`) there are six operations on their bits. Below, `bits` is the number of bits of the type
(8, 16, 32 or 64), and `M = 2^bits - 1` is its largest number. The result has the type of `a`.

| | Meaning | Requires |
|---|---|---|
| `bit_and(a, b)` | a 1 where both have a 1 | `b` of the same type as `a`; a number for `b` has to fit it |
| `bit_or(a, b)` | a 1 where at least one of them has a 1 | the same |
| `bit_xor(a, b)` | a 1 where exactly one of them has a 1 | the same |
| `bit_not(a)` | each bit turned round, which is `M - a` | |
| `shift_right(a, k)` | the bits moved down by `k`, which is `a / 2^k` | `k` of any unsigned type, and `k < bits` (AP0301 when it may not be) |
| `shift_left(a, k)` | the bits moved up by `k`, which is `a * 2^k` | `k` a fixed number from 0 to `bits - 1`; the result has to fit (AP0301) |

They work in code and in contracts.

**What the prover knows.** A shift by a fixed number, `bit_and(a, m)` with a fixed `m = 2^j - 1`, and `bit_not(a)` are written as
`a * 2^k`, `a / 2^k`, `a % 2^j` and `M - a` before anything is proven, so of them everything is known. Of the others it knows what is
always true, and no more:

- each result is from 0 to `M`;
- `bit_and(a, b)` is at most `a` and at most `b`; it is `a` when `a == b` or `b == M`, `b` when `a == M`, and 0 when `a` or `b` is 0;
- `bit_or(a, b)` is at least `a` and at least `b`, and at most `a + b`; it is `a` when `a == b` or `b == 0`, `b` when `a == 0`, and
  `M` when `a` or `b` is `M`;
- `bit_xor(a, b)` is at most `a + b`; it is 0 when `a == b`, `b` when `a == 0`, `a` when `b == 0`, `M - b` when `a == M`, and `M - a`
  when `b == M`;
- when two or three of them have the same `a` and `b`: `bit_and + bit_or == a + b`, `bit_xor == bit_or - bit_and` and
  `bit_xor + 2 * bit_and == a + b`; the order of `a` and `b` does not matter;
- `shift_right(a, k)` is at most `a`; it is `a` when `k == 0`, and 0 when `a == 0`; when `k >= 1`, twice the result is at most `a`.

So `bit_and(a, b) <= a` is proven, but laws about single bits are not, as `bit_and(a, bit_not(a)) == 0` or
`bit_and(a, bit_or(b, c)) == bit_or(bit_and(a, b), bit_and(a, c))`. A loop over the bits, with `shift_right(x, 1)` and `bit_and(x, 1)`, gets
everything that is needed from the fixed forms.

In a contract numbers have no size. There each input of `bit_and`, `bit_or`, `bit_xor` and `shift_right` has to be proven a number of
its type where the operation stands, and `k` below `bits`, as an index has to be inside its array (AP0301). So an operation in a contract
means the same as in code. `bit_and(x - 1, y)` in a contract needs `x >= 1` before it, as in `x >= 1 and bit_and(x - 1, y) == 0`.

A `forall` can have the fixed forms, but not the others (AP0206). Without `--fast`, a built program checks `k < bits` once more before
each `shift_right` by a name.

Signed numbers, `bool`, two inputs of different types, and `shift_left` by a name are refused (AP0103, AP0113). The names `shift_left`,
`shift_right`, `bit_and`, `bit_or`, `bit_xor` and `bit_not` are reserved (AP0102).

## More than one file

```arcp file=lib/shapes.arcp
fn area(width: u32, height: u32) -> (r: u64) = width as u64 * height as u64;
```

```arcp
use math;               // the library that comes with ArcProof
use "lib/shapes.arcp";  // a file of your own

fn main() { print(area(3, max_u32(4, 5))); }
```

`use` goes at the top. Then the functions and constants of that library or file can be used as if they stood here, by their own name and nothing
in front of it: `area(3, 4)`, not `shapes.area(3, 4)`.

- A name means one function or constant in the whole program. Two files with a function or constant of the same name do not go together (AP0102), also when
  one of the two is the library, so nothing is ever replaced silently.
- **`private fn` belongs to its file.** Only that file can call it, also in a contract (AP0101 from another file). So two files can each have
  a `private fn` with the same name, and a file can have a `private fn` with the name of a function of another file: in its own file the
  name means the private one, everywhere else the other one. In its own file nothing else has that name, no function, constant or type (AP0102).
  The line starts with `private fn`, with one space between them. Constants and types cannot be private, nor can `main` (AP0001). A
  `private fn` is proven like any other function, also when nothing calls it, and every call of it has to meet its `requires`.
  `arcproof contract` leaves out private functions and functions whose contract calls one. `arcproof fmt` does not know `private` yet: it
  says AP0001 and leaves the file as it was.
- A file sees its own functions and constants and those of what it uses itself. What a used file uses has to be used here too to be seen here.
- The path starts at the folder of the file that says it, has `/` between folders and ends in `.arcp`. It has only letters, digits,
  spaces, `.`, `_` and `-`. `..` goes one folder up, but never out of the folder of the main file, which is the one that the command names.
  This version follows links in the file system without looking where they lead, and takes a file that is reached in two ways for two files.
- Every file is read once, whoever uses it and how often. Two files can use each other; constants cannot be made of each other in a circle (AP0101), and functions cannot call each other in a circle (AP0204). A function can call itself: see "Functions that call themselves".
- The `main` of a used file does not belong to the program and is not looked at. So a file can also be started by itself.
- Everything in all files is proven, each function by itself. A caller knows only the `ensures`, whatever file the function is in.

A program has at most 1000 files and 2,200,000 bytes in all of them together (AP0002). When it is mostly code and has few remarks, the compiler can run out of
room before that. Then it says so and ends with 3: nothing is ever left out.

### The library

`use text;` gives these, for arrays of bytes. All of them say everything about their result.

| Function | What it gives | Requires |
|---|---|---|
| `text_end(t)` | the first place with a 0, or `t.len`: the length of a text that `main` got | |
| `find_byte(t, from, to, c)` | the first place with the byte c, or `to` | `from <= to <= t.len` |
| `is_word(t, from, to, w)` | whether `t[from..to]` is exactly the text w | `from <= to <= t.len` |
| `same_bytes(a, b)` | whether both are equally long and all bytes are the same | |

`use math;` gives these. Every name ends in a type, which is the type of all its inputs and of its result: `max_u32(a, b)`.

| Function | For | What it gives | Requires |
|---|---|---|---|
| `min(a, b)`, `max(a, b)` | all types | the smaller, the larger | |
| `clamp(x, low, high)` | all types | what is nearest to x from low to high | `low <= high` |
| `abs(x)` | `i8` to `i64` | how far x is from 0 | x is not the lowest number of the type |
| `sign(x)` | `i8` to `i64` | -1, 0 or 1 | |
| `divide_up(a, b)` | `i32 i64 u32 u64` | a / b, rounded up | `a >= 0 and b > 0` |
| `root(x)` | `i32 i64 u32 u64` | the square root, rounded down | `x >= 0` |
| `digit_count(x)` | `i32 i64 u32 u64` | how many digits x has | `x >= 0` |
| `power(base, exponent)` | `i32 i64 u32 u64` | base to the power, or the highest number of the type when that does not fit | both `>= 0` |
| `gcd(a, b)` | `i32 i64 u32 u64` | the greatest number that divides both; for 0 and 0 it is 0 | both `>= 0` |
| `digit_sum(x)` | `i32 i64 u32 u64` | the digits added up | `x >= 0` |

The contracts of the last three allow more than one answer, because a contract cannot say "divides" or "and so on" yet. For `power` it is
exact up to exponent 2. For `gcd` it says that the result is not above any of the two that is not 0. For `digit_sum` it says that the result is at most x, and has the
same rest as x when divided by 9. That they give the right answer is tested, not proven. All others allow one answer only. `arcproof library math` shows the source, with every contract.

The library is written in ArcProof and is not trusted. What a program uses of it is proven again with that program, which
takes little time. What it does not use is left out.

The folder `library/` has more: numbers to text and back, sorting, searching, more about texts. These files are not inside the compiler. Put the folder
beside your program and write `use "library/write.arcp";`. [docs/library.md](docs/library.md) shows every function with an example.

## Structs and enums

```arcp
struct Range { low: i32, high: i32 }
  invariant low <= high

enum Token { Number(i64), Plus, Minus }

fn value(t: Token) -> (r: i64)
  ensures t is Token::Plus implies r == 1
  ensures match t { Token::Number(n) => r == n, Token::Plus => true, Token::Minus => r == 0 }
{
  match t {
    Token::Number(n) => { return n; }
    Token::Plus => { return 1; }
    Token::Minus => { return 0; }
  }
}
```

- They are values. `let b = a;` and giving one to a function make a copy, and changing one never changes another.
- A struct is always made with all its fields, in any order. `p.x = 3;` changes one field of a name made with `let mut`, also
  deeper, as in `line.end.x = 3;`.
- `==` and `!=` compare whole values: every field, or the case and its fields. There is no `<`, and `print` shows only numbers
  and yes/no values.
- A `match` looks at an enum and names every case, in any order; there is no `_ =>`. The fields of a case only have a name in the
  part of the `match` for that case, and there is no other way to read them. They are copies, so they stay the same when the value that was looked
  at changes. `_` is for a field that is not used. Another case can use the same names again.
- A `match` that is a statement has a block after each `=>`. One that gives a value has a value and a comma.
- An array can hold structs and enums, also structs with an `invariant` and structs with enums in them: `let mut a = [Point { x: 1, y: 2 }; 10];`,
  `let mut t = [Token::Plus; 4];`, `a[i].x += 1;`, `a[i] = p;`, `t[i] = Token::Number(5);`, `match t[i] { ... }`, and in a contract
  `forall i in 0..a.len: a[i].x >= 0`. Each part of the element becomes an array of its own (for an enum: the number of its case and the fields of all
  cases), so every question about places in an array is asked as for numbers. What is always true of the element (see "Rules that belong to a struct")
  is true of every element: it is a `forall` over the array in each `requires`, `ensures` and loop `invariant` where the rules of a value stand.
  Not there yet (AP0112): a function that gives back an array of structs or enums (change it in place with `mut`), and a struct that holds an array.
- `main` takes no structs, because its inputs are numbers, `bool`s and texts (AP0109).
- A type is known in the whole file, also above the line where it stands, and in files that `use` this one. Its name belongs to it alone in the whole program, and a
  field cannot have the name of a constant that stands above it (AP0102). A field can be called like an input or another name.
- A type cannot hold itself. A value has at most 64 numbers and yes/no values in all, with those of every case, and an enum at most 100 cases.
- "Maybe there is none" is an ordinary enum: `enum Maybe { None, Some(i32) }`. It can be called `Option`, but there is only one of a
  name, so each type that can be missing needs an enum of its own. For one `Option<T>` types would need inputs.

A contract asks for the case with `t is Token::Number`, for the whole value with `r == Token::Number(3)`, and says something about the
fields with a `match` that gives yes or no. In a contract a struct or a case is only something to compare with: its numbers have no size, and it does not
have to meet its `invariant`. One-line functions can take structs and enums and give one, in contracts too:
`fn moved(p: Point, by: i32) -> (r: Point) = Point { x: p.x + by, y: p.y };`.

### Rules that belong to a struct

The `invariant` lines after a struct say what is always true of it. They use its fields as names, and can use constants. They cannot
call a function, also not a one-line one, and have no `forall` (AP0205).

- They are proven where a value is made (AP0320), whether it is used or not, and after a change of a field.
- **Changes of fields of one name that stand right after each other count as one change**, and the rules are proven once, after the last one.
  `r.low = 5; r.high = 9;` is one change, so it does not matter that `r` breaks its rule in between. Any other statement ends the
  change, also `r = ...;`, a change of another name, an `if` or the end of a block. It also ends in front of a change whose new value
  uses `r`, or a struct or enum in it, as a whole, as in `r.high = size(r);`. Reading a single number such as `r.low` does not end it.
- After a change, the rules of the whole name are proven, with those of the structs in it.
- **In an array each change of a field of an element counts by itself**: after `a[i].low = 5;` the rules of `a[i]` are proven at once, whatever
  follows. To change several fields of an element in one step, give it a whole new value: `a[i] = Range { low: 5, high: 9 };`.
- They are known of every input, of every result of a call, of the fields of a case, and of a name that a loop changes, without
  writing them again. A loop only forgets the fields that it changes; `p = ...;` changes all of them. Of an array of such values they are known for every
  element: of an input, and of an array that a loop or a call with `mut` changes. A function with a `mut` array of them has to keep them for every
  element, and its caller knows them after the call.
- Rules that no value can meet are an error (AP0321).

### How it is proven and built

`compiler/types/shapes.arcp` takes structs and enums apart before the conditions are made: a struct becomes its fields, and an enum the number of its case and the
fields of all cases, where those of the other cases are 0 or false. So the rest of the compiler only knows numbers and yes/no
values, and a proof about a struct is a proof about its fields. What is always true of a type becomes a `requires`, an `ensures` and a
loop `invariant`, which are proven like those in the text; for an array of such values it is `forall k in 0..a.len:` and the rules of `a[k]`.
So it is asked wherever an array goes into a function, comes out of one through `mut`, or goes around in a loop, and never believed without a proof.
An example in an error is put together again: `p = Point { x: 3, y: -1 }`.

## Loops

```arcp
fn count(n: u32) -> (k: u32)
  ensures k == n
{
  let mut c: u32 = 0;
  while c < n
    invariant 0 <= c and c <= n
    decreases n - c
  { c = c + 1; }
  return c;
}
```

`invariant` says what stays true. There can be none or many; `a and b` counts as two. `decreases` says why the loop ends: one
number that is 0 or more whenever the condition is true, and smaller after each pass. It is always there. For each loop these
are proven, in this order:

1. Each invariant is true when the loop is reached, also if it then never runs (AP0310).
2. Working out the condition stays in range, before every pass and after the last one (AP0301, AP0302, AP0305).
3. When the condition is true, `decreases` is 0 or more (AP0308).
4. Everything in the body, for a pass that can be any of them.
5. At the end of a pass each invariant is true again (AP0307), and `decreases` is smaller than at its start (AP0309).

What is known, and where:

- About names that the loop changes, also in an `if` or a loop inside it: in the condition and at the start of a pass only
  the invariants, in the body also the condition, and after the loop the invariants and the opposite of the condition. What
  they were before the loop is forgotten, so an invariant has to say it if it matters.
- About all other names: everything that was known before the loop.
- `invariant` and `decreases` can use every name that can be seen before the loop, but no names from the body and not the
  result.

And so:

- A `return` in the body has to meet the `ensures` with what is known at its place. The invariants do not have to be true there,
  and `decreases` does not have to be smaller. A path that returns has no next pass.
- After a loop the program always counts as going on, even after `while true`, so a `return` is needed there too.
- A loop inside another one is proven by itself, once, for any pass of the outer one. Its invariants have to say what the
  outer loop needs about the names that both change.
- `decreases` may be below 0 after the last pass, as `n - k` is when k goes up by 2.
- `decreases` cannot overflow: `n - k` is a true difference, also when n and k are `u8` and k is larger.
- In `main` a loop can print. Printing changes nothing that a proof is about.

## Functions that call themselves

```arcp
fn gcd(a: u64, b: u64) -> (r: u64)
  decreases b
  ensures b == 0 implies r == a
  ensures (a > 0 or b > 0) implies r > 0
{
  if b == 0 { return a; }
  return gcd(b, a % b);
}
```

A function that calls itself says with `decreases` in its head why that ends: one number, made of its inputs, the lengths of its
arrays, fixed numbers and constants, with `+`, `-`, `*`, `/` and `%`. As in every contract, numbers have no size there. At each call
of itself these are proven, with the inputs of that call put in:

1. The number is 0 or more (AP0312).
2. It is smaller than the number for the inputs of the function that calls (AP0313). The inputs cannot change, so that is the number
   it had when it started.

Then each call gives a number that is smaller than the one before, and all of them but the first are 0 or more: there can only be
finitely many calls inside each other. As at every call, the `requires` of the function is proven there (AP0302), and then its `ensures`
is believed. That is sound because of the number: the `ensures` holds for the calls whose number is 0 or below, which cannot call
the function again, then for those with 1, and so on upwards. The two questions are asked after the `requires`, so they can use them.

In this version:

- Only calls of the function itself. Functions that call each other in a circle are refused (AP0204), also with `decreases`.
- It has a body: a one-line function cannot call itself, and has no `decreases` (AP0204). `main` has no `decreases` (AP0109).
- It makes no array of its own: no array in a `let`, no `[0; n]`, no text, no call that gives back an array, and no `mut` input or
  array as its result (AP0204). Arrays have one place for all calls (see "What `build` makes"), and calls of the same function that
  run at the same time would overwrite each other's. Its inputs can be arrays, and it can give them to the calls of itself.
- A function with `decreases` that does not call itself is proven as if it had none.
- A function with `decreases` is always proven again, never taken from what is remembered in `.arcproof/store/`.

The proof says that the calls end, not that the stack holds them all: each call that runs needs a few words of it, and 10,000,000
calls inside each other need more than a program has. So a program with such functions keeps, when it starts, the lowest place that
the stack may reach, 7 MiB below where it starts. Each such function looks at it first, also with `--fast`, because it is about the
computer and not about something proven. When there is not enough room, the program writes

```text
this program stops: its calls inside each other need more than the 7 MiB of the stack that it may take
```

on the error output and ends with 71, before anything is written in a wrong place. Linux gives a program 8 MiB of stack unless it is
told otherwise; with less, or with very large inputs and environment, the system can stop it by a signal before that, which is also a
stop and never a wrong value. Such a function is never written in the place of its calls.

## Why every question can be settled

Each proof condition is made of yes/no values and linear comparisons (sums of variables times fixed numbers) between
whole numbers, and each of those has a lowest and a highest value. There are finitely many cases, so an answer always exists
and can be found. A loop adds no other kind of question: its body is looked at once, for values that the invariants allow.

A product of two variables is not such a sum. It gets a variable of its own, and the compiler uses facts that are true for every
product: for any fixed c and d, (x - c) * (y - d) is at least 0 when x and y are on the same side of c and d, and at most 0 when
they are not. When a proof fails at values where the product is wrong, it adds these facts for exactly those values and looks
again, for a limited number of times. So the answer is a proof, an example that really fails, or "could not settle this" (AP0392).

An element that is read gets a variable too, and so does each `forall`: a yes/no one. What is added are facts that are true by
definition, in the same way: only where an example breaks them.

- The same place in the same array gives the same element.
- After `a[k] = v` the element at k is v, and every other one is what it was.
- An element has the range of its type, or of the values that were put in the array where those can be outside it: `[x + 1]` in a
  contract, or a value that fits only on the path that calculates it. There, and only there, it is known to fit.
- A `forall` that is true is true for one certain place. The place is taken from what the question already talks about, or, if none
  of those is wrong, from the example: whole arrays are made of it, where an element that was not read is like the nearest one before
  it, and then it is looked at where the `forall` is false.
- A `forall` that is false is false at some place, which gets a name.

An array has finitely many elements, so an answer always exists here too, but it can need a fact for every one of them. After 60 rounds,
or when not all places of a `forall` could be looked at, the answer is "could not settle this" (AP0393). It is never "proven".

Finding an answer can take long, so there is a limit. It counts the steps of the search, not seconds: a slow or busy computer
gives the same answer as a fast one. At the limit the compiler gives up and says so (AP0390). The limit is for each search: a question that needs
many rounds can take minutes, and there is no limit yet for a whole program. Whatever is not settled counts as not proven.

## Errors

[docs/errors.md](docs/errors.md) has a wrong and a right program for each code.

| Code | Meaning |
|---|---|
| AP0001 | This is not ArcProof |
| AP0002 | The file is too large or nested too deeply |
| AP0101 | Unknown name |
| AP0102 | Name used twice |
| AP0103 | Wrong type |
| AP0104 | Changing something that is not `let mut`, and no `mut` input |
| AP0105 | The number does not fit its type |
| AP0106 | A path ends without `return` |
| AP0107 | Code after a `return` never runs |
| AP0108 | Wrong number of inputs |
| AP0109 | `main` has the wrong shape, or is missing in a build |
| AP0110 | `print` or `print_error` outside `main` |
| AP0111 | A loop without `decreases` |
| AP0130 | A file cannot be read |
| AP0131 | A `use` with a wrong path, or one that leads out of the folder of the program |
| AP0132 | There is no library with this name |
| AP0112 | An array has a length or elements that it cannot have |
| AP0113 | A constant that is not fixed |
| AP0115 | A call changes an array and gets it in another input too |
| AP0116 | A call that changes arrays is a part of something else, or its result is not used |
| AP0117 | `old(a)` where it has no meaning |
| AP0118 | `mut` is missing or too much, at an input or in a call |
| AP0120 | A `match` leaves out a case |
| AP0121 | A struct is made without one of its fields |
| AP0122 | A type that holds itself |
| AP0123 | A field of a case is read outside a `match` |
| AP0202 | Dividing by a variable in a contract |
| AP0203 | Dividing by zero |
| AP0204 | Functions that call each other in a circle, or a function that calls itself in a way that this version cannot prove |
| AP0205 | A call in a contract of a function that is not one line, `as` in a contract, or `implies` or `forall` outside one |
| AP0206 | This cannot stand in a `forall` |
| AP0207 | A call that reaches outside stands inside something else |
| AP0301 | A calculation may not fit its type |
| AP0302 | A call may not meet a `requires` |
| AP0303 | An `ensures` may be false |
| AP0304 | No input can meet the `requires` |
| AP0305 | `as` may change the value |
| AP0306 | A division may be by zero |
| AP0307 | A pass of the loop may break an `invariant` |
| AP0308 | `decreases` may be below 0 while the loop still runs |
| AP0309 | A pass of the loop may not make `decreases` smaller |
| AP0310 | An `invariant` may be false when the loop starts |
| AP0311 | An index may be outside its array |
| AP0312 | At a call of itself, `decreases` may be below 0 |
| AP0313 | A call of itself may not make `decreases` smaller |
| AP0320 | A value may break the `invariant` of its struct |
| AP0321 | No value can meet the `invariant` of a struct |
| AP0390 | Gave up at the limit |
| AP0391 | The checker refused the prover's proof: a mistake in ArcProof, please report it |
| AP0392 | No proof and no example found for a product of variables |
| AP0393 | No proof and no example found for a `forall` |

Under each error stands the line of the source with a mark under the place. Of what is wrong with the text (AP0001)
one thing is reported for each line. Errors of names and types are looked at when the text is right, and proofs when names and types are right too. One run
reports several of the same kind, at most 20.

A message says what is wrong and where, for which values, and often what helps. The example is always possible as far as the compiler knows. When a
loop or a call came before it, that may be more than the program really does: the invariants, or the `ensures` of the called function, allow it, but
maybe no run gets there. The message says so. Then either the program is wrong, or an invariant or an `ensures` is missing. Of an array only
the elements that matter are shown, as `a[3] = 7`.

When a function with a loop is refused, the compiler looks for invariants that are missing. If it finds some that are enough to prove the function,
the message has them: "Put this in front of `decreases` on line 8, and it is proven". Hints and examples are not trusted. They are only text about a
program that is refused already.

A remark is no error: it says what a proven program allows but probably does not mean. It does not change the exit number, the answer
`proven` or a byte of what `build` writes, and it is not trusted. `check` gives these, after `proven`, on the error output:

- AP0403, about a function of the file that is checked: its contract promises nothing about its result. It has no `ensures`, or none of them
  names a result or an array that the function changes. An `ensures` with a product, a division, a call or a `forall`, or a `requires` with one,
  can be a fact that a caller could not find by itself, as in `requires a <= b ensures a * c <= b * c`; then nothing is said.
- AP0404, about a function of the file that is checked: it starts with `let mut r = a;` and gives `r` back, so it could change the array of
  its caller in its place, as `x = f(x)`. But `a` is looked at after that line, so every call copies all of it. The remark stands where `a` is
  looked at. Only for 256 bytes or more, or for an array of any length. The rules are those by which `build` decides it (see "Arrays").
- AP0405, given by `check` and `build`: this program can start other programs.

Only the main file gets AP0403 and AP0404: what another file or the library promises is said when that file is checked. `explain` also knows
AP0401 (an `ensures` whose condition in front of `implies` is never true) and AP0402 (a condition that always comes out the same); they need
the prover, and are not given yet.

`check --json` prints one line: `file`, `proven`, `problems` and `remarks`. The option can stand in any place. A problem has `code`, `line`, `column`,
`text`, `example` (values by name), `after` (what a whole pass of a loop made of them, when that is what goes wrong), `certain` (false when a loop or a
call came before it, so that maybe no run gets there), `hint`, `add` (invariants that are enough to prove the function, each with the `line` and
`column` where it goes), `file` (the file it is in) and `source` (that line of the file). A remark in `remarks` has the same fields.

Exit codes: 0 proven, 1 not proven, 2 not valid ArcProof or a wrong command, 3 not settled (AP0390, AP0392 or AP0393) or no room for something, 4 proven but not
built.
