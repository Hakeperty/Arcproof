# ArcProof

A small language whose compiler refuses a program until it has proven it. Files end in `.arcp`. This page says what
the compiler accepts today (stage C: arrays and constants). Structs, enums and recursion come in later stages.

```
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

`arcproof check file.arcp` proves it, `arcproof build` also makes a program, and `arcproof run` starts that program.

## What a proof means

When `check` says a file is proven, then for every function and every input that meets its `requires`:

- it returns, and each `ensures` is true of what it returns, as long as the computer has the memory to run it. Every loop
  ends, but that is not a promise that it ends soon;
- each `invariant` is true whenever its loop comes to its condition;
- no calculation leaves the range of its type, and nothing is divided by zero;
- each function it calls gets inputs that meet that function's `requires`;
- every index is inside its array, in the code and also in the contracts.

It does not mean that the contract says what you wanted. These parts are trusted, which means tested but not proven: `parser.rs`,
`ast.rs`, `types.rs`, `forall.rs` (what may stand in a `forall`), `vcgen.rs` and `vcgen/arrays.rs` (make the conditions),
`arrays.rs` (what is true of arrays and of `forall`), `products.rs` (what is known about x * y), `logic.rs`, `bigint.rs`,
`kernel.rs` (the checker), `lib.rs` (sees to it that every condition was checked), `lengths.rs` (one function for each length), `x86.rs` and `x86/arrays.rs` (write the machine code). So are
the Rust compiler that builds ArcProof itself, the operating system and the processor.
The prover (`prove.rs` and `simplex.rs`) is not trusted: its answer counts only when the checker accepts it. `instances.rs` is not trusted:
it chooses which true facts about arrays are used. The search for missing invariants
(`suggest.rs`), the hints (`help.rs`) and the remarks (`remarks.rs`) are not trusted either: they only offer text. `files.rs` finds the
files of a program. Everything it finds is proven and nothing else is compiled, so a mistake there cannot make something false count as
proven, but it could take another file than you meant.

## What `build` makes

One executable for Linux on x86-64, written directly by ArcProof. No other compiler, assembler or linker is used, and the
program needs no libraries. Other systems can `check`, but not `build` yet. Nothing is written until everything is proven.

The calculations are proven to fit, and the program checks them again while it runs. If one ever fails, which would be a mistake
in ArcProof, the program stops instead of going on with a wrong number. Every index is checked again in the same way.

Arrays are not on the stack. Each `let` with an array has its own place, which is there from the start and takes nothing in the
file. All of them together can take 1 GB; for more, `build` says so and ends with 4. A function that takes an array of any length
is made once for each length that the program calls it with.

A program ends with 0, with 64 when it did not get the inputs that `main` asks for, or with 74 when something it printed could not be
written. `arcproof run` ends with the same number, or with
128 plus the number of the signal when the program was stopped.

`-o` replaces a file only when that file is a program that ArcProof made.

## Grammar

```
file      = { "use" ( name | text ) ";" } { constant | function }
constant  = "const" name [ ":" type ] "=" expr ";"
function  = "fn" name "(" [ params ] ")" "->" "(" name ":" type ")"
            { "requires" expr | "ensures" expr } ( block | "=" expr ";" )
          | "fn" "main" "(" [ params ] ")" { "requires" expr } block
params    = param { "," param } [ "," ]
param     = name ":" type
type      = "bool" | "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64"
          | "[" type [ ";" length ] "]"
length    = a fixed expr | name ".len"
block     = "{" { statement } "}"
statement = "let" [ "mut" ] name [ ":" type ] "=" expr ";"
          | name [ "[" expr "]" ] ( "=" | "+=" | "-=" | "*=" ) expr ";"
          | "if" expr block [ "else" ( block | if ) ]
          | "while" expr { "invariant" expr } "decreases" expr block
          | "return" expr ";"
          | "print" "(" ( expr | text ) { "," ( expr | text ) } ")" ";"
```

Expressions, from the loosest to the tightest: `implies` (contracts only, groups to the right), `or`, `and`, `not`,
comparisons `== != < <= > >=`, `+ -`, `* / %`, `as type`, unary `-`, `a[i]` and `a.len`, then numbers, `true`, `false`, names, calls,
parentheses, `if test { a } else { b }`, which gives a value and needs both sides, and arrays: `[1, 2, 3]` or `[0; 200]`, which is
200 times a 0. `forall i in 0..n: test` (contracts only) can stand where a comparison can, and right of `==` and `!=`. Its test goes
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
- Parameters cannot be changed. A name that can be seen cannot be made again. A name made in a block is gone when that block
  ends, and from there on it can be made again. The body may also use the name of the result: `let r = ...; return r;`.
- A number whose type nothing else decides is an `i64`, or a `u64` when it is too large for that. After `let x = ` such a large
  number is always a `u64`. A number that is written with its type, as in `5u8`, has exactly that type.
- After a call, the caller knows only what the called function's `ensures` says.
- `invariant` and `decreases` are contracts too: numbers have no size limit there, and they cannot use `as`. Contracts can call
  only one-line functions.
- `main` returns nothing and has no `ensures`. Only `main` can print. It can take numbers and `bool`s as inputs, but no
  arrays yet. See below.

## Inputs of a program

```
fn main(cents: u32, express: bool)
  requires cents <= 100_000
{ ... }
```

`arcproof run post.arcp 250 true`, or the built program with `250 true` after its name, gives `main` these values. When the
program starts it checks them: as many as `main` takes, each a whole number in digits (with a `-` in front where the type has a
sign) that fits its type, or `true` or `false`, and every `requires` of `main` true. If not, nothing of `main` runs: the program
says on the error output what it needs, and ends with 64 (or, as with any output, by a signal when nobody reads it any more). So
the proof can count on the `requires`, whoever starts the program.

Because the program itself works out what `main` requires, that is code and not a contract: numbers there have the size of
their type, calculations are proven to fit (AP0301), functions and `as` can be used, and `implies` cannot. Each `requires` can
count on the ones before it. A `main` without inputs has no `requires`, and does not look at what it is started with.

## One-line functions

```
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
- A one-line function can call other one-line functions. There is no recursion, so filling in ends. More than 1000 calls
  inside each other for one contract are refused (AP0002).
- An array can be an input, and then every place that is read has to be inside it for the inputs that the contract gives (AP0311).
  The result is always one number or `bool`, and the value has no `forall` in it.
- The function can be in another file, or in a library, that this file uses.

## Constants

```
const WIDTH = 10;
const HEIGHT = 20;
const CELLS = WIDTH * HEIGHT;
const START: [u8; 4] = [3, 1, 4, 1];
```

A constant is made of numbers and earlier constants, and stands above its first use. It can be used everywhere: in types, contracts
and code. Without a type it is the same as writing the number at that place. A constant array needs its type. No function, input or
other name can be called the same where the constant can be seen (AP0102). A file sees the constants of the files that it uses, as it
sees their functions: see "More than one file".

## Arrays

```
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
no two names for one array, and nothing that a function does can be seen from outside except its result. All else follows:

- An input cannot be changed. A function that changes an array takes the old one, starts with `let mut r = a;` and returns the new
  one. In its contract `a` is the array before and `r` the array after. The caller writes `x = put(x, 1, 7);`.
- About elements that were not changed the caller knows what the contract says, and nothing more. The line for it is always the same:
  `ensures forall i in 0..a.len: i != k implies r[i] == a[i]`.
- In the same way a loop that changes an array has to say in an `invariant` what stays as it was.
- `x = f(x)` copies nothing when `f` starts with `let mut r = a;`, does not use `a` after it, and returns `r`. On other paths it can
  return something else, such as `return g(r);`. This is only faster. It never changes what a program does. When only a later use of `a`
  stands in the way, a remark says so (AP0404).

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

### `forall`

`forall i in 0..n: test` is true when the test is true for every i from 0 up to n - 1. The end does not count, so `0..a.len` is all
of an array, and when the end is not above the start it is true. With two names it is about pairs:
`forall i in 0..a.len, j in i..a.len: a[i] <= a[j]` says that the array is in order.

Inside it, three rules:

1. The names can be compared, added, subtracted, and multiplied or divided by a fixed number (also `%`). Not multiplied with each
   other or with another name. No `if` about them.
2. An index has at most one of the names in it, and no element. So not `a[y * WIDTH + x]` with both x and y from the `forall`: a rule
   about all cells is written with one name, with `i / WIDTH` for the row and `i % WIDTH` for the column.
3. No `forall` in a `forall`. "For every row there is a cell" cannot be said. And no name of the `forall` goes into a function that is
   called: write out what that function calculates. `forall i in 0..half(n): ...` is allowed.

Say that an array is in order for every pair, as above. From `a[i] <= a[i + 1]` alone only elements that are close to each other can
be compared: what is known about element 0 and element 300 would need 300 steps, and is not settled (AP0393).

`not forall ...` is allowed, and means that there is a place where the test is false.

## More than one file

```
use math;               // the library that comes with ArcProof
use "lib/shapes.arcp";  // a file of your own

fn main() { print(area(3, max_u32(4, 5))); }
```

`use` goes at the top. Then the functions and constants of that library or file can be used as if they stood here, by their own name and nothing
in front of it: `area(3, 4)`, not `shapes.area(3, 4)`.

- A name means one function or constant in the whole program. Two files with a function or constant of the same name do not go together (AP0102), also when
  one of the two is the library, so nothing is ever replaced silently.
- A file sees its own functions and constants and those of what it uses itself. What a used file uses has to be used here too to be seen here.
- The path starts at the folder of the file that says it, has `/` between folders and ends in `.arcp`. It has only letters, digits,
  spaces, `.`, `_` and `-`. `..` goes one folder up, but never out of the folder of the main file, which is the one that the command names.
  A link that leads out of there is refused too (AP0131). For a file that is reached by a link, the folder is the one it is really in.
- Every file is read once, whoever uses it and how often. Two files can use each other; constants cannot be made of each other in a circle (AP0101), and functions cannot call each other in a circle (AP0204).
- The `main` of a used file does not belong to the program and is not looked at. So a file can also be started by itself.
- Everything in all files is proven, each function by itself. A caller knows only the `ensures`, whatever file the function is in.

A program has at most 1000 files and 16 MB, and one file at most 1 MB (AP0002).

### The library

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

The library is an ArcProof program (`library/math.arcp`) and is not trusted. What a program uses of it is proven again with that program, which
takes a few thousandths of a second. What it does not use is left out.

## Loops

```
while k < n
  invariant 0 <= k and k <= n
  decreases n - k
{ k = k + 1; }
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

### Invariants that are offered

When a proof fails in or after a loop, the compiler looks for a limited time for invariants that are missing. If it finds
enough to prove the whole function, it shows them as lines to put in the source. It never uses one by itself: the text in the
file is what is proven, and whether a program is accepted does not depend on this search. `suggest.rs` is not trusted.

## Why every question can be settled

Each proof condition is made of yes/no values and linear comparisons (sums of variables times fixed numbers) between
whole numbers, and each of those has a lowest and a highest value. There are finitely many cases, so an answer always exists
and can be found. A loop adds no other kind of question: its body is looked at once, for values that the invariants allow.

A product of two variables is not such a sum. It gets a variable of its own, and the compiler uses facts that are true for every
product: for any fixed c and d, (x - c) * (y - d) is at least 0 when x and y are on the same side of c and d, and at most 0 when
they are not. When a proof fails at values where the product is wrong, it adds these facts for exactly those values and looks
again, up to 24 times. So the answer is a proof, an example that really fails, or "could not settle this" (AP0392).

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
gives the same answer as a fast one. One condition may take 1500 million units of work, about 10 seconds, and a whole program six
times that. All rounds for one condition share its limit. Only when that takes more than 2 minutes for a condition, or 10 for the program, does the clock end it. At the limit
the compiler gives up and says so (AP0390). Whatever is not settled counts as not proven.

## Errors

| Code | Meaning |
|---|---|
| AP0001 | This is not ArcProof |
| AP0002 | The file is too large or nested too deeply |
| AP0101 | Unknown name |
| AP0102 | Name used twice |
| AP0103 | Wrong type |
| AP0104 | Changing something that is not `let mut` |
| AP0105 | The number does not fit its type |
| AP0106 | A path ends without `return` |
| AP0107 | Code after a `return` never runs |
| AP0108 | Wrong number of inputs |
| AP0109 | `main` has the wrong shape, or is missing in a build |
| AP0110 | `print` outside `main` |
| AP0111 | A loop without `decreases` |
| AP0130 | A file cannot be read |
| AP0131 | A `use` with a wrong path, or one that leads out of the folder of the program |
| AP0132 | There is no library with this name |
| AP0112 | An array has a length or elements that it cannot have |
| AP0113 | A constant that is not fixed |
| AP0202 | Dividing by a variable in a contract |
| AP0203 | Dividing by zero |
| AP0204 | Recursion (not there yet) |
| AP0205 | A call in a contract of a function that is not one line, `as` in a contract, or `implies` or `forall` outside one |
| AP0206 | This cannot stand in a `forall` |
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
| AP0390 | Gave up at the limit |
| AP0391 | The checker refused the prover's proof: a mistake in ArcProof, please report it |
| AP0392 | No proof and no example found for a product of variables |
| AP0393 | No proof and no example found for a `forall` |

`arcproof explain AP0303` says more about a code, with a wrong and a right program. `arcproof check file.arcp --json` prints the same
errors for tools.

Under each error stands the line of the source with a mark under the place. One run reports several errors, up to 20 about the
text and the types of all files together. What is missing because a file was not found or not read whole is not reported again. The compiler says only what does not depend on an earlier error: about a line that could not be read it says
one thing, about a name whose `let` is wrong it says nothing more, and proofs are looked at when everything else is right.
What a hint has between backquotes is ArcProof. `help.rs` writes the hints and is not trusted: a file with any error is refused,
whatever a hint says.

### Remarks

A program that is proven can still not be what was meant. `check` then also writes remarks. They do not change the exit code, and
`build` and `run` do not show them.

| Code | Meaning |
|---|---|
| AP0401 | An `ensures` says nothing, because the condition in front of its `implies` is never true |
| AP0402 | One side of an `if`, or a loop, never runs, because the condition is always the same |
| AP0403 | The contract of a function promises nothing about its result |
| AP0404 | Every call of a function copies a whole array that it could change in its place (256 bytes or more) |

A remark is itself proven, with the same checker, so it is never a guess (AP0404 only says what `build` makes). The compiler looks for them for at most 2 seconds, and
says nothing when it did not find a proof. As with every proof, only the `ensures` of a called function counts, and only the
invariants after a loop. Of an `if` that chooses between two whole arrays nothing is said. `remarks.rs` is not trusted: it only offers text.

Of an array only the elements that matter are shown, as `a[3] = 7`. One that is not shown is like the nearest one before it that is.

The example shown with an error is always possible as far as the compiler knows. When a loop or a call came before it, that may
be more than the program really does: the invariants, or the `ensures` of the called function, allow it, but maybe no run gets
there. The message says so. Then either the program is wrong, or an invariant or an `ensures` is missing.

`check --json` prints one line: `file`, `proven`, `problems` and `remarks`. The option can stand in any place. A problem has `code`, `line`, `column`, `text`, `example` (values by
name), `after` (what a whole pass of a loop made of them, when that is what goes wrong), `certain` (false when a loop came before it,
so that maybe no run gets there), `hint`, `add` (invariants that are enough to prove the function, each with the `line` and
`column` where it goes), `file` (the file it is in, as seen from where the command runs; `<math>` is the library), and `source` (that
line of the file). Remarks have the same fields, and are only about your own files, not about the library. The `file` in front of
`proven` is the main file.

Exit codes: 0 proven, 1 not proven, 2 not valid ArcProof, 3 not settled (AP0390, AP0392 or AP0393), 4 proven but not built.
