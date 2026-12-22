# ArcProof

A small language whose compiler refuses a program until it has proven it. Files end in `.arcp`. This page says what
the compiler accepts today (stage B). Arrays, structs, enums and recursion come in later stages.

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
- each function it calls gets inputs that meet that function's `requires`.

It does not mean that the contract says what you wanted. These parts are trusted, which means tested but not proven: `parser.rs`,
`ast.rs`, `types.rs`, `vcgen.rs` (makes the conditions), `products.rs` (what is known about x * y), `logic.rs`, `bigint.rs`,
`kernel.rs` (the checker), `lib.rs` (sees to it that every condition was checked) and `x86.rs` (writes the machine code). So are
the Rust compiler that builds ArcProof itself, the operating system and the processor.
The prover (`prove.rs` and `simplex.rs`) is not trusted: its answer counts only when the checker accepts it. The search for missing invariants
(`suggest.rs`) is not trusted either: it only offers text. `files.rs` finds the files of a program. Everything it finds is proven and nothing else
is compiled, so a mistake there cannot make something false count as proven, but it could take another file than you meant.

## What `build` makes

One executable for Linux on x86-64, written directly by ArcProof. No other compiler, assembler or linker is used, and the
program needs no libraries. Other systems can `check`, but not `build` yet. Nothing is written until everything is proven.

The calculations are proven to fit, and the program checks them again while it runs. If one ever fails, which would be a mistake
in ArcProof, the program stops instead of going on with a wrong number.

A program ends with 0, with 64 when it did not get the inputs that `main` asks for, or with 74 when something it printed could not be
written. `arcproof run` ends with the same number, or with
128 plus the number of the signal when the program was stopped.

`-o` replaces a file only when that file is a program that ArcProof made.

## Grammar

```
file      = { "use" ( name | text ) ";" } { function }
function  = "fn" name "(" [ param { "," param } [ "," ] ] ")" [ "->" "(" name ":" type ")" ]
            { "requires" expr | "ensures" expr } block
param     = name ":" type
type      = "bool" | "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64"
block     = "{" { statement } "}"
statement = "let" [ "mut" ] name [ ":" type ] "=" expr ";"
          | name "=" expr ";"
          | "if" expr block [ "else" ( block | if ) ]
          | "while" expr { "invariant" expr } "decreases" expr block
          | "return" expr ";"
          | "print" "(" ( expr | text ) { "," ( expr | text ) } ")" ";"
```

Expressions, from the loosest to the tightest: `implies` (contracts only, groups to the right), `or`, `and`, `not`,
one of `== != < <= > >=`, `+ -`, `* / %`, `as type`, unary `-`, then numbers, `true`, `false`, names, calls,
parentheses and `if test { a } else { b }`, which gives a value and needs both sides. Comments start with `//`.
A number is written in digits, with single `_` between them where that helps: `1_000_000`. `forall`, `match`, `struct` and `enum`
cannot be names, because later versions need them. Texts know the escapes `\n`, `\t`, `\"` and `\\`.

## Meaning

- Numbers are whole numbers of a fixed size. A calculation that would not fit is a proof error, never a wrapped value.
- `/` rounds towards zero and `%` has the sign of its left side, as in C and Rust. The lowest number of a type cannot be
  divided by -1, and neither can its rest be taken, because processors fail on both.
- `as` changes the type and must keep the value.
- `and` and `or` look at the right side only when the left side does not settle it.
- In contracts, numbers have no size limit: `ensures r == a + b` means the true sum.
- Parameters cannot be changed. A name cannot be used twice in one function, except that the body may use the
  name of the result: `let r = ...; return r;`.
- A number whose type nothing else decides is an `i64`.
- After a call, the caller knows only what the called function's `ensures` says.
- `invariant` and `decreases` are contracts too: numbers have no size limit there, and they cannot call functions or use `as`.
- `main` returns nothing and has no `ensures`. Only `main` can print. It can take inputs, see below.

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

## More than one file

```
use math;               // the library that comes with ArcProof
use "lib/shapes.arcp";  // a file of your own

fn main() { print(area(3, max_u32(4, 5))); }
```

`use` goes at the top. Then the functions of that library or file can be called as if they stood here, by their own name and nothing
in front of it: `area(3, 4)`, not `shapes.area(3, 4)`.

- A name means one function in the whole program. Two files with a function of the same name do not go together (AP0102), also when
  one of the two is the library, so nothing is ever replaced silently.
- A file sees its own functions and those of what it uses itself. What a used file uses has to be used here too to be called here.
- The path starts at the folder of the file that says it, has `/` between folders and ends in `.arcp`. It has only letters, digits,
  spaces, `.`, `_` and `-`. `..` goes one folder up, but never out of the folder of the main file, which is the one that the command names.
  A link that leads out of there is refused too (AP0131). For a file that is reached by a link, the folder is the one it is really in.
- Every file is read once, whoever uses it and how often. Two files can use each other; functions cannot call each other in a circle (AP0204).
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

Finding an answer can take long, so there is a limit. It counts the steps of the search, not seconds: a slow or busy computer
gives the same answer as a fast one. One condition may take 1500 million units of work, about 10 seconds, and a whole program six
times that. Only when that takes more than 2 minutes for a condition, or 10 for the program, does the clock end it. At the limit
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
| AP0202 | Dividing by a variable in a contract |
| AP0203 | Dividing by zero |
| AP0204 | Recursion (not there yet) |
| AP0205 | A call or `as` in a contract, or `implies` outside one |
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
| AP0390 | Gave up at the limit |
| AP0391 | The checker refused the prover's proof: a mistake in ArcProof, please report it |
| AP0392 | No proof and no example found for a product of variables |

`arcproof explain AP0303` says more about a code, with a wrong and a right program. `arcproof check file.arcp --json` prints the same
errors for tools.

The example shown with an error is always possible as far as the compiler knows. When a loop or a call came before it, that may
be more than the program really does: the invariants, or the `ensures` of the called function, allow it, but maybe no run gets
there. The message says so. Then either the program is wrong, or an invariant or an `ensures` is missing.

`check --json` prints one line: `file`, `proven` and `problems`. A problem has `code`, `line`, `column`, `text`, `example` (values by
name), `after` (what a whole pass of a loop made of them, when that is what goes wrong), `certain` (false when a loop came before it,
so that maybe no run gets there), `hint`, and `add` (invariants that are enough to prove the function, each with the `line` and
`column` where it goes), and `file` (the file it is in, as seen from where the command runs; `<math>` is the library). The `file` in front
of `proven` is the main file.

Exit codes: 0 proven, 1 not proven, 2 not valid ArcProof, 3 not settled (AP0390 or AP0392), 4 proven but not built.
