# ArcProof

A program compiles only when its contracts are proven for every input.

```arcproof
const LIMIT = 100;

fn capped(x: i32) -> (r: i32) = if x > LIMIT { LIMIT } else { x };

fn marks(a: [i32], x: i32) -> (r: [bool; a.len])
  ensures forall i in 0..a.len: r[i] == (a[i] == capped(x))
{
  let wanted = capped(x);
  let mut r = [false; a.len];
  let mut k: u64 = 0;
  while k < a.len
    invariant k <= a.len
    invariant forall i in 0..k: r[i] == (a[i] == wanted)
    decreases a.len - k
  {
    r[k] = a[k] == wanted;
    k += 1;
  }
  return r;
}

fn add_to(mut a: [i64; 3], place: u64, more: i32)
  requires place < 3 and -1000 <= a[place] <= 1000
  ensures  a[place] == old(a)[place] + more
  ensures  forall i in 0..3: i != place implies a[i] == old(a)[i]
{
  a[place] += more as i64;
}

fn main() {
  let mut sums = [1i64, 2, 3];
  add_to(mut sums, 1, 40);
  let found = marks([7, 100], 700);
  print("sum: ", sums[1], ", found: ", found[1]);
}
```

Form
- Types: bool, i8 i16 i32 i64, u8 u16 u32 u64, arrays `[u8; 200]`. `[u8]`, of any length, only for inputs. A result says `[u8; a.len]`.
- Statements: `let x = e;` `let mut x: u8 = e;` `x = e;` `a[k] = e;` `+= -= *=`, `if c { } else if d { } else { }`, `return e;`,
  `while`. No `for`, `break` or `++`, no decimal numbers. A function can call itself when it has `decreases` (a number that gets smaller at each such call), but functions cannot call each other in a circle. `print("text", e);` only in `main`.
  Each `print` is one whole line: give it all the pieces of the line, `print(a[0], " ", a[1]);`, and never write "\n".
- Operators: `or and not`, `== != < <= > >=`, `+ - * / %`, `as`. No `&& || !`. `0 <= x < 9` is allowed.
  `if test { a } else { b }` is also a value.
- A function has one result, with a name: `-> (r: i64)`. No tuples: for three answers return a struct.
- A struct keeps values together: `struct Range { low: i32, high: i32 } invariant low <= high`. Make one with every field,
  `Range { low: 1, high: 5 }`, read `a.low`, change a `let mut` copy with `b.low = 0;`. Its `invariant` is known of every input and has to
  stay true at every change: AP0320 says where it may break. Changes right after each other count as one.
- An enum is one of a few cases: `enum Shape { Circle(u32), Box(u32, u32), Nothing }`, made with `Shape::Box(2, 3)`. Read it with
  `return match s { Shape::Circle(r) => r, Shape::Box(w, h) => w, Shape::Nothing => 0 };`, always with all cases. In contracts:
  `ensures s is Shape::Box implies r > 0`.
- An array can hold structs and enums: `let mut a = [Point { x: 1, y: 2 }; 10];`, `a[i].x += 1;`, `a[i] = p;`, `match t[i] { ... }`, and in a
  contract `forall i in 0..a.len: a[i].x >= 0`. The `invariant` of a struct is known of every element, and `a[i].low = 5;` has to keep it on that
  line (give `a[i]` a whole new value to change two fields at once). No function that returns an array of structs or enums (change a `mut` one),
  no array in a struct. No struct holds itself, so no lists or trees.
- Every path ends in `return` when there is a result, and no code stands after it. Return a value directly.
  Without a result there is no `return` at all, also in `main`: put the rest in an `else`, or the test in the `while`.
- Inputs do not change, except arrays written with `mut`, at the input and at the call. `b = a` copies an array.
- A bare number takes the type it is used with, else i64. Both sides of an operator have the same type: convert with `x as i64`.
  An array has the index type you like, but `a.len` is a u64: write `let mut k: u64 = 0;`.
- `fn f(x: i32) -> (r: i32) = value;` is a one-line function. Only such functions can be called in contracts, and not with
  a name of a `forall`: write out there what they calculate.
- Only in contracts: `implies`, `forall i in 0..n: test`, `old(a)` (a `mut` array as it was before). Numbers have no size limit
  there. No `as` and no dividing by a variable: write `r * b <= a`.
- A contract cannot count or add up elements, and cannot say "is prime". Promise what it can say, for example `r <= a.len`, and write above
  the function: `// Tested, not proven: that r is the exact number.`
- Sorted is `forall i in 0..a.len, j in 0..a.len: i <= j implies a[i] <= a[j]`. Neighbours only, `a[i] <= a[i + 1]`, is too weak for a search.

Loops
- `while test`, then `invariant` lines, then one `decreases`, then `{`. No commas or semicolons after these lines.
- After a loop only the invariants and the opposite of the test are known. Say in them: how far the counter can be (`k <= a.len`),
  what is done for `0..k`, and for a changed array what is still as before for `k..a.len`.
- `decreases` is a number that is 0 or more while the loop runs and smaller after each pass: `a.len - k`.
- `forall`: an index in it has one of its names, `a[i + 1]`, also through an element, `net[wire[k].a]` (say first that `wire[k].a` is inside). "Some element is x" is `not forall i in 0..n: a[i] != x`.

When it is refused, look at the line and at the example values, and change the body. Never change the signature, `requires` or `ensures`
you were given; you can add functions.
- AP0301, a calculation may not fit: use a larger type (`a as i64 + b as i64`), or check with `if` first. Before `n - 1` on an
  unsigned number check `n > 0`. In a loop, an invariant has to say how large the number can be.
- AP0303, a `return` breaks an `ensures`: follow the example values through the code. After a loop: is an invariant missing?
- AP0305, `as` may change the value: check the range first. AP0306, division by zero: check first.
- AP0302, a call breaks a `requires`: check it first. After a call only its `ensures` is known.
- AP0310, an invariant is false before the first pass. AP0307, a pass breaks it: the update is wrong, or another invariant is missing.
- AP0308 and AP0309: `decreases` may be below 0, or does not get smaller.
- AP0311, an index may be outside: test `k < a.len` before it, also in the same condition: `k < a.len and a[k] != x`.
- AP0390, AP0392, AP0393, not settled: prove a smaller step in a function of its own, and avoid multiplying two variables.
- The same answer again gives the same error. Change something else.

Whole programs
- Commands: `arcproof check f.arcp` proves, `arcproof run f.arcp 135` proves and starts it with its inputs, `arcproof build f.arcp -o f` proves and
  makes the program `f`, started as `./f`. `--fast` behind it, or `run --fast f.arcp`, leaves out the second check while it runs: only when the user asks for speed. `arcproof explain AP0303` explains an error. `arcproof contract f.arcp` shows where a contract allows a
  wrong answer too: use it to see whether a contract says enough.
- `main` gets its inputs from the command line, already as numbers, `bool` or texts with a fixed length: `./f 90 true hello` for
  `fn main(n: u32, loud: bool, name: [u8; 40])`. Never read or convert them yourself: the program refuses wrong ones by itself, also what
  `requires` of `main` forbids. `main` may return a `u8`, the exit code.
- A text is an array of bytes, `"ab"` is `[97, 98]`. `use text;` gives `text_end(t)` (its length: the first 0), `find_byte(t, from, to, c)`
  and `is_word(t, from, to, w)`. `print(t[from..to]);` prints a part. `print_error` is for the error output.
- `use math;` gives `min_i32`, `max_i32`, `clamp_i32`, `abs_i32`, `root_i32`, `power_i32`, `gcd_i32` and the same for other types.
- Files: `data, size = read_file(path);` with `let mut data = [0u8; 100000];` and `let mut size = 0;`. Below 0 it failed.
  `write_file(path, data, n)` makes a new file, `replace_file` also replaces one; below 0 they failed. Give each result a name first.

```arcproof
// Minutes as hours and minutes: `./f 135` prints 2 h 15 min.
fn hours(minutes: u32) -> (r: u32) = minutes / 60;
fn rest(minutes: u32) -> (r: u32) = minutes % 60;

fn main(minutes: u32) {
  print(hours(minutes), " h ", rest(minutes), " min");
}
```

```arcproof
use text;

// Counts the lines of a file.
fn lines(t: [u8], n: u64) -> (r: u64)
  requires n <= t.len
  ensures r <= n
{
  let mut r: u64 = 0;
  let mut k: u64 = 0;
  while k < n
    invariant k <= n and r <= k
    decreases n - k
  {
    if t[k] == 10 { r += 1; }
    k += 1;
  }
  return r;
}

fn main(path: [u8; 4096]) -> (code: u8) {
  let mut data = [0u8; 1_000_000];
  let mut size = 0;
  data, size = read_file(path);
  if size < 0 {
    print_error("cannot read ", path[0..text_end(path)]);
    return 1;
  }
  print(lines(data, size as u64), " lines");
  return 0;
}
```

What it cannot do yet: decimal numbers, functions that call each other in a circle, memory that grows, web pages, windows. Write that part in another language and say why.
