---
name: arcproof
description: Write, check and repair programs in ArcProof (.arcp), the language ArcFlare writes new programs in. Load it before the first line.
---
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

How to work
1. Write the contracts first: what each function needs (`requires`) and what it promises (`ensures`). A weak contract proves little: say what the
   result is, not only that it is in a range.
2. Write small functions. `main` reads the inputs, calls them and prints.
3. Run `arcproof check` after every function, not at the end. Repair the first error first. `arcproof explain <code>` shows a wrong and a right
   example of that error.
4. `arcproof build`, then start the program with a normal input, an empty one and a wrong one.
5. Say what is proven (what the contracts say) and what was only tried (the printed text, files, speed).

Arithmetic that fits

```arcproof
fn average(a: i32, b: i32) -> (r: i32)
  ensures 2 * r <= a + b + 1 and a + b - 1 <= 2 * r
{
  return ((a as i64 + b as i64) / 2) as i32;
}
```

A total needs a bound for each element, or a type and an invariant that say how large it can get

```arcproof
fn total(a: [i32; 100]) -> (r: i64)
  ensures -2147483648 * 100 <= r and r <= 2147483647 * 100
{
  let mut r: i64 = 0;
  let mut k: u64 = 0;
  while k < 100
    invariant k <= 100
    invariant -2147483648 * k <= r and r <= 2147483647 * k
    decreases 100 - k
  {
    r += a[k] as i64;
    k += 1;
  }
  return r;
}
```

Searching

```arcproof
fn find(a: [i32], x: i32) -> (r: u64)
  ensures r <= a.len
  ensures r < a.len implies a[r] == x
  ensures forall i in 0..r: a[i] != x
{
  let mut k: u64 = 0;
  while k < a.len and a[k] != x
    invariant k <= a.len
    invariant forall i in 0..k: a[i] != x
    decreases a.len - k
  {
    k += 1;
  }
  return k;
}
```

Binary search: "sorted" compares any two places, and the invariants say what is known on both sides

```arcproof
fn find_sorted(a: [i64], x: i64) -> (r: u64)
  requires forall i in 0..a.len, j in 0..a.len: i <= j implies a[i] <= a[j]
  ensures r <= a.len
  ensures forall i in 0..r: a[i] < x
  ensures forall i in r..a.len: a[i] >= x
{
  let mut low: u64 = 0;
  let mut high = a.len;
  while low < high
    invariant low <= high and high <= a.len
    invariant forall i in 0..low: a[i] < x
    invariant forall i in high..a.len: a[i] >= x
    decreases high - low
  {
    let middle = low + (high - low) / 2;
    if a[middle] < x { low = middle + 1; } else { high = middle; }
  }
  return low;
}
```

Changing an array in place: one invariant for each part, the two finished ends and the untouched middle

```arcproof
fn reverse(mut a: [i64])
  ensures forall i in 0..a.len: a[i] == old(a)[a.len - 1 - i]
{
  let n = a.len;
  let mut k: u64 = 0;
  while k < n / 2
    invariant k <= n / 2
    invariant forall i in 0..k: a[i] == old(a)[n - 1 - i]
    invariant forall i in n - k..n: a[i] == old(a)[n - 1 - i]
    invariant forall i in k..n - k: a[i] == old(a)[i]
    decreases n - k
  {
    let t = a[k];
    a[k] = a[n - 1 - k];
    a[n - 1 - k] = t;
    k += 1;
  }
}
```

A contract that cannot say everything says what it can, and a remark says the rest

```arcproof
// Tested, not proven: that r is the exact number. A contract cannot count.
fn count(a: [i32], x: i32) -> (r: u64)
  ensures r <= a.len
{
  let mut r: u64 = 0;
  let mut k: u64 = 0;
  while k < a.len
    invariant k <= a.len and r <= k
    decreases a.len - k
  {
    if a[k] == x { r += 1; }
    k += 1;
  }
  return r;
}
```

```arcproof
// Tested, not proven: that the answer is right. A contract cannot divide by a variable.
fn is_prime(n: u32) -> (r: bool)
  ensures n < 2 implies not r
{
  if n < 2 { return false; }
  let mut d: u64 = 2;
  while d * d <= n as u64
    invariant 2 <= d and d <= 65536
    decreases 65536 - d
  {
    if n as u64 % d == 0 { return false; }
    d += 1;
  }
  return true;
}
```

Numbers that grow: test in the `while` whether the next one still fits

```arcproof
fn main(n: u32) {
  let mut a: u64 = 0;
  let mut b: u64 = 1;
  let mut k: u32 = 0;
  while k < n and b <= 18446744073709551615 - a
    invariant k <= n
    decreases n - k
  {
    print(a);
    let next = a + b;
    a = b;
    b = next;
    k += 1;
  }
  if k < n { print("the next numbers do not fit"); }
}
```

More than one file: `use "lib/shapes.arcp";`, a path below the folder of the program. A helper that only its own file calls is a
`private fn` (at the start of the line): then another file can have a function with the same name.

The large library (numbers to text and back, sorting, searching, lines, CSV) is in the folder `library` two folders above this skill's directory.
Copy it beside the program: `cp -r <this directory>/../../library .`, then `use "library/write.arcp";`. LIBRARY.md in this skill's directory names every
function: read it before you write such a function yourself. `use text;` and `use "library/text.arcp";` do not go together.
