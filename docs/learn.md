# Learn ArcProof step by step

This page goes from a first program to loops, arrays and files. You need no other language for it, but it helps to have written a small
program before. Every program here can be put in a file and tried. `arcproof` stands for the compiler: see
[README](../README.md) for how to get it.

There are two commands to know. `check` proves a file. `build` proves it too, and then makes a program of it.

## 1. A first program

```arcp file=hello.arcp
fn main() {
  print("Two and two is ", 2 + 2);
}
```

```console
$ arcproof build hello.arcp -o hello
proven and built: hello
$ ./hello
Two and two is 4
```

A program starts at `main`. `print` writes its pieces next to each other and then goes to the next line. Only `main` can print.

## 2. A function that is refused

This function should give the average of two numbers.

```arcp file=average.arcp refused AP0301
fn average(a: i32, b: i32) -> (r: i32)
{
  return (a + b) / 2;
}
```

```console
$ arcproof check average.arcp
average.arcp:3:13: AP0301 `a + b` may not fit i32
     3 |   return (a + b) / 2;
       |             ^
    for example when a = -2147483648, b = -1
    i32 goes from -2147483648 to 2147483647. Write `a as i64 + b as i64` to calculate in i64
not proven. `arcproof explain AP0301` says more
(ends with 1)
```

`a: i32` says that `a` is a whole number of 32 bits, from -2147483648 to 2147483647. `(r: i32)` is the result and its name. The
average always fits, but `a + b` on the way to it may not, for example when both are 2000000000. Many languages would go on with a
wrong number, or stop when it happens. ArcProof does not make the program at all.

One repair is to calculate with more room. `as` changes the type of a number:

```arcp
fn average(a: i32, b: i32) -> (r: i32)
{
  return ((a as i64 + b as i64) / 2) as i32;
}
```

The last `as i32` is proven as well: the value has to fit.

The types are `i8`, `i16`, `i32` and `i64` for numbers that can be below zero, `u8`, `u16`, `u32` and `u64` for numbers that
cannot, and `bool` for `true` and `false`. Types never change by themselves.

## 3. Saying what a function does

The compiler now knows that `average` never leaves its range. It does not know what `average` is for. That is said in a **contract**:

- `requires` says what the function needs from whoever calls it;
- `ensures` says what it promises about the result.

```arcp file=clamp.arcp
// Keeps a number between two others.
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
  print("500 becomes ", clamp(500, 0, 255));
}
```

The compiler proves both promises for every `x`, `low` and `high` that meet `requires`. `A implies B` means: whenever A is true, B is
true. If a promise can be broken, the program is refused:

```arcp refused AP0303
fn largest(a: i32, b: i32) -> (r: i32)
  ensures r >= a and r >= b
{
  if a > b { return b; }
  return b;
}
```

**A caller knows only the contract.** The body of `clamp` is not looked at when something calls it. So a function that promises little
is of little use to the functions that call it:

```arcp refused AP0303
fn half(a: i32) -> (r: i32)
{
  return a / 2;
}

fn quarter(a: i32) -> (r: i32)
  ensures r == a / 4
{
  let h = half(a);
  return h / 2;
}
```

`half` is right, but it says nothing, so nothing is known about `h`. With `ensures r == a / 2` it is proven.

For short functions the value itself can be the contract. This is a one-line function:

```arcp
fn half(a: i32) -> (r: i32) = a / 2;

fn quarter(a: i32) -> (r: i32)
  ensures r == a / 4
{
  let h = half(a);
  return h / 2;
}
```

One-line functions can also be used inside contracts. Other functions cannot.

The other side of a contract is checked too. A call that may not meet `requires` is refused:

```arcp refused AP0302
fn share(cents: u32, people: u32) -> (each: u32)
  requires people > 0
{
  return cents / people;
}

fn main(people: u32) {
  print(share(1000, people));
}
```

```arcp file=share.arcp
fn share(cents: u32, people: u32) -> (each: u32)
  requires people > 0
{
  return cents / people;
}

fn main(people: u32) {
  if people == 0 { print("nobody is there"); }
  else { print("each gets ", share(1000, people)); }
}
```

`main` can have inputs. They come from the command that starts the program, and the program checks by itself that they fit:

```console
$ arcproof build share.arcp -o share
proven and built: share
$ ./share 3
each gets 333
$ ./share -3
this program needs: <people>
    people: a whole number from 0 to 4294967295
(ends with 64)
```

## 4. Names and values

```arcp file=values.arcp
const SECONDS = 60;

fn main() {
  let hours = 2;               // cannot be changed
  let mut total = hours * 60;  // can be changed
  total = total + 5;
  total *= SECONDS;
  let word = if total > 1000 { 1 } else { 0 };
  print(total, " ", word);
}
```

```console
$ arcproof build values.arcp -o values
proven and built: values
$ ./values
7500 1
```

- `let` makes a name. Only a name made with `let mut` can be changed.
- `const` makes a value that is known before the program runs. It stands outside of the functions.
- An `if` with two sides can also be used as a value.
- A comment starts with `//`.
- Inputs of a function cannot be changed. That way a contract always speaks about what was given.

For unsigned numbers (`u8`, `u16`, `u32`, `u64`) there are `bit_and`, `bit_or`, `bit_xor`, `bit_not`, `shift_right` and `shift_left`
(by a fixed number). A shift by a name needs a proof that it is below the number of bits:

```arcp
fn high_nibble(x: u8) -> (r: u8) ensures r <= 15 { return shift_right(x, 4); }
fn low_byte(x: u32) -> (r: u32) ensures r <= 255 { return bit_and(x, 255); }
fn both(a: u32, b: u32) -> (r: u64) ensures r == a + b { return bit_and(a, b) as u64 + bit_or(a, b) as u64; }
fn down(x: u64, k: u64) -> (r: u64) requires k < 64 ensures r <= x { return shift_right(x, k); }
```

Of a shift by a fixed number and of `bit_and` with `2^j - 1` everything is known. Of the others the prover knows what is always true,
as `bit_and(a, b) <= a`, but not each bit. [SPEC.md](../SPEC.md) has the list.

## 5. Loops

A loop needs two more things.

```arcp file=tenth.arcp
// Divides by ten by taking ten away.
fn tenth(a: u32) -> (q: u32)
  ensures 10 * q <= a and a < 10 * q + 10
{
  let mut rest = a;
  let mut count = 0;
  while rest >= 10
    invariant a == rest + 10 * count
    decreases rest
  {
    rest = rest - 10;
    count = count + 1;
  }
  return count;
}

fn main() {
  print("a tenth of 125 is ", tenth(125));
}
```

`decreases` says why the loop ends: a number that is 0 or more while the loop runs, and gets smaller with every pass. Here that is
`rest`. A loop without it is refused.

`invariant` says what stays true. The compiler does not follow a loop pass by pass, because it could run any number of times. It proves
two things instead: the invariant is true when the loop is reached, and if it is true before a pass, it is true after that pass. So
it is true after the loop, however often it ran. Behind the loop the compiler knows the invariants, and that the condition is now false.
Here:

- `a == rest + 10 * count`, from the invariant;
- `rest < 10`, because the loop has ended.

Together those give the `ensures`.

**Everything else about names that the loop changes is forgotten.** Without the invariant, nothing is known about `rest` and `count`
after the loop, and the promise cannot be proven:

```arcp refused AP0301
fn tenth(a: u32) -> (q: u32)
  ensures 10 * q <= a and a < 10 * q + 10
{
  let mut rest = a;
  let mut count: u32 = 0;
  while rest >= 10
    decreases rest
  {
    rest = rest - 10;
    count = count + 1;
  }
  return count;
}
```

The first complaint is that `count + 1` may not fit, because nothing says how large `count` can be.

To find an invariant, ask: what do I know in the middle of the work, when some passes are done and some are not? Most loops that count
need at least `invariant k <= n`.

### A function that calls itself

Some work is said most simply by a function that calls itself. It needs `decreases` in its head, as a loop does:

```arcp file=gcd.arcp
// The greatest number that divides both, by Euclid.
fn gcd(a: u64, b: u64) -> (r: u64)
  decreases b
  ensures b == 0 implies r == a
  ensures (a > 0 or b > 0) implies r > 0
{
  if b == 0 { return a; }
  return gcd(b, a % b);
}

fn main() {
  print("gcd of 1071 and 462 is ", gcd(1071, 462));
}
```

```console
$ arcproof run gcd.arcp
gcd of 1071 and 462 is 21
```

At each call of itself the compiler proves two things about the number after `decreases`, with the inputs of that call: it is 0 or
more, and it is smaller than for the inputs of the function that calls. Here the call gets `a % b`, which is smaller than `b`. So the
calls inside each other end. Then the call is like every other one: its `requires` is proven, and its `ensures` is believed.

With `decreases a` the second question fails, because `b` may be larger than `a`:

```arcp refused AP0313
fn gcd(a: u64, b: u64) -> (r: u64)
  decreases a
{
  if b == 0 { return a; }
  return gcd(b, a % b);
}
```

In this version a function can only call itself, not another one that calls it back (AP0204). It cannot be one line, and it makes no
arrays of its own, because each call that runs would need its own: it takes them as inputs instead. And the proof does not say that the
stack is large enough: with more than 7 MiB of calls inside each other, the program stops with a message and ends with 71.

## 6. Arrays

An array is a row of values of one type. The first one is `a[0]`.

```arcp refused AP0311
fn first(a: [i32]) -> (r: i32)
{
  return a[0];
}
```

`[i32]` is an array of any length, and that can be 0. Then there is no `a[0]`. With `requires a.len > 0` it is proven.

This one finds the largest element. `forall` says something about many places at once:

```arcp file=highest.arcp
fn highest(a: [i32]) -> (r: i32)
  requires a.len > 0
  ensures  forall i in 0..a.len: a[i] <= r
{
  let mut best = a[0];
  let mut k: u64 = 1;
  while k < a.len
    invariant 1 <= k and k <= a.len
    invariant forall i in 0..k: a[i] <= best
    decreases a.len - k
  {
    if a[k] > best { best = a[k]; }
    k += 1;
  }
  return best;
}

fn main() {
  print("highest: ", highest([3, 9, 4]));
}
```

```console
$ arcproof build highest.arcp -o highest
proven and built: highest
$ ./highest
highest: 9
```

`forall i in 0..k: ...` is about every `i` from 0 up to `k - 1`; the end does not count. The invariant says what is known in the middle
of the work: everything up to here is at most `best`. When the loop has ended, `k` is `a.len`, and the invariant is the `ensures`.

This contract has a gap. A function that always returns 2147483647 keeps it too. To close the gap, also promise that the result is one of
the elements: `ensures not forall i in 0..a.len: a[i] != r`. The loop then needs the same line as an invariant, about `best` and `0..k`. The compiler proves what you wrote, and cannot see what you left out.

**An array is a value, like a number.** `b = a` makes a copy. A function that changes an array takes the old one and returns the new one:

```arcp file=put.arcp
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
  print(x[0], " ", x[1], " ", x[2]);
}
```

The last `ensures` says that all other elements stay what they were. Without it a caller knows nothing about them.

With `mut` a function changes the array of its caller instead. The word stands at the input and at the call, so nobody is surprised. In
the contract, `old(a)` is the array as it was before:

```arcp file=fill.arcp
fn fill(mut a: [u8], v: u8)
  ensures forall i in 0..a.len: a[i] == v
{
  let mut k: u64 = 0;
  while k < a.len
    invariant k <= a.len
    invariant forall i in 0..k: a[i] == v
    decreases a.len - k
  {
    a[k] = v;
    k += 1;
  }
}

fn add_one(mut a: [u8; 4], k: u64)
  requires k < 4 and a[k] < 255
  ensures  a[k] == old(a)[k] + 1
{
  a[k] += 1;
}

fn main() {
  let mut box = [0u8; 4];
  fill(mut box, 7);
  add_one(mut box, 2);
  print(box[1], " ", box[2]);
}
```

```console
$ arcproof build fill.arcp -o fill
proven and built: fill
$ ./fill
7 8
```

`[0u8; 4]` is four times a 0 of the type `u8`.

## 7. Texts

A text is an array of bytes: `"fn"` is the same as `[102, 110]`. A text that a program gets from outside has a fixed largest length, and
zeros behind it. The library `text` helps with that:

```arcp file=greet.arcp
use text;

fn main(name: [u8; 40]) -> (code: u8) {
  let end = text_end(name);
  if end == 0 { print_error("say a name"); return 1; }
  if is_word(name, 0, end, "nobody") { print("then I greet nobody"); return 0; }
  print("hello ", name[0..end]);
  return 0;
}
```

```console
$ arcproof build greet.arcp -o greet
proven and built: greet
$ ./greet Ada
hello Ada
$ ./greet ""
say a name
(ends with 1)
```

`print(name[0..end])` prints a part of a text. `main` may return a `u8`: the number that the program ends with. By custom 0 means that all
went well. `arcproof library text` shows the functions of the library with their contracts, and `arcproof library math` shows the other one.

## 8. Files

```arcp file=lines.arcp
// Counts the lines of a file.
fn count_lines(data: [u8], n: u64) -> (lines: u64)
  requires n <= data.len
  ensures  lines <= n
{
  let mut lines: u64 = 0;
  let mut k: u64 = 0;
  while k < n
    invariant k <= n and lines <= k
    decreases n - k
  {
    if data[k] == 10 { lines += 1; }
    k += 1;
  }
  return lines;
}

fn main(path: [u8; 4096]) -> (code: u8) {
  let mut data = [0u8; 1_000_000];
  let mut size = 0;
  data, size = read_file(path);
  if size < 0 { print_error("cannot read it: ", size); return 1; }
  print(count_lines(data, size as u64), " lines");
  return 0;
}
```

```console
$ arcproof build lines.arcp -o lines
proven and built: lines
$ ./lines lines.arcp
25 lines
$ ./lines nothing.txt
cannot read it: -2
(ends with 1)
```

`read_file` puts the bytes in an array that is there already, and says how many there are, or a number below 0 when it did not work. What a
file holds can be anything, so nothing is known about the bytes. That is why `size as u64` needs the `if` in front of it: remove that line, and the
program is refused with AP0305.

`write_file(path, data, n)` writes a new file and never replaces one. `replace_file` does replace. Both give a number below 0 when they
fail. [SPEC.md](../SPEC.md) says exactly what they promise.

## 9. More than one file

```arcp file=lib/shapes.arcp
fn area(width: u32, height: u32) -> (r: u64) = width as u64 * height as u64;
```

```arcp file=room.arcp
use "lib/shapes.arcp";
use math;

fn main() {
  print(area(3, max_u32(4, 5)));
}
```

```console
$ arcproof build room.arcp -o room
proven and built: room
$ ./room
15
```

`use "lib/shapes.arcp";` makes the functions and constants of your own file known here, by their own names. `use math;`, without quotes, is
a library that comes with the compiler.

If a helper function belongs only to one file, write `private fn` in front of it:

```arcp
private fn double(x: u32) -> (r: u32)
  requires x <= 1000
  ensures r == 2 * x
{
  return x + x;
}
```

Only its own file can call a `private fn` (AP0101), so two files can each have a helper called `double` without getting in each other's way. It is
proven like every other function, and a call of it still has to meet its `requires`.

## 10. Structs and enums

A struct keeps values together that belong together. Its `invariant` says what is always true of them.

```arcp file=range.arcp
struct Range { low: i32, high: i32 }
  invariant low <= high

fn wider(a: Range, x: i32) -> (r: Range)
  ensures r.low <= x and x <= r.high
  ensures r.low <= a.low and a.high <= r.high
{
  let mut b = a;
  if x < b.low { b.low = x; }
  if x > b.high { b.high = x; }
  return b;
}

fn main() {
  let a = wider(Range { low: 3, high: 5 }, 9);
  print(a.low, " to ", a.high);
}
```

```console
$ arcproof build range.arcp -o range
proven and built: range
$ ./range
3 to 9
```

The rule is known of every `Range` that comes in, and it has to be proven of every one that is made or changed. Without the two `if`s the
`ensures` would be refused, and a change that breaks the rule is refused at that place:

```arcp refused AP0320
struct Range { low: i32, high: i32 }
  invariant low <= high

fn moved(a: Range, low: i32) -> (r: Range) {
  let mut b = a;
  b.low = low;
  return b;
}
```

An enum is one of a few cases, and a case can have values of its own. `match` looks which case it is. It has to name them all, so
none is forgotten, and the values of a case only have a name where it is that case.

```arcp file=shape.arcp
enum Shape { Circle(u32), Box(u32, u32), Nothing }

fn corners(s: Shape) -> (r: u32)
  ensures s is Shape::Box implies r == 4
{
  return match s {
    Shape::Circle(size) => 0,
    Shape::Box(width, height) => 4,
    Shape::Nothing => 0,
  };
}

fn main() {
  print(corners(Shape::Box(2, 3)), " ", corners(Shape::Circle(7)));
}
```

```console
$ arcproof build shape.arcp -o shape
proven and built: shape
$ ./shape
4 0
```

Both are values: giving one to a function makes a copy, and `==` compares them as a whole. An array can hold structs, and
a contract can speak of a field of all of them:

```arcp file=points.arcp
struct Point { x: i32, y: i32 }

fn to_the_right(mut points: [Point])
  requires forall i in 0..points.len: points[i].x <= 1000
  ensures  forall i in 0..points.len: points[i].x == old(points)[i].x + 1 and points[i].y == old(points)[i].y
{
  let mut i = 0;
  while i < points.len
    invariant i <= points.len
    invariant forall k in 0..i: points[k].x == old(points)[k].x + 1
    invariant forall k in i..points.len: points[k].x == old(points)[k].x
    invariant forall k in 0..points.len: points[k].y == old(points)[k].y
    decreases points.len - i
  {
    points[i].x += 1;
    i += 1;
  }
}

fn main() {
  let mut a = [Point { x: 1, y: 2 }; 3];
  a[1].x = 20;
  to_the_right(mut a);
  print(a[0].x, " ", a[1].x, " ", a[1].y);
}
```

```console
$ arcproof run points.arcp
2 21 2
```

An array can also hold enums, and structs with an `invariant`. What is always true of such a value is then true of every element: a function
that gets the array knows it, and a loop that changes the array keeps it without an `invariant` of its own:

```arcp file=tokens.arcp
struct Range { low: i32, high: i32 }
  invariant low <= high

enum Token { Number(i64), Plus, Minus }

fn widths(rs: [Range]) -> (total: i64)
  requires rs.len <= 1000
  ensures total >= 0
{
  let mut total: i64 = 0;
  let mut i = 0;
  while i < rs.len
    invariant i <= rs.len and 0 <= total and total <= 4294967295 * i
    decreases rs.len - i
  {
    total += rs[i].high as i64 - rs[i].low as i64;
    i += 1;
  }
  return total;
}

fn numbers(ts: [Token]) -> (n: u64)
  ensures n <= ts.len
{
  let mut n = 0;
  let mut i = 0;
  while i < ts.len
    invariant n <= i and i <= ts.len
    decreases ts.len - i
  {
    match ts[i] {
      Token::Number(_) => { n += 1; }
      Token::Plus => {}
      Token::Minus => {}
    }
    i += 1;
  }
  return n;
}

fn main() {
  let mut rs = [Range { low: 0, high: 1 }; 3];
  rs[1] = Range { low: -5, high: 5 };
  rs[2].high = 4;
  let mut ts = [Token::Plus; 4];
  ts[0] = Token::Number(7);
  ts[3] = Token::Number(-1);
  print(widths(rs), " ", numbers(ts));
}
```

```console
$ arcproof run tokens.arcp
15 2
```

`widths` can only promise `total >= 0` because `high - low` is not below 0 for any element. `rs[2].high = 4;` is proven to keep `low <= high`
on that line: in an array each change of a field counts by itself. `rs[2].low = 9;` would be refused with AP0320; to change two fields at once,
give the element a whole new value, as in `rs[1] = Range { low: -5, high: 5 };`.

A function cannot give back an array of structs or enums yet: give it the array with `mut`. And a struct cannot hold an array yet: write one
array for each field there.

## 11. When a proof does not work

1. **Read the place and the code.** The mark stands under the part that cannot be proven. `arcproof explain AP0303` explains a code with a
   wrong and a right program, and [errors.md](errors.md) has all of them.
2. **Look at the example.** `for example when a = 5, i = 0` are values for which it goes wrong. Follow the program with them. When a loop or a call
   comes before that place, the program may never have these values: then an invariant or an `ensures` is missing. For a loop the message can
   offer the lines to add: `Put this in front of decreases on line 8, and it is proven`.
3. **Is the program wrong?** Often it is, and that is what the language is for.
4. **Is something not said?** After a loop only the invariants are known, and after a call only the `ensures`. Say there what the next line needs.
5. **AP0390, AP0392 and AP0393 mean that nothing is known.** The program can be right. Prove a smaller step in a function of its own; its
   `ensures` is then known after the call.

And when a proof does work: read the contract once more, and ask whether it says what you meant. `arcproof contract` helps with that: it
shows an input for which the contract allows two different answers, or says that there is only one for every input.
