# Error codes

`check` and `build` give each error a code. `arcproof explain AP0303` shows the page of one code on the screen; the pages here say the
same, with a few notes about this version. In each part the first program is refused with that code, and the second one is proven.

An error looks like this:

```arcp file=wrong.arcp refused AP0301
fn next(a: i32) -> (r: i32) { return a + 1; }
```

```console
$ arcproof check wrong.arcp
wrong.arcp:1:40: AP0301 `a + 1` may not fit i32
     1 | fn next(a: i32) -> (r: i32) { return a + 1; }
       |                                        ^
    for example when a = 2147483647
    i32 goes from -2147483648 to 2147483647. Write `a as i64 + 1` to calculate in i64
not proven. `arcproof explain AP0301` says more
(ends with 1)
```

First the file, line and column, then the code and what is wrong, then the line with a mark under the place. Then come values for which it goes
wrong, and a hint. When invariants are missing in a loop, the message can give the lines to add. Not every error has all of this.

`check` ends with 0 when the program is proven, 1 when something in it can go wrong, 2 when it is not ArcProof, and 3 when a question
could not be settled. The errors in the text (AP0001) are shown first, one for each line; names and types are only looked at when the text is right,
and proofs when names and types are right too. So repair it and check again: there can be more behind it.

| Code | Meaning |
|---|---|
| [AP0001](#ap0001) | This is not ArcProof |
| [AP0002](#ap0002) | The file is too large or nested too deeply |
| [AP0101](#ap0101) | Unknown name |
| [AP0102](#ap0102) | Name used twice |
| [AP0103](#ap0103) | Wrong type |
| [AP0104](#ap0104) | Changing something that is not `let mut`, and no `mut` input |
| [AP0105](#ap0105) | The number does not fit its type |
| [AP0106](#ap0106) | A path ends without `return` |
| [AP0107](#ap0107) | Code after a `return` never runs |
| [AP0108](#ap0108) | Wrong number of inputs |
| [AP0109](#ap0109) | `main` has the wrong shape, or is missing in a build |
| [AP0110](#ap0110) | `print` or `print_error` outside `main` |
| [AP0111](#ap0111) | A loop without `decreases` |
| [AP0112](#ap0112) | An array has a length or elements that it cannot have |
| [AP0113](#ap0113) | A constant that is not fixed |
| [AP0115](#ap0115) | A call changes an array and gets it in another input too |
| [AP0116](#ap0116) | A call that changes arrays is a part of something else, or its result is not used |
| [AP0117](#ap0117) | `old(a)` where it has no meaning |
| [AP0118](#ap0118) | `mut` is missing or too much, at an input or in a call |
| [AP0120](#ap0120) | A `match` leaves out a case |
| [AP0121](#ap0121) | A struct is made without one of its fields |
| [AP0122](#ap0122) | A type that holds itself |
| [AP0123](#ap0123) | A field of a case is read outside a `match` |
| [AP0130](#ap0130) | A file cannot be read |
| [AP0131](#ap0131) | A `use` with a wrong path, or one that leads out of the folder of the program |
| [AP0132](#ap0132) | There is no library with this name |
| [AP0202](#ap0202) | Dividing by a variable in a contract |
| [AP0203](#ap0203) | Dividing by zero |
| [AP0204](#ap0204) | Functions that call each other in a circle, or a function that calls itself in a way that this version cannot prove |
| [AP0205](#ap0205) | A call in a contract of a function that is not one line, `as` in a contract, or `implies` or `forall` outside one |
| [AP0206](#ap0206) | This cannot stand in a `forall` |
| [AP0207](#ap0207) | A call that reaches outside stands inside something else |
| [AP0301](#ap0301) | A calculation may not fit its type |
| [AP0302](#ap0302) | A call may not meet a `requires` |
| [AP0303](#ap0303) | An `ensures` may be false |
| [AP0304](#ap0304) | No input can meet the `requires` |
| [AP0305](#ap0305) | `as` may change the value |
| [AP0306](#ap0306) | A division may be by zero |
| [AP0307](#ap0307) | A pass of the loop may break an `invariant` |
| [AP0308](#ap0308) | `decreases` may be below 0 while the loop still runs |
| [AP0309](#ap0309) | A pass of the loop may not make `decreases` smaller |
| [AP0310](#ap0310) | An `invariant` may be false when the loop starts |
| [AP0311](#ap0311) | An index may be outside its array |
| [AP0312](#ap0312) | At a call of itself, `decreases` may be below 0 |
| [AP0313](#ap0313) | A call of itself may not make `decreases` smaller |
| [AP0320](#ap0320) | A value may break the `invariant` of its struct |
| [AP0321](#ap0321) | No value can meet the `invariant` of a struct |
| [AP0390](#ap0390) | Gave up at the limit |
| [AP0391](#ap0391) | The checker refused the prover's proof: a mistake in ArcProof, please report it |
| [AP0392](#ap0392) | No proof and no example found for a product of variables |
| [AP0393](#ap0393) | No proof and no example found for a `forall` |

## The text of the program

### AP0001

**This is not ArcProof.** The text does not follow the grammar of ArcProof. The message says what was expected at that place.

```arcp refused AP0001
fn f(a: i32) -> (r: i32) { return a }
```

```arcp
fn f(a: i32) -> (r: i32) { return a; }
```

### AP0002

**The file is too large or nested too deeply.** One file is larger than 1 MB, all files of the program together are larger than 2,200,000 bytes, or there are more than 1000 of them. Or more than 100 parts stand inside each other, as in this example with 101 parentheses. Give parts a name with `let`, or make more functions. It is also said of a contract that calls one-line functions which call others, more than 1000 in all: write one of them with a body between `{` and `}`.

```arcp refused AP0002
fn f() -> (r: i32) { return (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((1))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))); }
```

```arcp
fn f() -> (r: i32) { let one = 1; return one; }
```

## Names, types and shapes

### AP0101

**Unknown name.** This name was never made, or only inside a block that has ended. The name of the result can be used in `ensures`, but not in the body. A function of another file or of the library needs a `use` at the top of this file, and a `private fn` of another file cannot be called at all.

```arcp refused AP0101
fn f(a: i32) -> (r: i32) { return b; }
```

```arcp
fn f(a: i32) -> (r: i32) { return a; }
```

### AP0102

**Name used twice.** A name that can be seen here cannot be made again, and inputs count too, so that a name never means two things. After the block it was made in has ended, a name is free again. To change a value, make it with `let mut`. Functions have one name in the whole program, whatever file or library they are in; only a `private fn` has its name just in its own file.

```arcp refused AP0102
fn f(a: i32) -> (r: i32) { let b = 1; let b = 2; return b; }
```

```arcp
fn f(a: i32) -> (r: i32) { let mut b = 1; b = 2; return b; }
```

### AP0103

**Wrong type.** A value has another type than its place needs. Types never change by themselves; `as` changes them, and has to be proven to keep the value.

```arcp refused AP0103
fn f(a: u8) -> (r: i32) { return a; }
```

```arcp
fn f(a: u8) -> (r: i32) { return a as i32; }
```

### AP0104

**Changing something that is not `let mut`, and no `mut` input.** Only a name made with `let mut` can be changed. Inputs cannot, so that a contract always talks about what was given. Only an array can be an input with `mut`: then the function changes the array of its caller.

```arcp refused AP0104
fn f(a: i32) -> (r: i32) { a = 1; return a; }
```

```arcp
fn f(a: i32) -> (r: i32) { let mut b = a; b = 1; return b; }
```

### AP0105

**The number does not fit its type.** A number written in the program is outside the range of its type.

```arcp refused AP0105
fn f() -> (r: u8) { return 256; }
```

```arcp
fn f() -> (r: u16) { return 256; }
```

### AP0106

**A path ends without `return`.** There is a way to the end of the function without a `return`.

```arcp refused AP0106
fn f(a: i32) -> (r: i32) { if a > 0 { return 1; } }
```

```arcp
fn f(a: i32) -> (r: i32) { if a > 0 { return 1; } return 0; }
```

### AP0107

**Code after a `return` never runs.** Every way to this line has already returned, so it never runs. It is often a sign of a mistake above it.

```arcp refused AP0107
fn f() -> (r: i32) { return 1; return 2; }
```

```arcp
fn f() -> (r: i32) { return 1; }
```

### AP0108

**Wrong number of inputs.** A call gives more or fewer inputs than the function takes.

```arcp refused AP0108
fn g(a: i32) -> (r: i32) { return a; }
fn f() -> (r: i32) { return g(); }
```

```arcp
fn g(a: i32) -> (r: i32) { return a; }
fn f() -> (r: i32) { return g(1); }
```

### AP0109

**`main` has the wrong shape, or is missing in a build.** A program starts at `main`. It can take inputs and require something of them: numbers, `bool` and texts of at most a fixed length, such as `[u8; 4096]`. The last texts can be left out by whoever starts it when they say `= ""`. It returns nothing, or a u8 that the program ends with, and prints its results. Every other function returns something.

```arcp refused AP0109
fn main(a: i32) -> (r: i32) { return a; }
```

```arcp
fn main(a: i32) { print(a); }
```

### AP0110

**`print` or `print_error` outside `main`.** Only `main` can print, so that a function does nothing but calculate its result.

```arcp refused AP0110
fn f() -> (r: i32) { print(1); return 1; }
```

```arcp
fn f() -> (r: i32) { return 1; }
fn main() { print(f()); }
```

### AP0111

**A loop without `decreases`.** A loop needs `decreases`: a number that gets smaller in every pass and never goes below 0. That proves that the loop ends.

```arcp refused AP0111
fn f(n: u8) -> (r: u8) ensures r == n { let mut k: u8 = 0; while k < n invariant k <= n { k = k + 1; } return k; }
```

```arcp
fn f(n: u8) -> (r: u8) ensures r == n { let mut k: u8 = 0; while k < n invariant k <= n decreases n - k { k = k + 1; } return k; }
```

### AP0112

**An array has a length or elements that it cannot have.** An array has 1 to 1073741824 elements, which are numbers, `bool`, structs or enums, but no arrays. A function cannot give back an array of structs or enums yet, and a struct or enum cannot hold an array. `[i32]`, without a length, is only for inputs: everything else says how long it is, as in `[i32; a.len]`.

```arcp refused AP0112
fn f(a: [i32]) -> (r: [i32]) { return a; }
```

```arcp
fn f(a: [i32]) -> (r: [i32; a.len]) { return a; }
```

### AP0113

**A constant that is not fixed.** A constant is made of numbers and of constants above it, so that it is known before the program runs.

```arcp refused AP0113
const N = 1 / 0;
fn f() -> (r: i32) { return N; }
```

```arcp
const M = 4; const N = M + 1;
fn f() -> (r: i32) { return N; }
```

### AP0115

**A call changes an array and gets it in another input too.** A call changes this array, and gets it in another input too. In the function it would have two names, and what is known about one would be wrong as soon as the other changes. Give the call a copy.

```arcp refused AP0115
fn g(mut a: [u8; 2], b: [u8; 2]) { a[0] = b[1]; }
fn f(mut x: [u8; 2]) { g(mut x, x); }
```

```arcp
fn g(mut a: [u8; 2], b: [u8; 2]) { a[0] = b[1]; }
fn f(mut x: [u8; 2]) { let before = x; g(mut x, before); }
```

### AP0116

**A call that changes arrays is a part of something else, or its result is not used.** A call that changes arrays is a statement of its own: a line with only the call when the function returns nothing, or else the whole value of `let`, `=` or `return`. Inside something larger it would matter what is worked out first.

```arcp refused AP0116
fn g(mut a: [u8; 2]) -> (r: u8) { a[0] = 1; return 2; }
fn f(mut x: [u8; 2]) -> (r: bool) { return g(mut x) == x[0]; }
```

```arcp
fn g(mut a: [u8; 2]) -> (r: u8) { a[0] = 1; return 2; }
fn f(mut x: [u8; 2]) -> (r: bool) { let two = g(mut x); return two == x[0]; }
```

### AP0117

**`old(a)` where it has no meaning.** `old(a)` is the array of a `mut` input as it was when the function started. Only `ensures` and `invariant` can use it: in `requires` nothing has changed yet, and a body that needs the old elements makes a copy first.

```arcp refused AP0117
fn f(mut a: [u8; 2]) { a[0] = 1; a[1] = old(a)[0]; }
```

```arcp
fn f(mut a: [u8; 2]) ensures a[1] == old(a)[0] { let before = a; a[0] = 1; a[1] = before[0]; }
```

### AP0118

**`mut` is missing or too much, at an input or in a call.** `mut` stands in front of an input that is an array when the function changes it for the caller, and in front of that array in every call, so that a reader sees what changes. It stands nowhere else.

```arcp refused AP0118
fn g(mut a: [u8; 2]) { a[0] = 1; }
fn f(mut x: [u8; 2]) -> (r: u8) { g(mut x); return h(mut x); }
fn h(a: [u8; 2]) -> (r: u8) { return a[0]; }
```

```arcp
fn g(mut a: [u8; 2]) { a[0] = 1; }
fn f(mut x: [u8; 2]) -> (r: u8) { g(mut x); return h(x); }
fn h(a: [u8; 2]) -> (r: u8) { return a[0]; }
```

### AP0120

**A `match` leaves out a case.** A `match` has a line for every case of the enum, so that a case that is added later is not forgotten anywhere.

```arcp refused AP0120
enum Token { Number(i64), Plus, Minus }
fn f(t: Token) -> (r: i64) { return match t { Token::Number(n) => n, Token::Plus => 0 }; }
```

```arcp
enum Token { Number(i64), Plus, Minus }
fn f(t: Token) -> (r: i64) { return match t { Token::Number(n) => n, Token::Plus => 0, Token::Minus => 0 }; }
```

### AP0121

**A struct is made without one of its fields.** A struct is made with a value for every field. There are no values that are filled in by themselves.

```arcp refused AP0121
struct Point { x: i32, y: i32 }
fn f(a: i32) -> (r: Point) { return Point { x: a, }; }
```

```arcp
struct Point { x: i32, y: i32 }
fn f(a: i32) -> (r: Point) { return Point { x: a, y: 0 }; }
```

### AP0122

**A type that holds itself.** A value of this type would hold another value of the same type, and so on without end. This version has no lists or trees.

```arcp refused AP0122
struct Node { value: i32, next: Node }
fn f(a: Node) -> (r: i32) { return a.value; }
```

```arcp
struct Node { value: i32, next: i32 }
fn f(a: Node) -> (r: i32) { return a.value; }
```

### AP0123

**A field of a case is read outside a `match`.** The fields of an enum are only there in their own case. A `match` looks which case it is and gives the fields a name.

```arcp refused AP0123
enum Maybe { None, Some(i32) }
fn f(m: Maybe) -> (r: i32) { return m.Some; }
```

```arcp
enum Maybe { None, Some(i32) }
fn f(m: Maybe) -> (r: i32) { return match m { Maybe::Some(n) => n, Maybe::None => 0 }; }
```

## Files and libraries

### AP0130

**A file cannot be read.** A file that a `use` names cannot be read: it is not there, is not a text, or may not be opened. The path starts at the folder of the file that says `use`. The same error is there when the main file cannot be read.

```arcp refused AP0130
use "no_such_file.arcp";
fn main() { print(1); }
```

```arcp
use math;
fn main() { print(max_i64(1, 2)); }
```

### AP0131

**A `use` with a wrong path, or one that leads out of the folder of the program.** The path in a `use` has another form than it needs. It ends in `.arcp`, has `/` between folders, starts at the folder of the file that says it, and stays in the folder of the main file. A link that leads out of there is refused too.

```arcp refused AP0131
use "../../secret.arcp";
fn main() { print(1); }
```

```arcp
use math;
fn main() { print(max_i64(1, 2)); }
```

### AP0132

**There is no library with this name.** The compiler has no library with this name. `use math;` without quotes is for what comes with ArcProof, and `use "math.arcp";` with quotes is for a file of your own.

```arcp refused AP0132
use maths;
fn main() { print(max_i64(1, 2)); }
```

```arcp
use math;
fn main() { print(max_i64(1, 2)); }
```

## What cannot be said, or not yet

### AP0202

**Dividing by a variable in a contract.** A contract cannot divide by a variable, because there is no place in it to prove that it is not zero. Say it with a multiplication.

```arcp refused AP0202
fn f(a: i32, b: i32) -> (r: i32) requires b > 0 and a >= 0 ensures r == a / b { return a / b; }
```

```arcp
fn f(a: i32, b: i32) -> (r: i32) requires b > 0 and a >= 0 ensures r * b <= a and a < r * b + b { return a / b; }
```

### AP0203

**Dividing by zero.** This divides by a number that is always zero.

```arcp refused AP0203
fn f(a: i32) -> (r: i32) { return a / 0; }
```

```arcp
fn f(a: i32) -> (r: i32) { return a / 2; }
```

### AP0204

**Functions that call each other in a circle, or a function that calls itself in a way that this version cannot prove.** A function
can call itself when it says with `decreases` why that ends: a number that is 0 or more and gets smaller at each call of itself. It cannot
be one line, change an array with `mut`, give back an array, or make an array of its own, because each call that runs would need its own
place for it. Functions that call each other in a circle are not there yet; a loop can do the same work.

```arcp refused AP0204
fn f(a: i32) -> (r: i32) { return f(a); }
```

```arcp
fn f(n: u32) -> (r: u32) decreases n { if n == 0 { return 0; } return f(n - 1); }
```

### AP0205

**A call in a contract of a function that is not one line, `as` in a contract, or `implies` or `forall` outside one.** Something that is only for contracts stands in the body, or the other way round. Contracts have `implies` and no `as`. They can call only one-line functions, because of those the contract says everything: `fn f(a: i32) -> (r: i32) = a / 2;`.

```arcp refused AP0205
fn f(a: i32, b: i64) -> (r: i32) ensures r == a as i64 { return a; }
```

```arcp
fn f(a: i32, b: i64) -> (r: i32) ensures r == a { return a; }
```

### AP0206

**This cannot stand in a `forall`.** In a `forall` its names can be compared, added, subtracted, multiplied or divided by a fixed number, and used as an index. One index has at most one of them in it. There is no `forall` in a `forall`: use two names.

```arcp refused AP0206
fn f(a: [i32; 9]) -> (r: i32) requires forall i in 0..9: forall j in i..9: a[i] <= a[j] ensures r <= a[8] { return a[0]; }
```

```arcp
fn f(a: [i32; 9]) -> (r: i32) requires forall i in 0..9, j in i..9: a[i] <= a[j] ensures r <= a[8] { return a[0]; }
```

### AP0207

**A call that reaches outside stands inside something else.** This function reads or writes a file, itself or through another function. So it can give something else each time, and it matters when it runs. Its call has to be the whole value of a `let`, of `name = ...;` or of a `return`. Then everything happens in the order in which it is written. It cannot stand in a contract.

```arcp refused AP0207
fn save(n: u8) -> (ok: bool) { let failed = write_file("out.txt", [n], 1); return failed == 0; }
fn main() { if save(65) { print("saved"); } }
```

```arcp
fn save(n: u8) -> (ok: bool) { let failed = write_file("out.txt", [n], 1); return failed == 0; }
fn main() { let saved = save(65); if saved { print("saved"); } }
```

## What may go wrong when the program runs

### AP0301

**A calculation may not fit its type.** There is an input for which this calculation does not fit its type. Many languages would go on with a wrong number here.

The same code is used when `shift_right(a, k)` by a name may shift by the number of bits of its type or more, and when an input of `bit_and`,
`bit_or`, `bit_xor` or `shift_right` in a contract may not be a number of its type.

```arcp refused AP0301
fn f(a: i32) -> (r: i32) { return a + 1; }
```

```arcp
fn f(a: i32) -> (r: i32) requires a < 1000 { return a + 1; }
```

### AP0302

**A call may not meet a `requires`.** The function that is called wants something of its inputs that is not certain here.

```arcp refused AP0302
fn g(a: i32) -> (r: i32) requires a > 0 { return a; }
fn f(a: i32) -> (r: i32) { return g(a); }
```

```arcp
fn g(a: i32) -> (r: i32) requires a > 0 { return a; }
fn f(a: i32) -> (r: i32) { if a > 0 { return g(a); } return 0; }
```

### AP0303

**An `ensures` may be false.** There is an input for which the function does not keep its promise. Either the code is wrong or the promise is: look at the values and decide which.

```arcp refused AP0303
fn f(a: i32, b: i32) -> (r: i32) ensures r >= a and r >= b { return a; }
```

```arcp
fn f(a: i32, b: i32) -> (r: i32) ensures r >= a and r >= b { if a > b { return a; } return b; }
```

### AP0304

**No input can meet the `requires`.** No input can meet all the `requires`, so everything about this function would be true and mean nothing.

```arcp refused AP0304
fn f(a: i32) -> (r: i32) requires a > 5 and a < 3 { return a; }
```

```arcp
fn f(a: i32) -> (r: i32) requires a > 3 and a < 5 { return a; }
```

### AP0305

**`as` may change the value.** `as` changes the type and has to keep the value. There is an input whose value does not fit the new type.

```arcp refused AP0305
fn f(a: i32) -> (r: u8) { return a as u8; }
```

```arcp
fn f(a: i32) -> (r: u8) requires 0 <= a and a <= 255 { return a as u8; }
```

### AP0306

**A division may be by zero.** There is an input for which this divides by zero.

```arcp refused AP0306
fn f(a: u32, b: u32) -> (r: u32) { return a / b; }
```

```arcp
fn f(a: u32, b: u32) -> (r: u32) { if b == 0 { return 0; } return a / b; }
```

### AP0307

**A pass of the loop may break an `invariant`.** `invariant` is what stays true after every pass. Here one pass can make it false. Either the body is wrong, or the invariant is.

```arcp refused AP0307
fn f(n: u8) -> (r: u8) ensures r == n { let mut k: u8 = 0; while k < n invariant k <= n decreases n - k { if k < 200 { k = k + 2; } else { k = k + 1; } } return k; }
```

```arcp
fn f(n: u8) -> (r: u8) ensures r == n { let mut k: u8 = 0; while k < n invariant k <= n decreases n - k { k = k + 1; } return k; }
```

### AP0308

**`decreases` may be below 0 while the loop still runs.** `decreases` counts down to the end of the loop, so it has to be 0 or more while the loop still runs.

```arcp refused AP0308
fn f(n: u8) -> (r: u8) ensures r == n { let mut k: u8 = 0; while k < n invariant k <= n decreases 5 - k { k = k + 1; } return k; }
```

```arcp
fn f(n: u8) -> (r: u8) ensures r == n { let mut k: u8 = 0; while k < n invariant k <= n decreases n - k { k = k + 1; } return k; }
```

### AP0309

**A pass of the loop may not make `decreases` smaller.** `decreases` has to get smaller in every pass. Otherwise the loop may never end.

```arcp refused AP0309
fn f(n: u8) -> (r: u8) ensures r == n { let mut k: u8 = 0; while k < n invariant k <= n decreases n { k = k + 1; } return k; }
```

```arcp
fn f(n: u8) -> (r: u8) ensures r == n { let mut k: u8 = 0; while k < n invariant k <= n decreases n - k { k = k + 1; } return k; }
```

### AP0310

**An `invariant` may be false when the loop starts.** `invariant` also has to be true before the first pass. Here it may not be.

```arcp refused AP0310
fn f(n: u8) -> (r: u8) ensures r == n { let mut k: u8 = 0; while k < n invariant 1 <= k and k <= n decreases n - k { k = k + 1; } return k; }
```

```arcp
fn f(n: u8) -> (r: u8) ensures r == n { let mut k: u8 = 0; while k < n invariant k <= n decreases n - k { k = k + 1; } return k; }
```

### AP0311

**An index may be outside its array.** There is an input for which this index is below 0 or not below the length. The last element of `a` is `a[a.len - 1]`, and an array of any length can also have none. In a contract the places have to be inside too.

```arcp refused AP0311
fn f(a: [i32]) -> (r: i32) { return a[0]; }
```

```arcp
fn f(a: [i32]) -> (r: i32) requires a.len > 0 { return a[0]; }
```

### AP0312

**At a call of itself, `decreases` may be below 0.** At a call that can come back to a function that is still running, the `decreases`
of the function that is called, with the inputs of the call, has to be 0 or more. Otherwise the calls inside each other may never end.

```arcp refused AP0312
fn f(n: i32) -> (r: i32) requires n >= -1 decreases n { if n == -1 { return 0; } return f(n - 1); }
```

```arcp
fn f(n: i32) -> (r: i32) requires n >= -1 decreases n + 1 { if n == -1 { return 0; } return f(n - 1); }
```

### AP0313

**A call of itself may not make `decreases` smaller.** At a call that can come back to a function that is still running, the
`decreases` of the function that is called, with the inputs of the call, has to be smaller than the `decreases` of the function that
calls, with its own inputs. Otherwise the calls inside each other may never end, and the `ensures` of the call, which is believed,
would prove anything.

```arcp refused AP0313
fn f(n: u32) -> (r: u32) decreases n { if n == 0 { return 0; } return f(n); }
```

```arcp
fn f(n: u32) -> (r: u32) decreases n { if n == 0 { return 0; } return f(n - 1); }
```

### AP0320

**A value may break the `invariant` of its struct.** The `invariant` of a struct has to be true of every value that is made, and after every change. Changes of fields of one name right after each other count as one change. In an array each change of a field of an element counts by itself: give the element a whole new value to change several fields at once.

```arcp refused AP0320
struct Range { low: i32, high: i32 } invariant low <= high
fn f(a: i32, b: i32) -> (r: Range) { return Range { low: a, high: b }; }
```

```arcp
struct Range { low: i32, high: i32 } invariant low <= high
fn f(a: i32, b: i32) -> (r: Range) requires a <= b { return Range { low: a, high: b }; }
```

### AP0321

**No value can meet the `invariant` of a struct.** No values of the fields meet the `invariant` of this struct, so nobody could ever make one, and a function that takes one could never be called.

```arcp refused AP0321
struct Range { low: i32, high: i32 } invariant low < high and high < low
fn f(a: Range) -> (r: i32) { return a.low; }
```

```arcp
struct Range { low: i32, high: i32 } invariant low < high
fn f(a: Range) -> (r: i32) { return a.low; }
```

## Nothing is known

### AP0390

**Gave up at the limit.** The proof took more work than the limit allows, so nothing is known: the program can be right or wrong. Split the function, and give each part a contract. A caller only looks at the contract, which makes every proof small.

The same code is given when a part of the compiler has no room for what the program asks. In this version that happens with constants of more than 64 bits, as in this example.

```arcp refused AP0390
const MOST = 18446744073709551615;
const TWICE = MOST + MOST;
fn f(x: u64) -> (r: bool) ensures r == (x < TWICE) { return true; }
```

```arcp
const MOST = 18446744073709551615;
fn f(x: u64) -> (r: bool) ensures r == (x <= MOST) { return true; }
```

### AP0391

**The checker refused the prover's proof: a mistake in ArcProof, please report it.** The checker refused what the prover found. That is a mistake in ArcProof, not in your program. Please report it with the file.

There is no example, because no program should ever give this.

### AP0392

**No proof and no example found for a product of variables.** This multiplies or divides two variables, and neither a proof nor a real example was found. It is often enough to prove one step at a time in a function of its own: what its `ensures` says is known after the call, whatever the function gives back. Tighter limits in `requires` help too, and so does an `if` that treats a hard case apart.

```arcp refused AP0392
fn fewer(total: u8, few: u8, more: u8) -> (ok: bool) requires 0 < few and few <= more ensures ok { let part = total / more; return part <= total / few; }
```

```arcp
fn grows(a: u8, b: u8, c: u8) -> (ok: bool) requires a <= b ensures a * c <= b * c { return true; }
fn fewer(total: u8, few: u8, more: u8) -> (ok: bool) requires 0 < few and few <= more ensures ok { let part = total / more; let step = grows(few, more, part); return part <= total / few; }
```

### AP0393

**No proof and no example found for a `forall`.** This depends on a `forall`, and neither a proof nor a real example was found. It can help to say what matters about one certain place, as in `a[k] == 0`, next to the `forall`, or to put a part of the function in one of its own. That an array is in order is best said for every pair, `forall i in 0..a.len, j in i..a.len: a[i] <= a[j]`, and not only for neighbours.

```arcp refused AP0393
fn f(a: [i32]) -> (r: i32)
  requires a.len > 300
  requires forall i in 0..a.len: i + 1 < a.len implies a[i] <= a[i + 1]
  ensures  r <= a[300]
{ return a[0]; }
```

```arcp
fn f(a: [i32]) -> (r: i32)
  requires a.len > 300
  requires forall i in 0..a.len, j in i..a.len: a[i] <= a[j]
  ensures  r <= a[300]
{ return a[0]; }
```

## Codes that this version does not give

AP0401 to AP0404 are remarks about programs that are proven but may not be what was meant: an `ensures` that says nothing, an `if` with a side
that never runs, a contract that promises nothing about its result, and a call that copies a whole array without need. The first version of the
compiler gave them. This one does not yet, but `arcproof explain` already knows them. So read your contracts with these four in mind;
`arcproof contract` helps with weak ones. AP0405 is given today: the program uses
`start_program`, so it can start another program, and nothing is proven about what that one does.
