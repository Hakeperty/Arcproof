# The library

Each file of `library/` is an ordinary ArcProof program without a `main`. Nothing in it is trusted: what a program uses is proven again with
that program. `use "library/text.arcp";` makes its functions known. (`use text;` and `use math;` take the older ones that are inside the compiler.)

A part of a text is always given as `t, from, to`: the bytes from `from` up to `to - 1`, as in `print(t[from..to])`. All of them require
`from <= to <= t.len`. A place that is not found is `to`.

What a contract cannot say today is said here, under **Tested, not proven**. Functions of the library that are not named here are helpers of the others.

## How to use it

Put the folder `library` beside your program; a program cannot use files in a folder above its own. Then:

- Name every file whose functions you call. `read.arcp` uses `text.arcp`, but a program that calls `text_end` itself has to say `use "library/text.arcp";` too.
- `use "library/text.arcp";` and `use text;` do not go together, and neither can a function of your own have a name from here (AP0102).
- Places, counts and widths are `u64`, bytes are `u8`, texts are `[u8]`. A text that `main` got ends at its first 0: use `text_end`.
- An array that is changed is made with `let mut` and given with `mut`. Such a call is a statement of its own: `end = put_text(mut line, end, "x");`, never inside
  `print(...)` or a calculation.
- A byte is written as its number: 10 end of a line, 32 space, 34 `"`, 44 comma, 45 `-`, 46 point, 48 to 57 the digits, 58 colon, 59 semicolon.
- After a call only the `ensures` of the function are known. When a proof needs more, read its contract in the file: it stands above the code.

A whole program: it reads lines of a name and an amount, sorts them and prints a table with the sum.

```arcp file=table.arcp
use "library/text.arcp";
use "library/read.arcp";
use "library/write.arcp";
use "library/sort_i64.arcp";

const LINES = "Rent,850.00\nFood,312.5\nBooks,24.90\n";
const MOST = 10;

fn main() {
  let mut cents = [0i64; MOST];      // the amounts, as cents
  let mut starts = [0u64; MOST];     // where the line of each one begins
  let mut n: u64 = 0;
  let mut sum: i64 = 0;
  let mut from: u64 = 0;
  while from < LINES.len and n < MOST
    invariant n <= MOST and forall i in 0..MOST: starts[i] <= LINES.len
    invariant -1_000_000_000 * n <= sum and sum <= 1_000_000_000 * n
    decreases LINES.len - from
  {
    let to = find_byte(LINES, from, LINES.len, 10);
    let comma = find_byte(LINES, from, to, 44);
    if comma < to and is_decimal(LINES, comma + 1, to, 2) {
      let value = decimal_of(LINES, comma + 1, to, 2);
      if -1_000_000_000 <= value and value <= 1_000_000_000 {
        cents[n] = value;
        starts[n] = from;
        sum += value;
        n += 1;
      }
    }
    from = to + 1;
  }
  let mut t = [0u64; 2 * MOST];
  sort_i64(mut cents, n, mut t);     // t[k] tells which line the amount at k came from
  let mut line = [0u8; 80];
  let mut small = [0u8; 40];
  let mut k: u64 = 0;
  while k < n
    invariant k <= n and n <= MOST and forall i in 0..n: t[i] < n
    invariant forall i in 0..MOST: starts[i] <= LINES.len
    decreases n - k
  {
    let begin = starts[t[k]];
    let comma = find_byte(LINES, begin, LINES.len, 44);
    let mut end = put_left(mut line, 0, LINES, begin, comma, 10);
    let digits = put_decimal(mut small, 0, cents[k], 2);
    end = put_right(mut line, end, small, 0, digits, 10);
    print(line[0..end]);
    k += 1;
  }
  let digits = put_decimal(mut small, 0, sum, 2);
  let mut end = put_text(mut line, 0, "sum       ");
  end = put_right(mut line, end, small, 0, digits, 10);
  print(line[0..end]);
}
```

```text
Books          24.90
Food          312.50
Rent          850.00
sum          1187.40
```

## text: looking at texts

| Function | What it gives |
|---|---|
| `text_end(t)` | the first place with a 0, or `t.len`: how long an input of `main` is |
| `find_byte(t, from, to, c)` | the first place with the byte c |
| `find_text(t, from, to, w)` | the first place where the text w stands |
| `is_word(t, from, to, w)` | whether the part is exactly w |
| `stands_at(t, at, to, w)` | whether w stands at the place `at` |
| `same_bytes(a, b)` | whether two whole arrays are equal |
| `same_part(a, x, b, y, n)` | whether n bytes from x and from y on are equal; a and b can be the same array |
| `same_letters(a, x, b, y, n)` | the same, with large and small letters (A to Z) taken as equal |
| `same_start(a, a_from, a_to, b, b_from, b_to)` | how many bytes are equal at the start. The next byte says which text comes first |
| `skip_spaces(t, from, to)` | the first place that is no space, tab or end of a line |
| `spaces_begin(t, from, to)` | where the spaces at the end begin |
| `digits_end(t, from, to)` | the first place that is no digit |
| `field_end(t, from, to, mark)` | the first `mark` that is not between quotes |
| `make_small(mut t, from, to)` | makes the letters A to Z small |
| `is_space(c)`, `is_digit(c)`, `is_letter(c)` | what kind of byte c is |
| `small_letter(c)`, `large_letter(c)` | the letter in the other size |

```arcp file=text.arcp
use "library/text.arcp";

fn main() {
  let line = "  Anna, 27, \"Bonn, Rhein\"  ";
  let n = line.len;
  let first = skip_spaces(line, 0, n);
  let last = spaces_begin(line, first, n);
  print("skip_spaces and spaces_begin [", line[first..last], "]");
  let comma = find_byte(line, first, last, 44);
  print("find_byte ", comma);
  print("find_text ", find_text(line, 0, n, "Bonn"), " and ", find_text(line, 0, n, "Rome"));
  print("is_word ", is_word(line, first, comma, "Anna"), " ", is_word(line, first, comma, "Ann"));
  print("stands_at ", stands_at(line, 8, n, "27"), " ", stands_at(line, 7, n, "27"));
  print("digits_end ", digits_end(line, 8, n));
  print("field_end ", field_end(line, 11, last, 44), " and ", find_byte(line, 11, last, 44));
  print("same_bytes ", same_bytes("abc", "abc"), " ", same_bytes("abc", "abcd"));
  print("same_part ", same_part("banana", 1, "banana", 3, 3), " ", same_part("banana", 0, "banana", 1, 3));
  print("same_letters ", same_letters("ANNA", 0, line, 2, 4), " ", same_letters("A[", 0, "a{", 0, 2));
  let same = same_start("carpet", 0, 6, "cart", 0, 4);
  print("same_start ", same);
  let mut name = "ANNA-B";
  make_small(mut name, 0, 6);
  print("make_small ", name[0..6]);
  let mut data = [0u8; 10];
  data[0] = 65;
  print("text_end ", text_end(data));
  print("is_space ", is_space(32), ", is_digit ", is_digit(53), ", is_letter ", is_letter(53));
  print("small_letter ", small_letter(65), ", large_letter ", large_letter(97));
}
```

```text
skip_spaces and spaces_begin [Anna, 27, "Bonn, Rhein"]
find_byte 6
find_text 13 and 27
is_word true false
stands_at true false
digits_end 10
field_end 25 and 17
same_bytes true false
same_part true false
same_letters true false
same_start 3
make_small anna-b
text_end 1
is_space true, is_digit true, is_letter false
small_letter 97, large_letter 65
```

**Tested, not proven:** which `mark` `field_end` takes when there are quotes in front of it; without quotes it is proven. That `find_text` gives the *first*
place is proven, but in its helper `find_text_and`, which says it about any one place that the caller chooses; `find_text` itself
promises it only for `from`.

## compare: how much two texts differ

| Function | What it gives |
|---|---|
| `edit_distance(a, n, b, m, mut t)` | how many letters have to be put in, taken out or changed, at least, to make `b[0..m]` from `a[0..n]` (Levenshtein) |
| `common_length(a, n, b, m, mut t)` | how long the longest common part is: letters that are in both in the same order, but not always right behind each other |
| `common_places(a, n, b, m, t, mut both, mut in_a, mut in_b)` | that part, `both[0..r]`, and the place of each letter in a and in b. `t` has to come from `common_length` with the same a, n, b and m |
| `common_length_u64`, `common_places_u64` | the same for arrays of `u64`, for example with one number for each line of a text, the same one for equal lines. What is not in the common part was taken out or put in |

`t` is a table for the work, of `u64`: `(n + 1) * COMPARE_ROW` places, which is 1024 for each letter of a and one more. **b can have at most 1023 letters**, so give the longer text first. The time is n times m steps.

```arcp file=compare.arcp
use "library/compare.arcp";

fn apart(a: [u8; 9], b: [u8; 9]) -> (r: u64) {
  let mut t = [0u64; 10240];
  return edit_distance(a, 9, b, 9, mut t);
}

fn main() {
  let mut t = [0u64; 10240];
  let mut both = [0u8; 9];
  let mut in_a = [0u64; 9];
  let mut in_b = [0u64; 9];
  print(apart("intention", "execution"));
  let n = common_length("intention", 9, "execution", 9, mut t);
  let r = common_places("intention", 9, "execution", 9, t, mut both, mut in_a, mut in_b);
  print(n, ": ", both[0..r]);
}
```

```text
5
5: etion
```

**Proven**: each number in the table is what the definition says. The distance to nothing is the length; when the last letters are the same it is that of the two texts without them; else it is one more than the least of the three with one letter less. For the common part in the same way. `common_places` gives as many places as `common_length` said, they go up in both texts, and `both` has the letter that stands there in a and in b.

## changes: what changed between two texts

Which lines stay, which were taken out and which were put in, with as few changes as possible, as `diff` shows it.

| Function | What it gives |
|---|---|
| `changes_number(a, a_start, a_end, n, b, b_start, b_end, m, p, q, mut a_id, mut b_id)` | a number for each line: `a_id[i]` for line i of a, `b_id[j]` for line j of b. A line of a and a line of b have the same number exactly when they are the same. The lines are given by where they start and end, as `line_split_into` of [lines](#lines-splitting-text-into-lines) does. Both texts need a line at least |
| `changes_find(a, n, b, m, mut t, mut both, mut in_a, mut in_b, mut kind, mut at_a, mut at_b, mut what)` | the steps that make `b[0..m]` from `a[0..n]`, arrays of `u64` such as those numbers; its result is how many |

Step s is `CHANGES_KEEP`, `CHANGES_OUT` or `CHANGES_IN`, in `kind[s]`. It is about element `at_a[s]` of a (stays or goes) and element `at_b[s]` of b (stays or comes), and `what[s]` is the element. `kind` and `what` need n + m places, `at_a` and `at_b` one more. `t`, `both`, `in_a` and `in_b` are room to work in: `(n + 1) * COMPARE_ROW` places for t and m for the others, as for [compare](#compare-how-much-two-texts-differ). **b can have at most 1023 lines.**

`p` and `q` are only for the promise, which is about line p of a and line q of b, whichever they are. The result says if those two are the same. When you don't need that, give 0 and 0.

```arcp file=changes.arcp
use "library/changes.arcp";
use "library/lines.arcp";

fn main() {
  let a = "milk\nbread\neggs\ntea\n";
  let b = "milk\neggs\nrice\ntea\n";
  let mut a_start = [0u64; 8];
  let mut a_end = [0u64; 8];
  let mut b_start = [0u64; 8];
  let mut b_end = [0u64; 8];
  let mut a_id = [0u64; 8];
  let mut b_id = [0u64; 8];
  let mut t = [0u64; 9216];
  let mut both = [0u64; 8];
  let mut in_a = [0u64; 8];
  let mut in_b = [0u64; 8];
  let mut kind = [0u64; 16];
  let mut at_a = [0u64; 17];
  let mut at_b = [0u64; 17];
  let mut what = [0u64; 16];
  let n = line_split_into(a, 0, a.len, mut a_start, mut a_end);
  let m = line_split_into(b, 0, b.len, mut b_start, mut b_end);
  if n > 0 and m > 0 {
    let same = changes_number(a, a_start, a_end, n, b, b_start, b_end, m, 0, 0, mut a_id, mut b_id);
    let steps = changes_find(a_id, n, b_id, m, mut t, mut both, mut in_a, mut in_b, mut kind, mut at_a, mut at_b, mut what);
    let mut s: u64 = 0;
    while s < steps
      invariant s <= steps
      decreases steps - s
    {
      let i = at_a[s];
      let j = at_b[s];
      if kind[s] == CHANGES_KEEP { print("  ", a[a_start[i]..a_end[i]]); }
      if kind[s] == CHANGES_OUT { print("- ", a[a_start[i]..a_end[i]]); }
      if kind[s] == CHANGES_IN { print("+ ", b[b_start[j]..b_end[j]]); }
      s += 1;
    }
  }
}
```

```text
  milk
- bread
  eggs
+ rice
  tea
```

**Proven**:

- `changes_number`: `a_id[p] == b_id[q]` says exactly whether lines p and q have the same bytes, for every p and q.
- `changes_find`: the steps begin at the start of both, each goes on from where the one before stopped, and they end at the end of both. What stays is the same in a and in b. So they make b from a. There are `n + m - t[n * COMPARE_ROW + m]` steps, and t is the table of the longest common part, so no list of steps has more elements that stay.

## write: putting a line together

Each function writes from the place `at` on and gives the place behind what it wrote. When the array is full, the rest is left out and that place is
`out.len`. What is in front of `at` stays as it was. `at <= out.len` is all that is required.

| Function | What it writes |
|---|---|
| `put_byte(mut out, at, c)` | one byte |
| `put_many(mut out, at, c, many)` | the same byte many times |
| `put_text(mut out, at, w)` | the text w |
| `put_part(mut out, at, t, from, to)` | a part of t |
| `put_left(mut out, at, t, from, to, width)` | a part of t, then spaces up to the width |
| `put_right(mut out, at, t, from, to, width)` | spaces up to the width, then the part of t |
| `put_number(mut out, at, x)` | an `i64` |
| `put_least(mut out, at, x, least)` | a `u64` with at least so many digits (1 to 32), zeros in front |
| `put_decimal(mut out, at, x, places)` | x with a point in front of its last `places` digits (0 to 9) |

```arcp file=write.arcp
use "library/write.arcp";

fn main() {
  let mut line = [0u8; 80];
  let mut small = [0u8; 40];
  let mut end = put_text(mut line, 0, "put_text");
  end = put_byte(mut line, end, 32);
  end = put_many(mut line, end, 45, 5);
  end = put_part(mut line, end, "put_part", 3, 8);
  print(line[0..end]);
  let n = put_number(mut small, 0, -1234);
  end = put_left(mut line, 0, "put_left", 0, 8, 12);
  end = put_right(mut line, end, small, 0, n, 8);
  end = put_byte(mut line, end, 124);
  print(line[0..end]);
  end = put_least(mut line, 0, 7, 2);
  end = put_byte(mut line, end, 58);
  end = put_least(mut line, end, 125, 2);
  print("put_least ", line[0..end]);
  end = put_decimal(mut line, 0, -305, 2);
  end = put_byte(mut line, end, 32);
  end = put_decimal(mut line, end, 5, 2);
  print("put_decimal ", line[0..end]);
  end = put_text(mut line, 75, "too long for it");
  print("full: ", end, " ", line[75..end]);
}
```

```text
put_text -----_part
put_left       -1234|
put_least 07:125
put_decimal -3.05 0.05
full: 80 too l
```

That the digits are those of x is proven in the helpers `put_digits`, `put_number_and` and `put_point`. They fill a table `v` that shows it: v[0] is 0 and
`v[i + 1] == 10 * v[i] + digit i`, so v[2] is the number that the first two digits make, and the last one is x (without its `-`). A program whose own proof needs the value calls
those. The functions above promise only the place, the `-`, the point and that the rest are digits, which keeps the proof of a program that prints numbers short.

## sets: disjoint sets that can be joined

The numbers from 0 to n - 1, in sets. **a and b are in the same set when `label[a] == label[b]`.** The label of a set is one of its members.

| Function | What it does |
|---|---|
| `sets_start(mut label, mut next, mut place, mut last, n)` | makes a set of its own of every number |
| `sets_join(mut label, mut next, mut place, mut last, n, a, b)` | joins the set of a with the set of b. The result is the label of all its members then |
| `sets_collect(mut label, mut next, mut place, mut last, n, a, b)` | the same for two labels, by looking at all n numbers. `sets_join` uses it when the short way could not be proven to fit |

The four arrays belong to the caller and need n places each. Only `label` is for reading. `sets_join` gives the members of the smaller set the label of the larger one, so n joins take about n * log2(n) steps, and asking takes one.

```arcp file=sets.arcp
use "library/sets.arcp";

fn main() {
  let mut label = [0u64; 6];
  let mut next = [0u64; 6];
  let mut place = [0u64; 6];
  let mut last = [0u64; 6];
  sets_start(mut label, mut next, mut place, mut last, 6);
  let a = sets_join(mut label, mut next, mut place, mut last, 6, 0, 1);
  let b = sets_join(mut label, mut next, mut place, mut last, 6, 4, 5);
  let c = sets_join(mut label, mut next, mut place, mut last, 6, 1, 4);
  print(label[0] == label[5], " ", label[0] == label[2]);
}
```

```text
true false
```

**Proven**: after `sets_join` exactly the members of the two sets have the result as their label, and all others keep the label they had. To join in a loop, repeat the six `ensures` about the arrays in `sets_start` as its invariants, as in `tests/library/sets_ok_all.arcp`.

**Tested, not proven:** how many steps it takes.

## parts: the connected parts of a graph

Which points are connected, when each edge can be used in both directions. The edges are `from[0..m]` and `to[0..m]`, in any order.

| Function | What it gives |
|---|---|
| `parts_find(from, to, m, n, colour, tint, mut part, mut edge, mut first, mut label, mut place, mut last)` | how many parts there are. `part[v]` is the number of the part of point v, `edge[e]` that of edge e, and `first[j]` is the first point of part j. The parts are numbered from 0 on in the order of their first points |

`edge` and `tint` need m places, the others n. `label`, `place` and `last` are room to work in. `colour` and `tint` are only for the promise below: when you don't need it, give arrays of 0.

```arcp file=parts.arcp
use "library/parts.arcp";

// Cables between 6 computers.
const FROM: [u64; 3] = [4, 1, 5];
const TO: [u64; 3] = [0, 3, 4];

fn main() {
  let colour = [0u64; 6];
  let tint = [0u64; 3];
  let mut part = [0u64; 6];
  let mut edge = [0u64; 3];
  let mut first = [0u64; 6];
  let mut label = [0u64; 6];
  let mut place = [0u64; 6];
  let mut last = [0u64; 6];
  let r = parts_find(FROM, TO, 3, 6, colour, tint, mut part, mut edge, mut first, mut label, mut place, mut last);
  print(r, " parts: ", part[0], " ", part[1], " ", part[2], " ", part[3], " ", part[4], " ", part[5]);
}
```

```text
3 parts: 0 1 2 1 0 0
```

**Proven**, for every graph:

- Both ends of each edge are in the same part.
- Points in the same part are connected. That is said with colours: give each point any colour, so that each edge joins two points of one colour (`tint` has the colour for each edge). Then all points of a part have the same colour. The function never looks at the colours, so this holds for all of them, also for the one that gives each connected part its own.
- The numbers go from 0 to r - 1, each is used, `first[j]` is the least point of part j, and `first` goes up. So there is only one right answer for `part`.

To add edges one after the other and ask in between, use [sets](#sets-disjoint-sets-that-can-be-joined).

## read: numbers out of a text

| Function | What it gives |
|---|---|
| `is_whole(t, from, to)` | whether the part is a whole number that fits in an `i64`: `-` or nothing, then digits only |
| `whole_of(t, from, to)` | that number, and 0 when it is none |
| `is_decimal(t, from, to, places)` | whether it is a number with at most `places` digits behind its point: `12`, `-3.5`, but not `.5` and `5.` |
| `decimal_of(t, from, to, places)` | the number without its point: `-3.5` with 2 places is -350, and 0 when it is none. So money is counted in cents and never rounded |
| `is_u64(t, from, to)`, `u64_of(t, from, to)` | the same as the first two for a `u64`, in digits only |

```arcp file=read.arcp
use "library/read.arcp";

fn main() {
  print("is_whole ", is_whole("-12", 0, 3), " ", is_whole("1-2", 0, 3), " ", is_whole("9223372036854775808", 0, 19));
  print("whole_of ", whole_of("sum -12;", 4, 7));
  print("is_decimal ", is_decimal("12.50", 0, 5, 2), " ", is_decimal("12.505", 0, 6, 2), " ", is_decimal("12.", 0, 3, 2));
  print("is_u64 ", is_u64("18446744073709551615", 0, 20), ", u64_of ", u64_of("18446744073709551615", 0, 20));
  print("decimal_of ", decimal_of("-3.5", 0, 4, 2), " ", decimal_of("0.05", 0, 4, 2), " ", decimal_of("7", 0, 1, 3));
}
```

```text
is_whole true false false
whole_of -12
is_decimal true false false
is_u64 true, u64_of 18446744073709551615
decimal_of -350 5 7000
```

A number has at most 60 bytes. That it is the right one is proven in the helpers `read_digits`, `read_decimal` and `decimal_and`, with the same kind of table as in `write`.

**Tested, not proven:** that every right number is accepted. Proven is that what is accepted is a number, and `read_digits` stops only where the number gets too large.

## motion: speeding up, falling, bouncing

Small steps for moving things in games, in whole numbers. The same start gives the same way on every computer, which a replay or a game over a network needs. Places are counted in parts of a pixel, 256 (`MOTION_UNIT`) for one, and a speed is how many parts it goes in one step. Call each function once for x and once for y.

| Function | What it does |
|---|---|
| `motion_step(m, pull, most)` | one step: the speed changes by `pull`, to at most `most` in both directions, and then the place changes by the speed. `m` is a `Motion { place, speed }` |
| `motion_steps(m, pull, most, steps)` | many such steps |
| `motion_toward(value, goal, change)` | nearer to the goal by at most `change`, never past it: for speeding up, for braking (goal 0), for a camera that follows |
| `motion_limit(speed, most)` | the speed, but not faster than `most` in both directions |
| `motion_bounce(m, low, high)` | one step between two walls: what would go past a wall comes back by the same amount |
| `motion_pixel(place)` | the pixel of a place, rounded down, also below 0 |

```arcp file=motion.arcp
use "library/motion.arcp";

fn main() {
  let mut ball = Motion { place: 0, speed: 0 };
  let mut k: u64 = 0;
  while k < 4
    invariant -5120 <= ball.speed and ball.speed <= 5120
    invariant -5120 * k <= ball.place and ball.place <= 5120 * k
    decreases 4 - k
  {
    ball = motion_step(ball, 200, 5120);
    print("pixel ", motion_pixel(ball.place), ", speed ", ball.speed);
    k += 1;
  }
}
```

```text
pixel 0, speed 200
pixel 2, speed 400
pixel 4, speed 600
pixel 7, speed 800
```

**Proven**: exactly what each single step does, that a bouncing thing is always between its walls and keeps its speed, and that `steps` steps never go farther than `steps * most`. **Tested, not proven:** the exact place after `motion_steps`. To move among walls instead of only between two, give the way of a step to `box_slide_x` and `box_slide_y` of `library/boxes.arcp`.

## files: why it failed

`error_text(code)` gives the reason in words, with zeros behind it, for a number below 0 from `read_file`, `write_file`, `replace_file` or `write_program`.

```arcp file=files.arcp
use "library/files.arcp";
use "library/text.arcp";

fn main() {
  let mut data = [0u8; 100];
  let mut size = 0;
  data, size = read_file("/no/such/file");
  let why = error_text(size);
  print("error_text ", why[0..text_end(why)]);
}
```

```text
error_text there is no such file or folder
```

## cache: the values that were used last (LRU)

For values that take long to make: remember them, and make them again only when they were forgotten. When the cache is full, the key that was not used for the longest time has to go.

| Function | What it does |
|---|---|
| `cache_use(mut keys, mut values, n, key)` | looks for the key. When the result is `true`, its value is `values[0]`, and the key counts as just used |
| `cache_put(mut keys, mut values, n, room, key, value)` | remembers a value, for at most `room` keys. The result is a `CachePut { count, full, key, value }`: the new n, and when `full` is `true`, the key and the value that had to go |
| `cache_forget(mut keys, mut values, n, key)` | forgets the key. The result is the new n |
| `cache_find(keys, n, key)` | the place of the key, or n. Does not count as a use |

The keys stand in the order of their use, `keys[0]` first. An empty cache is `n = 0`; nothing has to be set up. Each function goes through the n keys, so this is for up to some hundred.

```arcp file=cache.arcp
use "library/cache.arcp";

fn main() {
  let mut keys = [0u64; 2];
  let mut values = [0u64; 2];
  let a = cache_put(mut keys, mut values, 0, 2, 10, 100);
  let b = cache_put(mut keys, mut values, a.count, 2, 20, 200);
  let found = cache_use(mut keys, mut values, b.count, 10);
  print(found, " ", values[0]);
  let c = cache_put(mut keys, mut values, b.count, 2, 30, 300);
  print(c.full, ", key ", c.key, " was forgotten");
}
```

```text
true 100
true, key 20 was forgotten
```

**Proven**: exactly which key is at which place after every call, so also that the forgotten one is the one that was not used for the longest time. In a loop, repeat the rule that no key is there twice: `forall i in 0..n, j in 0..n: i < j implies keys[i] != keys[j]`.

## sort: with the same elements

`sort_i64(mut a, n, mut t)` brings the first n elements into order, the smallest first; equal ones keep their order. Each type has a
file of its own: `sort_i32`, `sort_u64`, `sort_u32` and `sort_u8` are there too. It requires `n <= a.len` and `2 * n <= t.len`. What is in `t` before does not matter. After it:

- `t[i]` is the place where the element at i was before, so names, prices and dates of a row can follow the number they belong to;
- `t[n + j]` is the place where the element that was at j is now.

The contract says that both halves undo each other, that `a[i]` is the old element at `t[i]`, and that everything is in order. So no element is lost, none
is there twice, and only one result meets the contract. It takes about n * log n steps (heapsort, and then one pass that proves the order).

```arcp file=sort.arcp
use "library/sort_i64.arcp";

const NAMES = "Anna Ben  CarlaDora ";

fn main() {
  let mut ages = [41, 27, 35, 27];
  let mut t = [0u64; 8];
  sort_i64(mut ages, 4, mut t);
  let mut k: u64 = 0;
  while k < 4
    invariant forall i in 0..4: t[i] < 4
    decreases 4 - k
  {
    print("sort_i64 ", ages[k], " ", NAMES[5 * t[k]..5 * t[k] + 5]);
    k += 1;
  }
  print("Anna is now at ", t[4]);
}
```

```text
sort_i64 27 Ben  
sort_i64 27 Dora 
sort_i64 35 Carla
sort_i64 41 Anna 
Anna is now at 3
```

**Not proven:** how fast it is. If the heap were wrong, the last pass would still sort, in up to n * n steps.

## sorted_map: a map with its keys in order

From numbers to numbers. The map is two arrays and a count: `keys[i]` has the value `values[i]` for i below n, the keys go up, and none is there twice. An empty map is `n = 0`; nothing has to be set up.

| Function | What it does |
|---|---|
| `map_get(keys, values, n, key, other)` | the value of the key, or `other` when it is not there |
| `map_has(keys, n, key)` | whether the key is there |
| `map_put(mut keys, mut values, n, key, value)` | gives the key this value. The result is a `MapPlace { place, count }`: where it is, and the new n. Needs room for one more: `n < keys.len` |
| `map_remove(mut keys, mut values, n, key)` | takes the key out, when it is there. `count` is the new n |
| `map_place(keys, n, key)` | the place of the first key that is not below `key`, or n |

Because the keys are in order, all keys from a to b are next to each other: start at `map_place(keys, n, a)` and go on while `keys[i] <= b`. Finding takes about log2(n) looks; a new key and a removed one move all keys behind them, so this map is for some thousand keys.

```arcp file=sorted_map.arcp
use "library/sorted_map.arcp";

fn main() {
  let mut keys = [0u64; 10];
  let mut values = [0u64; 10];
  let a = map_put(mut keys, mut values, 0, 1990, 5);
  let b = map_put(mut keys, mut values, a.count, 1970, 3);
  let c = map_put(mut keys, mut values, b.count, 1980, 4);
  let d = map_put(mut keys, mut values, c.count, 1990, 6);
  let n = d.count;
  print(n, " keys, 1990 has ", map_get(keys, values, n, 1990, 0));
  let mut i = map_place(keys, n, 1975);
  while i < n
    decreases n - i
  {
    print(keys[i], ": ", values[i]);
    i += 1;
  }
}
```

```text
3 keys, 1990 has 6
1980: 4
1990: 6
```

**Proven**: everything above: the order, that `map_get` gives the value of exactly this key, and that putting in or taking out one key changes no other. In a loop, repeat the rule about the order as an invariant: `forall i in 0..n, j in 0..n: i < j implies keys[i] < keys[j]`.

## search: in arrays of numbers

For `i64`, `i32`, `u64`, `u32` and `u8`, always the first n elements, `n <= a.len`. Each contract allows one answer.

| Function | What it gives |
|---|---|
| `find_i64(a, n, x)` | the first place with x, or n |
| `place_i64(a, n, x)` | for elements in order (required): the first place that is not below x. Takes 20 steps for a million elements |
| `in_order_i64(a, n)` | whether they are in order, which is what `place_i64` requires |
| `smallest_i64(a, n)`, `largest_i64(a, n)` | the first place of the smallest or largest; requires `n > 0` |
| `turn_i64(mut a, n)` | turns them around: the last one comes first |

```arcp file=search.arcp
use "library/search.arcp";

fn main() {
  let mut a = [2, 3, 5, 5, 8];
  print("in_order_i64 ", in_order_i64(a, 5));
  print("find_i64 ", find_i64(a, 5, 5), " ", find_i64(a, 5, 4));
  if in_order_i64(a, 5) { print("place_i64 ", place_i64(a, 5, 5), " ", place_i64(a, 5, 4), " ", place_i64(a, 5, 9)); }
  print("smallest_i64 ", smallest_i64(a, 5), ", largest_i64 ", largest_i64(a, 5));
  turn_i64(mut a, 5);
  print("turn_i64 ", a[0], " ", a[1], " ", a[2], " ", a[3], " ", a[4]);
}
```

```text
in_order_i64 true
find_i64 2 5
place_i64 2 2 5
smallest_i64 0, largest_i64 4
turn_i64 8 5 5 3 2
```

## math

Every name ends in the type of its inputs and its result.

| Function | For | What it gives |
|---|---|---|
| `min(a, b)`, `max(a, b)`, `clamp(x, low, high)` | all types | the smaller, the larger, the nearest from low to high |
| `abs(x)`, `sign(x)` | `i8` to `i64` | how far from 0 (not for the lowest number of the type); -1, 0 or 1 |
| `divide_up(a, b)` | `i32 i64 u32 u64` | a / b rounded up |
| `root(x)` | `i32 i64 u32 u64` | the square root, rounded down |
| `power(base, exponent)` | `i32 i64 u32 u64` | the power, or the highest number of the type when it does not fit |
| `gcd(a, b)` | `i32 i64 u32 u64` | the greatest number that divides both |
| `digit_sum(x)`, `digit_count(x)` | `i32 i64 u32 u64` | the digits added up; how many there are |

```arcp file=math.arcp
use "library/math.arcp";

fn main() {
  print("min ", min_i32(3, -4), ", max ", max_u8(3, 4), ", clamp ", clamp_i64(300, 0, 255));
  print("abs ", abs_i64(-7), ", sign ", sign_i8(-7));
  print("divide_up ", divide_up_u32(10, 4), ", root ", root_u64(99));
  print("power ", power_u64(2, 10), " ", power_i32(10, 10));
  print("gcd ", gcd_u32(12, 18), ", digit_sum ", digit_sum_u32(287), ", digit_count ", digit_count_u32(287));
}
```

```text
min -4, max 4, clamp 255
abs 7, sign -1
divide_up 3, root 9
power 1024 2147483647
gcd 6, digit_sum 17, digit_count 3
```

**Tested, not proven:** `power` for an exponent above 2, that `gcd` divides both and is the greatest, and which number `digit_sum` gives above 9.

## number: divisors, multiples and calculating modulo m

All of it is for `u64`, and right up to the largest one: `multiply_mod_u64` does not need the product to fit.

A contract cannot say "there is a number k with `a == g * k`". So these functions give that k too: a result comes with the numbers that show it is right.

| Function | What it gives |
|---|---|
| `common_divisor_u64(a, b)` | a `Divisor`: `value`, the greatest number that divides both, with `value * a_part == a` and `value * b_part == b`. Also `x` and `y` with `x * a == y * b + value`, or `y * b == x * a + value` when `less` |
| `common_multiple_u64(a, b)` | a `Multiple`: `value`, the least number that is a multiple of both, when it `fits`. `a_times * a == b_times * b` is that number also when it does not |
| `multiply_mod_u64(a, b, m)` | a `Divided`: `a * b == turns * m + rest` with `rest < m`. Requires `b < m` |
| `inverse_mod_u64(a, m)` | an `Inverse`: `value * a == turns * m + 1` when it `exists`. Else `common` is above 1 and divides both, with `a_part` and `m_part`. Requires `m >= 2` |
| `power_mod_u64(base, exponent, m)` | base to the power, modulo m. Requires `m > 0` |

Three functions are only there for proofs, and give what a proof needs:

| Function | What is known after it |
|---|---|
| `divides_common(a, b, r, d, i, j)` | for `a == d * i` and `b == d * j`: d divides `r.value` too, as `d * k == r.value` for the result k. So no common divisor is larger |
| `multiple_of_least(a, b, r, i, j)` | for `a * i == b * j`: this common multiple is w times the least one, `w * (r.b_part * a) == a * i`. So none is smaller |
| `product_order(x, y, z)` | `(x * y) * z == x * (y * z)`, which the compiler does not know by itself |

`r` is what `common_divisor_u64(a, b)` gave. The square root is `root_u64` of `math`.

```arcp file=number.arcp
use "library/number.arcp";

fn main() {
  let d = common_divisor_u64(12, 18);
  print(d.value, ": ", d.a_part, " and ", d.b_part);
  let c = common_multiple_u64(12, 18);
  print(c.value);
  let p = multiply_mod_u64(18446744073709551615, 1_000_000_006, 1_000_000_007);
  print(p.rest);
  let i = inverse_mod_u64(3, 11);
  print(i.exists, " ", i.value);
  print(power_mod_u64(2, 1000, 1_000_000_007));
}
```

```text
6: 2 and 3
36
417656000
true 4
688423210
```

A proof that nothing larger divides both:

```arcp
use "library/number.arcp";

fn not_above(d: u64, k: u64, value: u64) -> (ok: bool)
  requires d * k == value and value > 0
  ensures d <= value
{
  return true;
}

fn largest(a: u64, b: u64, d: u64, i: u64, j: u64) -> (value: u64)
  requires a > 0 and d > 0
  requires a == d * i and b == d * j
  ensures d <= value
{
  let r = common_divisor_u64(a, b);
  let k = divides_common(a, b, r, d, i, j);
  let step = not_above(d, k, r.value);
  return r.value;
}
```

**Tested, not proven:** which number `power_mod_u64` gives for an exponent above 1, because a contract cannot say "to the power" for an exponent that is a variable. That the result is below m, and what it is for the exponents 0 and 1, is proven, and so is each multiplication in it.

## fraction: exact fractions

1/10 + 2/10 is 3/10, and nothing is ever rounded. A `Fraction { top, bottom }` has a bottom above 0, and both parts are at most `FRACTION_MOST`, 2,000,000,000, from 0.

| Function | What it does |
|---|---|
| `fraction_add(a, b)`, `fraction_subtract(a, b)`, `fraction_multiply(a, b)`, `fraction_divide(a, b)` | the exact result in lowest terms, as a `Lowest { top, bottom, common, fits, .. }`. `fraction_divide` needs `b.top != 0` |
| `fraction_of(r)` | the `Fraction` of a result, to go on with. Needs `r.fits` |
| `fraction_make(top, bottom)` | top / bottom in lowest terms, for all `i64` with a bottom above 0 |
| `fraction_compare(a, b)` | -1 when a is below b, 0 when they are the same number, 1 when a is above b |
| `fraction_floor(a)` | the largest whole number that is not above a |
| `fraction_ok(a)` | whether a is in the limits |

A result is always exact, also when its parts are above the limit. Then `fits` is `false`, and the prover does not let the program go on with it unseen.

```arcp file=fraction.arcp
use "library/fraction.arcp";

fn main() {
  let r = fraction_add(Fraction { top: 1, bottom: 10 }, Fraction { top: 2, bottom: 10 });
  print("1/10 + 2/10 = ", r.top, "/", r.bottom);
  if r.fits {
    let s = fraction_divide(fraction_of(r), Fraction { top: -9, bottom: 4 });
    print("divided by -9/4: ", s.top, "/", s.bottom);
  }
}
```

```text
1/10 + 2/10 = 3/10
divided by -9/4: -2/15
```

**Proven**: `common * top` and `common * bottom` are exactly the top and bottom of the calculation as at school, and the result is in lowest terms: it comes with x and y for which `x * top` and `y * bottom` differ by 1, so nothing above 1 divides both. The library uses `number.arcp`, and takes about 14 seconds to prove.

## prime: prime numbers and smallest factors

| Function | What it does |
|---|---|
| `is_prime(n)` | whether n is prime, for every `u64` |
| `smallest_factor(n)` | the smallest number from 2 on that divides n, as `Factor { value, times }` with `value * times == n`. It is n itself when n is prime. Needs `n >= 2` |
| `prime_table(mut low, mut times, n)` | the smallest factors of all numbers below n at once: `low[i]`, and `times[i]` is how often it goes into i. i is prime when `low[i] == i` |
| `prime_look_for(n, a, b)` | as `is_prime`, but says more: a `PrimeLook { prime, proven, value, times }` |
| `smallest_factor_for(n, a, b)`, `prime_table_for(mut low, mut times, n, a, b, c)` | the same functions with a promise about a, b and c, for proofs |

To get the factors of a number one after the other, take the smallest one, and go on with `times`:

```arcp file=prime.arcp
use "library/prime.arcp";

fn main() {
  let mut n: u64 = 5040;
  while n > 1
    decreases n
  {
    let f = smallest_factor(n);
    print(f.value);
    if f.times < n { n = f.times; } else { n = 1; }
  }
  print(is_prime(18446744073709551557));
}
```

```text
2
2
2
2
3
3
5
7
true
```

**What a, b and c are for.** "No two numbers above 1 give n" cannot be said with a `forall`, which cannot hold the product of its names. So these functions take a and b as well, and promise something about them: when n is prime, `a * b != n` for a and b above 1. Nothing is calculated with them, and the result does not depend on them. As the promise is proven for every a and b, it is the promise about all of them.

**Proven**: `smallest_factor` and `prime_table` for all their inputs; `is_prime` for every n below 4,294,967,296, and for larger ones that have a factor below 41. `proven` in a `PrimeLook` says which it was. **Tested, not proven:** the answer for the other large numbers. It comes from the test of Miller and Rabin with the first 12 primes. That this is right for all numbers of 64 bits is known from large computer searches.

`smallest_factor` tries the odd numbers up to the root of n, so for n near 2^64 it can take 2 billion steps. `is_prime` takes at most some ten thousand.

## env: environment variables

For reading `NAME=value` pairs separated by 0 bytes, such as `/proc/self/environ` loaded with `read_file`.

| Function | What it gives |
|---|---|
| `env_find(data, size, name)` | where the value of `name` starts in `data[0..size]`, or `size` when there is none |
| `env_end(data, size, start)` | the first 0 from `start` on (up to `size`), or `size` |

```arcp file=env.arcp
use "library/env.arcp";

fn main() {
  let mut data = [0u8; 65536];
  let mut size: i64 = 0;
  data, size = read_file("/proc/self/environ");
  if size > 0 {
    let n = size as u64;
    let start = env_find(data, n, "HOME");
    if start < n {
      let end = env_end(data, n, start);
      print(data[start..end]);
    } else {
      print("not set");
    }
  } else {
    print("not set");
  }
}
```

Proven: `start <= size`, and when `start < size`, the bytes right in front of `start` are `name` followed by `=`, starting at `0` or right after a `0`. `env_end` gives the first `0` from `start` on, or `size`.

## graph: distances, ways and an order

Points are the numbers from 0 to n - 1. Edge e goes from point `from[e]` to point `to[e]`, and there are m of them. **The edges stand in the order of `from`**: first those of point 0, then those of point 1. For a graph without directions give each edge both ways.

| Function | What it gives |
|---|---|
| `graph_starts(from, m, n, mut start)` | where the edges of each point begin: those of v are `start[v]..start[v + 1]`. `start` needs n + 1 places. All others need it |
| `graph_distances(from, to, m, start, n, source, mut dist, mut via, mut edge, mut q, mut at)` | in `dist`: how many edges the shortest way from `source` to each point has, or `GRAPH_FAR` when there is none. Its result is how many points were reached, and `q` has them, the nearest first |
| `graph_path(from, to, m, n, source, dist, via, edge, v, mut path, mut points)` | such a shortest way to v: its edges in `path[0..r]`, its points in `points[0..r + 1]`. Requires `dist[v] != GRAPH_FAR` |
| `graph_order(from, to, m, start, n, mut q, mut at, mut via, mut next, mut edge)` | a `GraphOrder`. When it is `ok`, `q` has all points in an order in which every edge goes forward, and `at` says where each is. Else the edges make a circle, and it is `q[first..end]` |

All arrays belong to the caller. `edge` needs m places, `start` n + 1, and the others n. `dist`, `via` and `edge` are also what `graph_path` needs. Both work once through all points and edges.

```arcp file=graph.arcp
use "library/graph.arcp";

// What has to be done before what: 0 before 1 and 2, 1 before 3, 2 before 3, 3 before 4.
const FROM: [u64; 5] = [0, 0, 1, 2, 3];
const TO: [u64; 5] = [1, 2, 3, 3, 4];

fn main() {
  let mut start = [0u64; 6];
  let mut dist = [0u64; 5];
  let mut via = [0u64; 5];
  let mut edge = [0u64; 5];
  let mut q = [0u64; 5];
  let mut at = [0u64; 5];
  let mut next = [0u64; 5];
  let mut path = [0u64; 5];
  let mut points = [0u64; 5];
  graph_starts(FROM, 5, 5, mut start);
  let reached = graph_distances(FROM, TO, 5, start, 5, 0, mut dist, mut via, mut edge, mut q, mut at);
  print("reached ", reached, ", distance of 4: ", dist[4]);
  if dist[4] != GRAPH_FAR {
    let n = graph_path(FROM, TO, 5, 5, 0, dist, via, edge, 4, mut path, mut points);
    print("way: ", points[0], " ", points[1], " ", points[2], " ", points[3]);
  }
  let r = graph_order(FROM, TO, 5, start, 5, mut q, mut at, mut via, mut next, mut edge);
  print(r.ok, ": ", q[0], " ", q[1], " ", q[2], " ", q[3], " ", q[4]);
}
```

```text
reached 5, distance of 4: 3
way: 0 1 3 4
true: 0 2 1 3 4
```

**Proven**, for every graph:

- `graph_distances`: `dist[source] == 0`; no edge leads to a point that is more than one step farther than where it starts, so no way is shorter than `dist` says; and every other point that was reached has an edge, `via`, from a point one step nearer, so there is a way that long. A point with `GRAPH_FAR` has no edge from any point that was reached.
- `graph_path`: the edges follow each other from `source` to v, and there are `dist[v]` of them.
- `graph_order`: when `ok`, each point stands in `q` once and every edge goes forward. When not, each point of `q[first..end]` has an edge to the next one, `via`, and `edge` goes from the last one back to the first.

A contract cannot look up a place of an array in another array, as in `dist[to[e]]`. A second name says the same, and that also helps in your own contracts:

```arcp norun
forall e in 0..m, w in 0..n: to[e] == w implies far[e] < dist[w]
```

## trie: many words in one tree

Words with the same start share it. Looking for a word goes letter by letter, and at each letter through the nodes that stand there side by side (at most 256), however many words there are. It also tells how much of the word is known: good for commands, key words, and completing what somebody types.

| Function | What it does |
|---|---|
| `trie_start(mut first)` | an empty tree. The result is how many nodes it has: 1 |
| `trie_add(mut parent, mut letter, mut first, mut link, count, w, from, to, mut way)` | puts the word `w[from..to]` in. The result is the new number of nodes, and `way[to - from]` is the node of the word |
| `trie_walk(parent, letter, first, link, count, w, from, to, mut way)` | how many letters of the word are known. `way[r]` is the node there |
| `trie_next(parent, letter, first, link, count, v, c)` | the node behind node v for the byte c, or 0 |
| `trie_same(parent, letter, count, w, from, n, way, other)` | for programs that have to prove more: two walks for a word meet the same nodes |

The four arrays need a place for each node, and a word of n letters makes at most n new nodes. `parent[v]` and `letter[v]` say behind which node v stands, and with which byte, so going from parent to parent reads a word backwards. `way` needs one place more than the longest word has letters. A node stands for one start of words, so **what belongs to a word goes into an array of your own, at the number of its node**: also whether it is a word, or only the start of longer ones.

```arcp file=trie.arcp
use "library/trie.arcp";

fn main() {
  let mut parent = [0u64; 16];
  let mut letter = [0u8; 16];
  let mut first = [0u64; 16];
  let mut link = [0u64; 16];
  let mut way = [0u64; 9];
  let mut meaning = [0u64; 16];
  let a = trie_start(mut first);
  let b = trie_add(mut parent, mut letter, mut first, mut link, a, "stop", 0, 4, mut way);
  if way[4] < 16 { meaning[way[4]] = 1; }
  let c = trie_add(mut parent, mut letter, mut first, mut link, b, "start", 0, 5, mut way);
  if way[5] < 16 { meaning[way[5]] = 2; }
  let known = trie_walk(parent, letter, first, link, c, "stare", 0, 5, mut way);
  print(c, " nodes, ", known, " letters of stare are known");
  let all = trie_walk(parent, letter, first, link, c, "start", 0, 5, mut way);
  if all == 5 and way[5] < 16 { print("start means ", meaning[way[5]]); }
}
```

```text
8 nodes, 4 letters of stare are known
start means 2
```

**Proven**: a walk follows the tree exactly, and stops only where there is no way on. After `trie_add` the tree has the whole word, and the nodes that were there stay as they are. No two nodes behind the same one have the same letter, so a word has only one way. `tests/library/trie_ok_found.arcp` proves with it that a word that was put in is found.

## ways: shortest ways when edges have a length

Dijkstra's method, for a graph made as for [graph](#graph-distances-ways-and-an-order). Each edge has a length from 1 to `WAYS_MOST` (1,000,000,000,000), and there can be up to `WAYS_POINTS` (10,000,000) points.

| Function | What it gives |
|---|---|
| `ways_distances(from, to, weight, m, start, n, source, mut dist, mut via, mut edge, mut keys, mut vals)` | in `dist`: the length of a shortest way from `source` to each point, or `GRAPH_FAR` when there is none. `via` is the last edge of such a way |
| `ways_path(from, to, weight, m, n, source, dist, via, edge, v, mut path, mut points, mut at)` | a shortest way to v: its edges in `path[0..r]`, its points in `points[0..r + 1]`. Requires `dist[v] != GRAPH_FAR` |

`start` is what `graph_starts` gave. All arrays belong to the caller: `edge` needs m places, `keys` and `vals` need m + 1 and at least n, and the others n. `keys`, `vals` and `at` are only room to work in.

```arcp file=ways.arcp
use "library/ways.arcp";
use "library/graph.arcp";

// Roads between 5 towns: from, to, and how long each is.
const FROM: [u64; 6] = [0, 0, 1, 1, 2, 3];
const TO: [u64; 6] = [1, 2, 2, 3, 3, 0];
const LONG: [u64; 6] = [4, 9, 3, 11, 5, 1];

fn main() {
  let mut start = [0u64; 6];
  let mut dist = [0u64; 5];
  let mut via = [0u64; 5];
  let mut edge = [0u64; 6];
  let mut keys = [0u64; 7];
  let mut vals = [0u64; 7];
  let mut path = [0u64; 5];
  let mut points = [0u64; 5];
  graph_starts(FROM, 6, 5, mut start);
  ways_distances(FROM, TO, LONG, 6, start, 5, 0, mut dist, mut via, mut edge, mut keys, mut vals);
  print("to 2: ", dist[2], ", to 3: ", dist[3], ", town 4 reached: ", dist[4] != GRAPH_FAR);
  if dist[3] != GRAPH_FAR {
    let r = ways_path(FROM, TO, LONG, 6, 5, 0, dist, via, edge, 3, mut path, mut points, mut vals);
    let mut i: u64 = 0;
    while i < r
      invariant i <= r
      decreases r - i
    {
      print(points[i], " to ", points[i + 1], ": ", LONG[path[i]]);
      i += 1;
    }
  }
}
```

```text
to 2: 7, to 3: 12, town 4 reached: false
0 to 1: 4
1 to 2: 3
2 to 3: 5
```

**Proven**, for every graph:

- `ways_distances`: `dist[source] == 0`; no edge offers a shorter way to where it leads, so no way is shorter than `dist` says; and every other point that was reached has an edge, `via`, whose start and length give exactly its distance. Edges are at least 1 long, so going back over them gets nearer to `source` each time and ends there.
- `ways_path`: the edges follow each other from `source` to v, each is the `via` of the point it leads to, and there are fewer than n of them.

The search uses the heap, and nothing is proven about it except that it is safe. When it is done, one look at every edge and point tells whether its answer is right (`ways_right`), and that look is proven. If the answer were ever wrong, `ways_slow` would run, which is proven from start to end but looks at all points for each point. So the answer does not depend on the heap, only the speed does.

## time: dates and HTTP dates

Pure arithmetic for the proleptic Gregorian calendar, years 1 to 9999 (`MIN_DAYS` = -719162 to `MAX_DAYS` = 2932896, `MIN_SECONDS` = -62135596800 to `MAX_SECONDS` = 253402300799).

`struct Date { year: i64, month: u8, day: u8 }` with `invariant 1 <= month and month <= 12 and 1 <= day and day <= 31`.

| Function | What it gives |
|---|---|
| `is_leap_year(year)` | whether `year` is a leap year |
| `days_in_month(year, month)` | how many days `month` has in `year` (28 to 31); requires `1 <= month <= 12` |
| `days_from_date(d)` | days since 1970-01-01 for years 1 to 9999 |
| `date_from_days(days)` | the `Date` for `days` since 1970-01-01 (years 1 to 9999) |
| `weekday(days)` | 0 = Sunday, 1 = Monday, ..., 4 = Thursday (1970-01-01), ..., 6 = Saturday |
| `day_of_seconds(seconds)` | whole days since 1970-01-01, rounded down toward minus infinity |
| `seconds_in_day(seconds)` | seconds inside the UTC day (0 to 86399) |
| `hour_of(seconds)`, `minute_of(seconds)`, `second_of(seconds)` | UTC hour (0..23), minute (0..59), second (0..59) |
| `put_http_date(mut out, at, seconds)` | writes e.g. `Thu, 01 Jan 2026 00:00:00 GMT` (29 bytes) at `at`; requires `out.len - at >= 29` |
| `put_http_date_parts(mut out, at, wday, d, hh, mm, ss)` | writes the same 29 bytes from split parts; proves every byte exactly via `weekday_byte` and `month_byte` |

```arcp file=time.arcp
use "library/time.arcp";

fn main() {
  let d = date_from_days(0);
  let days = days_from_date(d);
  let mut buf = [0u8; 29];
  let end = put_http_date(mut buf, 0, 1767225600);
  print(d.year, "-", d.month, "-", d.day, " ", days, " ", weekday(days), " ", is_leap_year(2024), " ", days_in_month(2024, 2));
  print(hour_of(3723), ":", minute_of(3723), ":", second_of(3723), " ", buf[0..end]);
}
```

```text
1970-1-1 0 4 true 29
1:2:3 Thu, 01 Jan 2026 00:00:00 GMT
```

Proven: `date_from_days` returns a valid date in years 1 to 9999 with `1 <= d.day <= days_in_month(d.year, d.month)` and satisfies the exact round trip `days_from_date(date_from_days(days)) == days` (via step-by-step helpers `yoe_from_doe`, `doy_from_doe_yoe`, `mp_from_doy`, `day_from_doy_mp`, and `era_yoe_to_y`). `put_weekday_name`, `put_month_name`, `put_two_digits`, `put_four_digits`, and `put_http_date_parts` prove every output byte exactly; `put_http_date` delegates directly to `put_http_date_parts`.

## args: command-line options

Because `main` receives at most 14 fixed-size texts (e.g. `a1: [u8; 256] = ""`), `args.arcp` packs non-empty arguments into `(buf, starts, ends, count)` and parses flags, options, positionals, range-checked numbers, and usage lines.

| Function | What it gives |
|---|---|
| `arg_len(a)` | length of a fixed-size text up to the first 0 byte |
| `args_push(mut buf, pos, mut starts, mut ends, count, arg, len)` | copies `arg[0..len]` into slot `count` at byte offset `pos`; returns new `pos` |
| `arg_is_double_dash(buf, from, to)` | whether `buf[from..to]` is `--` |
| `arg_is_long(buf, from, to)` | whether `buf[from..to]` starts with `--` followed by a non-`-` byte |
| `arg_is_short(buf, from, to)` | whether `buf[from..to]` is `-x` (2 bytes, second not `-`) |
| `arg_matches_long_flag(buf, from, to, name)` | whether `buf[from..to]` is `--<name>` |
| `arg_matches_long_eq(buf, from, to, name)` | whether `buf[from..to]` starts with `--<name>=` |
| `arg_find_flag(buf, starts, ends, count, name)` | index of `--<name>` before `--`, or `count` |
| `arg_find_short(buf, starts, ends, count, ch)` | index of `-<ch>` before `--`, or `count` |
| `arg_find_option(buf, starts, ends, count, name)` | index of `--<name>=value` or `--<name> value` before `--`, or `count` |
| `arg_value_start(buf, starts, ends, count, idx)` | start byte index of the option's value in `buf` |
| `arg_value_end(buf, starts, ends, count, idx)` | end byte index of the option's value in `buf` |
| `arg_find_positional(buf, starts, ends, count, which)` | index of the `which`-th positional argument (0-indexed; everything after `--` is positional) |
| `arg_i64_in_range(buf, from, to, lo, hi)` | whether `buf[from..to]` is a signed whole number in `[lo, hi]` |
| `arg_parse_i64(buf, from, to, lo, hi, fallback)` | parses signed whole number in `[lo, hi]`, else `fallback` |
| `arg_u64_in_range(buf, from, to, lo, hi)` | whether `buf[from..to]` is an unsigned whole number in `[lo, hi]` |
| `arg_parse_u64(buf, from, to, lo, hi, fallback)` | parses unsigned whole number in `[lo, hi]`, else `fallback` |
| `put_usage_header(mut out, at, prog, summary)` | writes `usage: <prog> <summary>\n` |
| `put_usage_option(mut out, at, short_ch, name, desc)` | writes `  -x, --<name>  <desc>\n` (or without `-x, ` when `short_ch == 0`) |

```arcp file=args.arcp
use "library/args.arcp";

fn main() {
  let mut buf = [0u8; 128];
  let mut starts = [0u64; 4];
  let mut ends = [0u64; 4];
  let mut pos: u64 = 0;
  let mut count: u64 = 0;
  pos = args_push(mut buf, pos, mut starts, mut ends, count, "-v", 2); count = count + 1;
  pos = args_push(mut buf, pos, mut starts, mut ends, count, "--port=8080", 11); count = count + 1;
  let opt = arg_find_option(buf, starts, ends, count, "port");
  if opt < count {
    let vs = arg_value_start(buf, starts, ends, count, opt);
    let ve = arg_value_end(buf, starts, ends, count, opt);
    if vs <= ve {
      print(arg_parse_u64(buf, vs, ve, 1, 65535, 80));
    }
  }
}
```

```text
8080
```

Proven: all array bounds, slice bounds, `arg_parse_i64` / `arg_parse_u64` range guarantees (`lo <= val <= hi`), exact byte copy and slot updates in `args_push`, exact matching in `arg_matches_long_flag` / `arg_matches_long_eq`, and exact output bytes in `put_usage_header` when `out` has room. Note: `arg_find_flag` and `arg_find_option` cannot repeat the `forall` byte comparison over `buf[starts[idx] + 2 + i]` in their contract (AP0206); the byte match is checked inside the loop via `arg_matches_long_flag` / `arg_matches_long_eq` and verified by `tests/library/args_parse.arcp`.

## csv: RFC 4180 CSV

Read and write RFC 4180 CSV fields over byte slices `(t, from, to)`. Fields containing `,` (44), `"` (34), `\n` (10), or `\r` (13) are quoted with doubled quotes `""`.

| Function | What it gives |
|---|---|
| `csv_is_special(c)` | whether byte `c` requires quoting (`,`, `"`, `\n`, `\r`) |
| `csv_needs_quote(t, from, to)` | whether `t[from..to]` contains any special byte |
| `csv_quote_count(t, from, to)` | number of `"` bytes in `t[from..to]` |
| `csv_put_field(mut out, at, t, from, to)` | writes a field into `out`, quoting and doubling `"` when needed; saturates at `out.len` |
| `csv_put_sep(mut out, at)` | writes `,` |
| `csv_put_crlf(mut out, at)` | writes `\r\n` |
| `csv_put_lf(mut out, at)` | writes `\n` |
| `csv_field_end(t, from, to)` | index of the next unquoted `,`, `\r`, `\n`, or `to` |
| `csv_field_valid(t, from, to)` | whether a raw field slice is syntactically valid RFC 4180 |
| `csv_unescape_field(mut out, at, t, from, to)` | decodes a raw field (strips outer quotes, collapses `""` to `"`) |
| `csv_next_row(t, from, to)` | skips `\r\n` (+2), `\n` (+1), or `\r` (+1) |
| `csv_row_end(t, from, to)` | index of the next unquoted `\r`, `\n`, or `to` |

```arcp file=csv.arcp
use "library/csv.arcp";

fn main() {
  let mut wire = [0u8; 64];
  let mut dec = [0u8; 64];
  let src = "Ada, \"L.\"";
  let w = csv_put_field(mut wire, 0, src, 0, src.len);
  let fe = csv_field_end(wire, 0, w);
  let d = csv_unescape_field(mut dec, 0, wire, 0, fe);
  print(wire[0..w], " -> ", dec[0..d]);
}
```

```text
"Ada, ""L.""" -> Ada, "L."
```

Proven: all array and slice bounds, termination, exact `csv_needs_quote` and `csv_next_row` semantics, delimiter guarantees for `csv_field_end` and `csv_row_end`, opening quote for quoted `csv_put_field`, and the full unquoted round trip `csv_put_field` -> `csv_field_end` -> `csv_unescape_field` (verified in `tests/library/csv_roundtrip_unquoted.arcp`).

**Tested, not proven:** the quoted-field round trip (escaping and unescaping arbitrary doubled `""` sequences in coupled loops) is tested rather than proven, in `tests/library/csv_roundtrip.arcp` (0 mismatches) and `tests/library/csv_parse_rfc4180.arcp`.

## format: alignment and number formatting

Extends `library/write.arcp` (without duplicating it) with custom-padded left/right/center alignment, signed and zero-padded numbers, thousands separators, and fixed-decimal formatting.

| Function | What it gives |
|---|---|
| `put_left_pad(mut out, at, t, from, to, width, pad)` | left-aligns `t[from..to]` in `width` bytes padded on the right with `pad` |
| `put_right_pad(mut out, at, t, from, to, width, pad)` | right-aligns `t[from..to]` in `width` bytes padded on the left with `pad` |
| `put_center(mut out, at, t, from, to, width, pad)` | centers `t[from..to]` in `width` bytes padded with `pad` (odd extra pad on the right) |
| `put_sign(mut out, at, x, plus_sign, space_sign)` | writes `-`, `+`, ` `, or nothing |
| `put_signed_padded(mut out, at, x, width, pad, plus_sign, space_sign)` | formats signed `x` with width/pad/sign (when `pad == 48`, sign precedes zeros) |
| `put_grouped_digits(mut out, at, d, from, to, sep)` | inserts `sep` every 3 digits from the right |
| `put_number_grouped(mut out, at, x, sep)` | formats signed `x` with thousands separator `sep` |
| `put_decimal_fixed(mut out, at, x, places, width, pad, plus_sign)` | formats fixed-point `x` with `places` decimals, width, pad, and optional `+` |

```arcp file=format.arcp
use "library/format.arcp";

fn main() {
  let mut buf = [0u8; 64];
  let a = put_center(mut buf, 0, "ok", 0, 2, 6, 46);
  let b = put_signed_padded(mut buf, a, -42, 6, 48, false, false);
  let c = put_number_grouped(mut buf, b, 1234567, 44);
  if a <= b and b <= c {
    print(buf[0..a], " ", buf[a..b], " ", buf[b..c]);
  }
}
```

```text
..ok.. -00042 1,234,567
```

Proven: exact output bytes and lengths for `put_left_pad`, `put_right_pad`, `put_center`, and `put_sign` when `out` has room; exact output length for `put_grouped_digits` when `out` has room; width and buffer bounds for `put_signed_padded`, `put_number_grouped`, and `put_decimal_fixed`.

## lines: splitting text into lines

Splits byte slices `(t, from, to)` on `\n` (10) and `\r\n` (13, 10), keeping a final line without a terminator.

| Function | What it gives |
|---|---|
| `line_end(t, from, to)` | end index of the line content starting at `from` (excludes `\n` or `\r\n`) |
| `line_next(t, end, to)` | advances past `\r\n` (+2) or `\n` (+1), else returns `end` |
| `line_count(t, from, to)` | number of lines in `t[from..to]` (0 for empty; trailing newline does not add an empty line) |
| `line_split_into(t, from, to, mut starts, mut ends)` | fills `(starts[i], ends[i])` for each line up to `min(starts.len, ends.len)` |

```arcp file=lines.arcp
use "library/lines.arcp";

fn main() {
  let mut doc = "one\ntwo|\nthree";
  doc[7] = 13;
  let mut s = [0u64; 4];
  let mut e = [0u64; 4];
  let n = line_split_into(doc, 0, doc.len, mut s, mut e);
  let mut k: u64 = 0;
  while k < n
    invariant k <= n and n <= s.len and n <= e.len
    invariant forall i in 0..n: s[i] <= e[i] and e[i] <= doc.len
    decreases n - k
  {
    print(doc[s[k]..e[k]]);
    k = k + 1;
  }
}
```

```text
one
two
three
```

Proven: all slice and array bounds, termination, no `\n` inside any returned line content, and exact terminator stepping in `line_next`.

## log: leveled logging and test-runner helpers

Writes leveled log lines into a byte buffer (for printing to error or standard output) and provides small test-runner helpers.

Levels: `LOG_DEBUG` (0), `LOG_INFO` (1), `LOG_WARN` (2), `LOG_ERROR` (3).

| Function | What it gives |
|---|---|
| `log_level_name(mut out, at, level)` | writes `DEBUG`, `INFO`, `WARN`, or `ERROR` |
| `log_line(mut out, at, min_level, level, msg, from, to)` | writes `[LEVEL] <msg>\n` if `level >= min_level`, else leaves `out` unchanged |
| `log_kv(mut out, at, min_level, level, msg, key, val)` | writes `[LEVEL] <msg> <key>=<val>\n` if `level >= min_level` |
| `check_equal_bytes(mut out, at, name, expected, exp_from, exp_to, got, got_from, got_to)` | appends `FAIL` line to `out` on mismatch, else returns `at` unchanged |
| `check_equal_i64(mut out, at, name, expected, got)` | appends `FAIL` line to `out` on mismatch, else returns `at` unchanged |
| `put_check_summary(mut out, at, total, failed)` | writes `<passed>/<total> passed, <failed> failed\n` into `out` |

```arcp file=log.arcp
use "library/log.arcp";

fn main() {
  let mut buf = [0u8; 128];
  let mut k: u64 = 0;
  k = log_line(mut buf, k, LOG_INFO, LOG_DEBUG, "skip", 0, 4);
  k = log_kv(mut buf, k, LOG_INFO, LOG_WARN, "retry", "n", 2);
  let k2 = check_equal_i64(mut buf, k, "sum", 5, 2 + 3);
  let bad: u64 = if k2 > k { 1 } else { 0 };
  k = put_check_summary(mut buf, k2, 1, bad);
  print(buf[0..k]);
}
```

```text
[WARN] retry n=2
1/1 passed, 0 failed

```

Proven: all buffer bounds, exact level names when room fits, filtering (`level < min_level` leaves `out` unchanged and returns `at`), exact byte equality semantics for `check_equal_bytes` and `check_equal_i64` (equal inputs leave `out` unchanged and return `at`), and `failed <= total` in `put_check_summary`.

## json: reading and writing JSON

`library/json.arcp` parses JSON (RFC 8259: objects, arrays, strings with escapes including `\uXXXX` and surrogate pairs, numbers, `true`, `false`, `null`, white space) into flat parallel arrays using an explicit stack instead of recursion.

| Constant | Meaning |
|---|---|
| `JSON_NULL`, `JSON_BOOL`, `JSON_NUMBER`, `JSON_STRING`, `JSON_ARRAY`, `JSON_OBJECT` | token kinds (`u8`: 0 to 5) |
| `JSON_OK`, `JSON_BAD`, `JSON_TOO_DEEP`, `JSON_TOO_MANY` | parse result codes (`u8`: 0 to 3) |
| `JSON_NO_PARENT` | `parent` of the root token (`18446744073709551615`) |

| Function | What it does |
|---|---|
| `json_parse(t, from, to, max_depth, mut kind, mut start, mut end, mut parent, mut children, mut stack, mut state)` | parses `t[from..to]` into flat token arrays; returns `JsonResult { count, err, pos }`. Each object's direct children are its key strings (`children[key] == 1`), and each key's value follows it immediately with `parent[val] == key` |
| `json_find_key(t, kind, start, end, parent, count, obj, key)` | finds `key` (after escapes) in object token `obj`; returns the index of its value token, or `count` when missing |
| `json_same_text(t, from, to, w)` | whether the quoted JSON string `t[from..to]` equals the UTF-8 bytes `w` after decoding escapes |
| `json_as_i64(t, from, to)` | reads a JSON number token as `JsonInt { val, ok }`; refuses floats, exponents, leading zeros, and numbers that do not fit in `i64` |
| `json_put_obj_start(mut out, at)`, `json_put_obj_end(mut out, at)` | writes `{` or `}`; requires `at + 1 <= out.len` |
| `json_put_arr_start(mut out, at)`, `json_put_arr_end(mut out, at)` | writes `[` or `]`; requires `at + 1 <= out.len` |
| `json_put_comma(mut out, at)`, `json_put_colon(mut out, at)` | writes `,` or `:`; requires `at + 1 <= out.len` |
| `json_put_null(mut out, at)` | writes `null`; requires `at + 4 <= out.len` |
| `json_put_bool(mut out, at, b)` | writes `true` or `false`; requires `at + 5 <= out.len` |
| `json_put_i64(mut out, at, x)` | writes an `i64` as a JSON integer; requires `at + 33 <= out.len` |
| `json_put_string(mut out, at, s)` | writes a quoted JSON string with escapes for `"`, `\`, and control bytes `< 32`; requires `at + 2 <= out.len and s.len <= (out.len - at - 2) / 6` |
| `json_put_string_part(mut out, at, s, from, to)` | the same for `s[from..to]` |

```arcp file=json.arcp
use "library/json.arcp";

fn main() {
  let doc = "{\"name\":\"caf\\u00e9\",\"age\":42}";
  let mut kind = [0u8; 16];
  let mut start = [0u64; 16];
  let mut end = [0u64; 16];
  let mut parent = [0u64; 16];
  let mut children = [0u64; 16];
  let mut stack = [0u64; 8];
  let mut state = [0u8; 8];
  let r = json_parse(doc, 0, doc.len, 8, mut kind, mut start, mut end, mut parent, mut children, mut stack, mut state);
  if r.err == JSON_OK and r.count > 0 {
    let name_i = json_find_key(doc, kind, start, end, parent, r.count, 0, "name");
    if name_i < r.count {
      print("name ", json_same_text(doc, start[name_i], end[name_i], "café"));
    }
    let age_i = json_find_key(doc, kind, start, end, parent, r.count, 0, "age");
    if age_i < r.count {
      let age = json_as_i64(doc, start[age_i], end[age_i]);
      print("age ", age.ok, " ", age.val);
    }
  }
  let mut out = [0u8; 128];
  let mut p: u64 = 0;
  p = json_put_obj_start(mut out, p);
  p = json_put_string(mut out, p, "ok");
  p = json_put_colon(mut out, p);
  p = json_put_bool(mut out, p, true);
  p = json_put_comma(mut out, p);
  p = json_put_string(mut out, p, "n");
  p = json_put_colon(mut out, p);
  p = json_put_i64(mut out, p, -7);
  p = json_put_obj_end(mut out, p);
  print(out[0..p]);
}
```

```text
name true
age true 42
{"ok":true,"n":-7}
```

**Proven:** every token lies inside `from..to`; a parent index is always smaller than its child's index (or `JSON_NO_PARENT` for the root); the nesting depth never goes above `max_depth`; writing never goes past `out.len`.

**Tested, not proven:** that every valid JSON input is accepted and every invalid one is refused (covered by `tests/library/json_cases.arcp`, 48 inputs).

## wrap: breaking a text into lines

| Function | What it does |
|---|---|
| `wrap_line(t, from, to, width)` | the next line of `t[from..to]`, as a `WrapLine { end, next }`: the line is `t[from..end]`, and the one behind it starts at `next` |
| `wrap_count(t, from, to, width)` | how many lines there will be |
| `wrap_trim(t, from, to)` | the end of the part without the spaces that stand there |
| `wrap_skip(t, from, to)` | the first place in the part that has no space, or `to` |

A line takes as many words as fit, has no spaces at its end, and ends early at a line break of the text. Only a word that is longer than the width alone is cut. The width counts bytes, so letters outside ASCII count for more than one, and a long word of them can be cut inside a letter.

```arcp file=wrap.arcp
use "library/wrap.arcp";

fn main() {
  let t = "Every line has as many words as fit.\nA line break stays.";
  let mut at: u64 = 0;
  while at < t.len
    decreases t.len - at
  {
    let line = wrap_line(t, at, t.len, 16);
    print("|", t[at..line.end]);
    at = line.next;
  }
}
```

```text
|Every line has
|as many words as
|fit.
|A line break
|stays.
```

**Proven**: all of this for `wrap_line`, and `arcproof contract` says that its contract allows exactly one answer. **Tested, not proven:** that `wrap_count` is the number of lines that the loop above gives.

## http: HTTP/1.1 heads and paths

`library/http.arcp` parses HTTP/1.1 request and response heads from bytes, writes heads into a byte array requiring room, and percent-decodes request target paths while refusing `..` traversal past the root.

| Constant | Meaning |
|---|---|
| `HTTP_OK`, `HTTP_NEED_MORE`, `HTTP_BAD`, `HTTP_TOO_LONG`, `HTTP_TOO_MANY_HEADERS`, `HTTP_BAD_LENGTH` | parse result codes (`u8`: 0 to 5) |

| Function | What it does |
|---|---|
| `http_parse_request(t, from, to, max_head, mut name_from, mut name_to, mut val_from, mut val_to)` | parses an HTTP/1.1 or HTTP/1.0 request head; returns `HttpRequest` with `method`, `target`, `version` ranges, `header_count`, `body_start`, `has_length`, `content_length`, and `keep_alive`. Refuses conflicting or overflowing `Content-Length` values |
| `http_parse_response(t, from, to, max_head, mut name_from, mut name_to, mut val_from, mut val_to)` | parses an HTTP/1.1 or HTTP/1.0 response head; returns `HttpResponse` with `status` (`100..999`), `reason` and `version` ranges, headers, `body_start`, `content_length`, and `keep_alive` |
| `http_find_header(t, name_from, name_to, count, name)` | finds the first header whose name matches `name` (case-insensitive ASCII); returns `count` when missing |
| `http_decode_path(src, from, to, mut out)` | percent-decodes `src[from..to]` (stopping at `?` if present) into `out`; returns `HttpDecode { len, ok, err_pos }`. Refuses invalid `%` escapes, NUL bytes, and `..` segments that leave the root |
| `http_put_request(mut out, at, method, target)` | writes `METHOD TARGET HTTP/1.1\r\n`; requires room for `method.len + target.len + 12` |
| `http_put_status(mut out, at, status, reason)` | writes `HTTP/1.1 <status> <reason>\r\n`; requires `100 <= status <= 999` and room for `15 + reason.len` |
| `http_put_header(mut out, at, name, value)` | writes `<name>: <value>\r\n`; requires room for `name.len + value.len + 4` |
| `http_put_content_length(mut out, at, len)` | writes `Content-Length: <len>\r\n`; requires room for `50` bytes |
| `http_put_crlf(mut out, at)` | writes `\r\n`; requires `at + 2 <= out.len` |

```arcp file=http.arcp
use "library/http.arcp";
use "library/write.arcp";

fn main() {
  let mut buf = [0u8; 256];
  let mut p: u64 = 0;
  p = http_put_request(mut buf, p, "GET", "/index.html");
  p = http_put_header(mut buf, p, "Host", "example.com");
  p = http_put_content_length(mut buf, p, 0);
  p = http_put_crlf(mut buf, p);

  let mut nf = [0u64; 8];
  let mut nt = [0u64; 8];
  let mut vf = [0u64; 8];
  let mut vt = [0u64; 8];
  let r = http_parse_request(buf, 0, p, 256, mut nf, mut nt, mut vf, mut vt);
  if r.err == HTTP_OK {
    print(buf[r.method_from..r.method_to], " ", buf[r.target_from..r.target_to], " keep=", r.keep_alive);
  }

  let mut out = [0u8; 64];
  let d = http_decode_path("/a%20b/../c", 0, 11, mut out);
  if d.ok { print(out[0..d.len]); }
}
```

```text
GET /index.html keep=true
/a b/../c
```

**Proven:** all returned byte ranges lie inside `from..to`; `header_count` never exceeds the caller's arrays; `body_start <= to`; writers never write past `out.len`; decoded paths never exceed `out.len`.

**Tested, not proven:** that every valid HTTP/1.1 head is accepted and every invalid one is refused (covered by `tests/library/http_cases.arcp`, 42 inputs).

## boxes: do they touch, and moving to a wall

Boxes for games and screens, in whole numbers. A box has the points from `x` on and before `x + width`, and from `y` on and before `y + height`; y grows downwards. So boxes side by side do not touch.

| Function | What it does |
|---|---|
| `box_touch(a, b)` | whether the boxes have a point in common |
| `box_common(a, b)` | `BoxCommon { any, box }`: the part that both have |
| `box_has(box, x, y)` | whether the point is in the box |
| `box_keep(box, area)` | the box, put back into the area over the shortest way |
| `box_slide_x(box, way, walls, count)` | `BoxSlide { way, wall }`: how far the box can go to the right (or to the left, when `way` is below 0), and the number of the wall that stopped it, or `count` |
| `box_slide_y(box, way, walls, count)` | the same down, or up |
| `box_fits(box)` | the limits: a place up to 1,000,000,000 from 0, and sizes from 1 to 1,000,000,000 |

**A box never goes through a wall, however fast it is.** `box_slide_x` promises for every single step on the way that the box is in no wall, and that it stopped only at the end of the way or right at a wall. It asks that the box starts in no wall. To move in both directions, slide in x, put the box there, and slide in y.

```arcp file=boxes.arcp
use "library/boxes.arcp";

fn main() {
  let walls = [Box { x: 100, y: 0, width: 1, height: 50 }, Box { x: 0, y: 40, width: 200, height: 10 }];
  let player = Box { x: 10, y: 10, width: 16, height: 16 };
  let s = box_slide_x(player, 5000, walls, 2);
  print("right ", s.way, ", wall ", s.wall);
  let d = box_slide_y(player, 9, walls, 2);
  print("down ", d.way, ", wall ", d.wall);
}
```

```text
right 74, wall 0
down 9, wall 2
```

## vector: growable list of numbers

A growable list of `u64` numbers stored in a fixed array `a` given by the caller, with active count `n` (`n <= a.len`). Active elements live in `a[0..n]`.

| Function | What it gives |
|---|---|
| `vec_is_empty(n)` | whether `n == 0` |
| `vec_is_full(a, n)` | whether `n == a.len`; requires `n <= a.len` |
| `vec_get(a, n, at)` | the element `a[at]`; requires `n <= a.len and at < n` |
| `vec_last(a, n)` | the last element `a[n - 1]`; requires `0 < n and n <= a.len` |
| `vec_set(mut a, n, at, x)` | replaces `a[at]` with `x`; all other elements stay unchanged |
| `vec_push(mut a, n, x)` | appends `x` at `a[n]` and returns `n + 1`; requires `n < a.len` |
| `vec_pop(a, n)` | removes the last element and returns `n - 1`; read it first with `vec_last` |
| `vec_insert(mut a, n, at, x)` | inserts `x` at `at`, shifting `a[at..n]` one place right, returns `n + 1` |
| `vec_remove(mut a, n, at)` | removes `a[at]`, shifting `a[at + 1..n]` one place left, returns `n - 1` |
| `vec_clear(n)` | returns `0` |
| `vec_find(a, n, x)` | first place with `x` in `a[0..n]`, or `n` when absent |
| `vec_contains(a, n, x)` | whether `x` appears in `a[0..n]` |

```arcp file=vector.arcp
use "library/vector.arcp";

fn main() {
  let mut a = [0u64; 6];
  let mut n: u64 = 0;
  n = vec_push(mut a, n, 20);
  n = vec_push(mut a, n, 40);
  n = vec_insert(mut a, n, 0, 10);
  n = vec_insert(mut a, n, 2, 30);
  vec_set(mut a, n, 1, 25);
  let f = vec_find(a, n, 30);
  let c = vec_contains(a, n, 99);
  print(n, " ", a[0], " ", a[1], " ", a[2], " ", a[3], " ", f, " ", c);
  n = vec_remove(mut a, n, 1);
  n = vec_pop(a, n);
  print(n, " ", vec_get(a, n, 0), " ", vec_last(a, n));
}
```

```text
4 10 25 30 40 2 false
2 10 30
```

Every function carries its full correctness contract and is proven.

## tiles: what can be reached on a map, and the shortest way

A map of tiles is one array of `bool`, row behind row: the tile in column x of row y is number `y * width + x`, and `true` is a tile that is open. A step goes left, right, up or down, from an open tile to an open one.

| Function | What it does |
|---|---|
| `tiles_distances(open, n, width, start, mut dist, mut q, mut at)` | `dist[p]` is the least number of steps from start to p, or `TILES_FAR` when there is no way. The result is how many tiles can be reached, with the start |
| `tiles_way(open, n, width, start, dist, p, mut way)` | a shortest way: `way[0]` is start, `way[r]` is p, and r, the result, is the number of steps. Needs `dist[p] != TILES_FAR` |
| `tiles_back(n, width, start, dist, p)` | only the next tile on the way from p back to start |

All arrays need n places; `q` and `at` are places to work in. **The first and the last row have to be closed**, and the prover asks for that. Close the first or the last column too: otherwise a step to the right of the last column comes out at the start of the next row, because that is the next number.

To fill an area, as with the paint bucket of a drawing program, ask for the distances and change every tile whose `dist` is not `TILES_FAR`. For many figures that walk to one goal, make the goal the start, and let each of them follow `tiles_back`.

```arcp file=tiles.arcp
use "library/tiles.arcp";

fn main() {
  let map = "#########..#...###...#.#########";
  let mut open = [false; 32];
  let mut p: u64 = 8;
  while p < 24
    invariant 8 <= p and p <= 24
    invariant forall v in 0..8: not open[v]
    invariant forall v in 24..32: not open[v]
    decreases 24 - p
  {
    open[p] = map[p] == 46;
    p += 1;
  }
  let mut dist = [0u64; 32];
  let mut q = [0u64; 32];
  let mut at = [0u64; 32];
  let mut way = [0u64; 32];
  if open[9] {
    let count = tiles_distances(open, 32, 8, 9, mut dist, mut q, mut at);
    print(count, " tiles");
    if dist[14] == TILES_FAR { print("no way to 14"); } else {
      let steps = tiles_way(open, 32, 8, 9, dist, 14, mut way);
      print(steps, " steps to 14, the first to ", way[1]);
    }
  }
}
```

```text
9 tiles
7 steps to 14, the first to 10
```

**Proven**: the distances are exact. The start has 0; next to a tile that can be reached, every open tile can be reached and is at most one step farther; and every other tile that can be reached has one next to it that is one step nearer. **Tested, not proven:** that it takes about n steps.

## builder: text builder

A text builder over a fixed byte array `buf` with current length `n` (`n <= buf.len`). Built on `write.arcp`: bytes already in `buf[0..n]` stay unchanged, and writing stops at `buf.len` when full.

| Function | What it gives |
|---|---|
| `bld_clear(n)` | returns `0` |
| `bld_is_empty(n)` | whether `n == 0` |
| `bld_is_full(buf, n)` | whether `n == buf.len`; requires `n <= buf.len` |
| `bld_add_byte(mut buf, n, c)` | appends byte `c` |
| `bld_add_repeat(mut buf, n, c, count)` | appends `count` copies of byte `c` |
| `bld_add_part(mut buf, n, t, from, to)` | appends `t[from..to]` |
| `bld_add_text(mut buf, n, w)` | appends all bytes of `w` |
| `bld_add_u64(mut buf, n, x)` / `bld_add_u64_and(mut buf, n, x, mut v)` | appends unsigned `x` in base 10 (`_and` proves exact digits via `v`) |
| `bld_add_i64(mut buf, n, x)` / `bld_add_i64_and(mut buf, n, x, mut v)` | appends signed `x` in base 10 (`_and` proves exact digits via `v`) |
| `bld_add_u64_zero(mut buf, n, x, least)` | appends unsigned `x` zero-padded to at least `least` digits (1..32) |
| `bld_add_u64_padded(mut buf, n, x, width, pad)` | appends unsigned `x` left-padded with `pad` to at least `width` bytes |
| `bld_add_i64_padded(mut buf, n, x, width, pad)` | appends signed `x` left-padded with `pad` to at least `width` bytes |

```arcp file=builder.arcp
use "library/builder.arcp";

fn main() {
  let mut buf = [0u8; 64];
  let mut n: u64 = 0;
  n = bld_add_text(mut buf, n, "n=");
  n = bld_add_u64(mut buf, n, 42);
  n = bld_add_text(mut buf, n, " s=");
  n = bld_add_i64(mut buf, n, -123);
  n = bld_add_text(mut buf, n, " z=");
  n = bld_add_u64_zero(mut buf, n, 7, 4);
  n = bld_add_text(mut buf, n, " p=");
  n = bld_add_u64_padded(mut buf, n, 9, 4, 95);
  n = bld_add_text(mut buf, n, " q=");
  n = bld_add_i64_padded(mut buf, n, -5, 4, 32);
  n = bld_add_byte(mut buf, n, 32);
  n = bld_add_repeat(mut buf, n, 42, 3);
  print(buf[0..n]);
}
```

```text
n=42 s=-123 z=0007 p=___9 q=  -5 ***
```

**Tested, not proven:** for `bld_add_u64_padded` and `bld_add_i64_padded`, the exact placement of pad bytes vs digit bytes is covered by `tests/library/bld_run.arcp`; the contracts prove the length bounds (`n <= new_n <= n + width + 32/33`, and `new_n >= n + width` when it fits), frame preservation, and allowed byte classes.

## segments: sides, crossings, places on the way, drawn lines

Points and lines in whole numbers, for games and drawings. No place may be more than `SEGMENT_MOST`, 500,000,000, from 0. y grows downwards.

| Function | What it does |
|---|---|
| `segments_meet(a, b, c, d)` | whether the lines from a to b and from c to d have a point in common, also one between whole numbers |
| `segment_side(a, b, p)` | 1 when p is to the right of the line from a to b (on a screen, looking from a to b), -1 to the left, 0 on it |
| `segment_has(a, b, p)` | whether p is on the line, from a to b |
| `segment_turn(a, b, p)` | twice the area of the triangle a, b, p, below 0 when p is to the left |
| `segment_at(a, b, step, count)` | the place after `step` of `count` equal steps from a to b, for one number: the nearest whole number |
| `segment_points(a, b, mut xs, mut ys)` | the points of a drawn line, with both ends. The result is how many there are |
| `segment_steps(a, b)` | one less than that |

`segment_at` is for everything that goes from one value to another in some time: a place, a colour, a volume. It never leaves the way from a to b, and after the last step it is exactly b.

```arcp file=segments.arcp
use "library/segments.arcp";

fn main() {
  let a = SegmentPoint { x: 0, y: 0 };
  let b = SegmentPoint { x: 6, y: 2 };
  print(segments_meet(a, b, SegmentPoint { x: 3, y: -1 }, SegmentPoint { x: 3, y: 5 }));
  print("half of the way from 10 to 25: ", segment_at(10, 25, 30, 60));
  let mut xs = [0i64; 8];
  let mut ys = [0i64; 8];
  let count = segment_points(a, b, mut xs, mut ys);
  let mut k: u64 = 0;
  while k < count
    decreases count - k
  {
    print(xs[k], " ", ys[k]);
    k += 1;
  }
}
```

```text
true
half of the way from 10 to 25: 18
0 0
1 0
2 1
3 1
4 1
5 2
6 2
```

**Proven**: `segment_at` is the nearest whole number (the higher one of two), stays between a and b, and is exact at both ends. A drawn line starts at a, ends at b, and goes from each point to one of the eight next to it. `segments_meet` is exactly the rule in its contract: an end of one line is on the other, or each line has its ends on both sides of the other. **Tested, not proven:** that this rule means a common point, and that every point of `segment_points` is the one from `segment_at`; both agree with a version in fractions for 20,000 pairs of lines.

## queue: ring buffer queue

A fixed-capacity ring buffer queue of `u64` values stored in `buf`, with front index `head` and active count `count` (`buf.len > 0 and head < buf.len and count <= buf.len`). Element `i` (`0 <= i < count`) lives at `(head + i) % buf.len`.

| Function | What it gives |
|---|---|
| `queue_slot(buf, head, offset)` | wraps `head + offset` into `0..buf.len` without overflow |
| `queue_is_empty(count)` | whether `count == 0` |
| `queue_is_full(buf, count)` | whether `count == buf.len` |
| `queue_at(buf, head, count, i)` | logical element `i` from the front (`0` is front) |
| `queue_peek(buf, head, count)` | front element `buf[head]`; requires `0 < count` |
| `queue_push(mut buf, head, count, x)` | appends `x` at the back, leaves other slots unchanged, returns `count + 1` |
| `queue_pop_head(buf, head, count)` | advances `head` modulo `buf.len`; read front first with `queue_peek` |
| `queue_pop_count(buf, head, count)` | returns `count - 1` |

```arcp file=queue.arcp
use "library/queue.arcp";

fn main() {
  let mut buf = [0u64; 4];
  let mut head: u64 = 0;
  let mut count: u64 = 0;
  count = queue_push(mut buf, head, count, 10);
  count = queue_push(mut buf, head, count, 20);
  let a = queue_peek(buf, head, count);
  head = queue_pop_head(buf, head, count);
  count = queue_pop_count(buf, head, count);
  print(a, " ", queue_peek(buf, head, count));
}
```

```text
10 20
```

Every function carries its full correctness contract and is proven.

## ranges: the least number of a part, while the numbers change

`ranges_least` tells **the least number in `a[start..end]` and the first place there that has it**, and `ranges_put` changes a number. With enough nodes both take about log2(n) steps, instead of a look at the whole part.

| Function | What it does |
|---|---|
| `ranges_start(a, n, mut from, mut to, mut low, mut at, mut leaf, m)` | builds the tree for `a[0..n]` |
| `ranges_least(a, n, from, to, low, at, m, start, end)` | `Least { value, place }` of `a[start..end]`. Needs `start < end` and `end <= n` |
| `ranges_put(mut a, n, from, to, mut low, mut at, leaf, m, place, value)` | puts `value` at `place` |
| `least_scan(a, start, end)` | the same as `ranges_least` without a tree: it looks at every number |

The five arrays belong to the caller: `leaf` needs n places, and the other four need m, the number of nodes. **The answer is right for any m from 2 on**, only slower with few nodes. `4 * n` nodes are enough for every n, and `2 * n` when n is a power of two.

Change the numbers only with `ranges_put`. After `a[4] = -8`, the tree is wrong, and the prover refuses the next question.

```arcp file=ranges.arcp
use "library/ranges.arcp";

fn main() {
  let mut a: [i64; 6] = [40, 20, 70, 20, 90, 60];
  let mut from = [0u64; 24];
  let mut to = [0u64; 24];
  let mut low = [0i64; 24];
  let mut at = [0u64; 24];
  let mut leaf = [0u64; 6];
  ranges_start(a, 6, mut from, mut to, mut low, mut at, mut leaf, 24);
  let r = ranges_least(a, 6, from, to, low, at, 24, 0, 6);
  print(r.value, " at ", r.place);
  ranges_put(mut a, 6, from, to, mut low, mut at, leaf, 24, 4, 10);
  let s = ranges_least(a, 6, from, to, low, at, 24, 2, 6);
  print(s.value, " at ", s.place);
}
```

```text
20 at 1
10 at 4
```

A loop that calls `ranges_put` repeats the four rules about `low` and `at` as invariants. `tests/library/ranges_run.arcp` shows it.

## spans: which spans contain a number or meet another one

Span i goes from `start[i]` up to, but not including, `end[i]`, for example a meeting, a part of a text or a range of addresses. The spans have to be in order of their starts; `sort_by_key_u64` of [sort_search](#sort_search-extra-sorting-and-searching-helpers) helps with that.

| Function | What it gives |
|---|---|
| `spans_start(end, n, mut jump, mut top)` | prepares `jump` and `top`, which the others need. Call it again when an end changes |
| `spans_at(start, end, n, jump, top, x, mut found)` | the spans that contain x, in `found[0..r]`, the last one first |
| `spans_meet(start, end, n, jump, top, x, y, mut found)` | the spans that start before y and end after x, so those that meet the span from x to y, the last one first |
| `spans_before(end, n, jump, top, k, x)` | the last span before span k that ends after x, or n. With it a program can go through them without `found` |

All arrays need n places. Two spans that only touch do not meet. The search jumps over spans that have ended, so it takes about log2(n) steps for each span that it finds.

```arcp file=spans.arcp
use "library/spans.arcp";

// Meetings: from, until (minutes after midnight), in order of from.
const START: [u64; 5] = [540, 555, 600, 660, 690];
const END: [u64; 5] = [720, 585, 630, 690, 750];

fn main() {
  let mut jump = [0u64; 5];
  let mut top = [0u64; 5];
  let mut found = [0u64; 5];
  spans_start(END, 5, mut jump, mut top);
  let r = spans_at(START, END, 5, jump, top, 690, mut found);
  print(r, " at 11:30");
  let s = spans_meet(START, END, 5, jump, top, 580, 610, mut found);
  let mut k: u64 = 0;
  while k < s
    invariant k <= s
    decreases s - k
  {
    print("meets meeting ", found[k]);
    k += 1;
  }
}
```

```text
2 at 11:30
meets meeting 2
meets meeting 1
meets meeting 0
```

**Proven**: every span in `found` is right, each stands there once, from the last to the first, and none is missing: no span in between, before or behind them would have been right.

**Not proven:** how many steps it takes.

## heap: binary min-heap priority queue

A binary min-heap storing `u64` keys with `u64` values in caller-supplied arrays `keys` and `vals`, with active count `n`.
Invariant: `n <= keys.len and n <= vals.len and forall i in 1..n: keys[(i - 1) / 2] <= keys[i]`.

| Function | What it gives |
|---|---|
| `heap_min_is_smallest(keys, n)` | proves `forall i in 0..n: keys[0] <= keys[i]` |
| `heap_is_empty(n)` | whether `n == 0` |
| `heap_is_full(keys, vals, n)` | whether `n == keys.len or n == vals.len` |
| `heap_peek_key(keys, n)` | returns `keys[0]`, proven `<=` every key in `keys[0..n]` |
| `heap_peek_val(keys, vals, n)` | returns `vals[0]` paired with the smallest key |
| `heap_push(mut keys, mut vals, n, key, val)` | inserts `(key, val)`, preserves the min-heap invariant, returns `n + 1` |
| `heap_pop(mut keys, mut vals, n)` | removes the smallest entry, preserves the min-heap invariant, returns `n - 1` |

```arcp file=heap.arcp
use "library/heap.arcp";

fn main() {
  let mut keys = [0u64; 4];
  let mut vals = [0u64; 4];
  let mut n: u64 = 0;
  n = heap_push(mut keys, mut vals, n, 30, 3);
  n = heap_push(mut keys, mut vals, n, 10, 1);
  n = heap_push(mut keys, mut vals, n, 20, 2);
  print(heap_peek_key(keys, n), ":", heap_peek_val(keys, vals, n));
  n = heap_pop(mut keys, mut vals, n);
  print(heap_peek_key(keys, n), ":", heap_peek_val(keys, vals, n));
}
```

```text
10:1
20:2
```

**Tested, not proven:** that `heap_push` and `heap_pop` keep exactly the same elements (the multiset). Proven: the order of the heap after every change, that `heap_pop` gives the smallest key, the count, and that nothing behind the count changes.

## table: open-addressing hash table

Text keys (`key[from..to]`) mapped to `u64` values in caller-owned arrays: `store: [u8]` for key bytes, `kstart: [u64]`, `klen: [u64]`, `vals: [u64]`, and `state: [u8]` (`SLOT_EMPTY = 0`, `SLOT_USED = 1`, `SLOT_DELETED = 2`). Uses a rolling hash modulo `1000000007` (no bit operations needed).

| Function | What it gives |
|---|---|
| `table_hash(t, from, to)` | hash of `t[from..to]` below `1000000007` |
| `table_probe(h, step, cap)` | `(h % cap + step) % cap` without overflow |
| `table_clear(mut state)` | marks all slots empty (`0`) |
| `table_count(state)` | number of used slots |
| `table_find(store, kstart, klen, state, key, from, to)` | `FindResult { slot, start }`; `slot < state.len` when found |
| `table_find_at(..., h)` / `table_find_and(..., start, asked_q, asked_idx, asked_s)` | lookup with explicit hash / probe start; `table_find_and` proves any reachable matching slot is found |
| `table_get_or(store, kstart, klen, vals, state, key, from, to, fallback)` | value for `key[from..to]`, or `fallback` |
| `table_put(mut store, store_used, mut kstart, mut klen, mut vals, mut state, key, from, to, val)` | `PutResult { slot, start, store_used, step, inserted }`; `slot == state.len` when full |
| `table_put_at(..., h)` / `table_put_from(..., start)` | insert/update with explicit hash / probe start; proves no `SLOT_EMPTY` precedes `res.step` |
| `table_remove(store, kstart, klen, mut state, key, from, to)` | marks found slot as `SLOT_DELETED`; returns `FindResult` |
| `table_grow(old_..., mut new_...)` | clears new table and copies all used entries; returns `GrowResult { copied, store_used, all_fit }` |

```arcp file=table_demo.arcp
use "library/table.arcp";

fn main() {
  let mut store = [0u8; 64];
  let mut kstart = [0u64; 8];
  let mut klen = [0u64; 8];
  let mut vals = [0u64; 8];
  let mut state = [0u8; 8];
  table_clear(mut state);
  let r1 = table_put(mut store, 0, mut kstart, mut klen, mut vals, mut state, "alpha", 0, 5, 10);
  let r2 = table_put(mut store, r1.store_used, mut kstart, mut klen, mut vals, mut state, "beta", 0, 4, 20);
  let v = table_get_or(store, kstart, klen, vals, state, "alpha", 0, 5, 0);
  print(table_count(state), " ", v, " ", r2.store_used);
}
```

```text
2 10 9
```

**Proven:** all array indices and key bounds; `table_find`, `table_put`, and `table_remove` guarantee that a found slot has `state[slot] == SLOT_USED` and its stored key bytes equal `key[from..to]`; `table_put` preserves `store[0..store_used]` and all other slots; `table_remove` modifies at most one slot from `SLOT_USED` to `SLOT_DELETED`; `table_count` counts used slots accurately. **Get-after-put** is proven via `table_put_from` and `table_find_and` using 1-variable linear probe-chain invariants (no `SLOT_EMPTY` precedes `res.step`): `tests/library/table_get_after_put.arcp` proves that calling `table_find_and` right after a successful `table_put_from` cannot return not-found.

## sort_search: extra sorting and searching helpers

Helpers for `u64` arrays complementing `sort_*.arcp` and `search.arcp`.

| Function | What it gives |
|---|---|
| `sort_by_key_u64(keys, mut sorted_keys, n, mut perm)` | copies `keys[0..n]` into `sorted_keys[0..n]`, sorts it, and writes the stable permutation in `perm[0..n]` (inverse in `perm[n..2*n]`) without modifying `keys` |
| `lower_bound_u64(a, n, x)` | first index `r` in sorted `a[0..n]` with `a[r] >= x`, or `n` |
| `upper_bound_u64(a, n, x)` | first index `r` in sorted `a[0..n]` with `a[r] > x`, or `n` |
| `unique_u64(mut a, n)` | removes consecutive duplicates from sorted `a[0..n]` in place; returns `new_n` with strictly increasing `a[0..new_n]` |
| `reverse_range_u64(mut a, from, to)` | reverses `a[from..to]` in place, leaving outside elements unchanged |
| `rotate_left_u64(mut a, n, mid)` | rotates `a[0..n]` left by `mid` places via three reversals |

```arcp file=sort_search.arcp
use "library/sort_search.arcp";

fn main() {
  let keys = [30u64, 10, 20, 10, 5];
  let mut sorted_keys = [0u64; 5];
  let mut perm = [0u64; 10];
  sort_by_key_u64(keys, mut sorted_keys, 5, mut perm);
  print(perm[0], " ", perm[1], " ", perm[2], " ", perm[3], " ", perm[4]);

  let mut u = [1u64, 1, 2, 2, 3, 5];
  let m = unique_u64(mut u, 6);
  print(m, " ", lower_bound_u64(u, m, 2), " ", upper_bound_u64(u, m, 2));

  let mut r = [1u64, 2, 3, 4, 5];
  rotate_left_u64(mut r, 5, 2);
  print(r[0], " ", r[1], " ", r[2], " ", r[3], " ", r[4]);
}
```

```text
4 1 3 2 0
4 1 2
3 4 5 1 2
```

Every function carries its full correctness contract and is proven.

## bitset: sets of small numbers

A set of numbers in `0..s.len` backed by a `[bool]` array: element `x` is in the set exactly when `s[x]` is `true`.

| Function | What it gives |
|---|---|
| `bitset_clear(mut s)` | removes every element |
| `bitset_add(mut s, x)` | adds `x`; all other elements stay unchanged |
| `bitset_remove(mut s, x)` | removes `x`; all other elements stay unchanged |
| `bitset_has(s, x)` | whether `x` is in `s` |
| `bitset_is_empty(s)` | whether no element is in `s` |
| `bitset_count(s)` | number of elements in `s` (`0..=s.len`, with exact empty/full proofs) |
| `bitset_union(mut out, a, b)` | writes `a[i] or b[i]` into `out[i]` |
| `bitset_intersect(mut out, a, b)` | writes `a[i] and b[i]` into `out[i]` |
| `bitset_diff(mut out, a, b)` | writes `a[i] and not b[i]` into `out[i]` |
| `bitset_is_subset(a, b)` | whether every element of `a` is in `b` |
| `bitset_equal(a, b)` | whether `a` and `b` hold the exact same elements |

```arcp file=bitset.arcp
use "library/bitset.arcp";

fn main() {
  let mut a = [false; 5];
  let mut b = [false; 5];
  let mut out = [false; 5];
  bitset_add(mut a, 0);
  bitset_add(mut a, 2);
  bitset_add(mut a, 4);
  bitset_add(mut b, 1);
  bitset_add(mut b, 2);
  bitset_union(mut out, a, b);
  print(bitset_count(a), " ", bitset_count(b), " ", bitset_count(out));
  bitset_intersect(mut out, a, b);
  print(bitset_count(out), " ", bitset_has(out, 2));
}
```

```text
3 2 4
1 true
```

**Tested, not proven:** the exact middle value of `bitset_count` (between `1` and `s.len - 1`) is tested by `tests/library/bitset_run.arcp`; bounds and the `0` / `s.len` cases are proven. All other functions carry their full exact contracts and are proven.

## adler: the Adler-32 checksum

The checksum at the end of zlib data (RFC 1950). **It finds damage by accident. It does not protect against anybody who changes the data on purpose.**

| Function | What it gives |
|---|---|
| `adler_add(x, t, from, to)` | the checksum x with the bytes `t[from..to]` added. Begin with `ADLER_START`. A long text can be given in pieces |
| `adler_step(x, c)` | the same for one byte |
| `adler_add_all(x, t, from, to, mut a, mut b)` | the same as `adler_add`, and in `a` and `b` the two sums before each byte and at the end. Both need `to - from + 1` places |
| `adler_fits(x)` | whether x can be a checksum. The others require it, so test a number from outside first |

```arcp file=adler.arcp
use "library/adler.arcp";

fn main() {
  let t = "Wikipedia";
  print(adler_add(ADLER_START, t, 0, t.len));
  let first = adler_add(ADLER_START, t, 0, 4);
  print(adler_add(first, t, 4, t.len));
}
```

```text
300286872
300286872
```

**Proven**: `adler_step` and `adler_add_all` follow the definition for every byte: a is the sum of the bytes modulo 65521, b the sum of the values of a. The result always fits in 32 bits.

**Tested, not proven:** that `adler_add` gives the same as `adler_add_all` for two bytes and more (for none and one it is proven).

## crc32: the CRC-32 check value

The check value of zip, gzip and PNG. **It finds damage by accident. It does not protect against anybody who changes the data on purpose.**

| Function | What it gives |
|---|---|
| `crc32_of(t, from, to)` | the CRC-32 of `t[from..to]` |
| `crc32_add(c, t, from, to)` | the running value `c` with the bytes `t[from..to]` added. Begin with `CRC32_START`; a long text can be given in pieces |
| `crc32_end(c)` | the last step, `bit_not(c)`: the check value |
| `crc32_byte(c, b)`, `crc32_bit(c)` | the same for one byte, and for one bit |

```arcp file=crc32.arcp
use "library/crc32.arcp";

fn main() {
  let t = "123456789";
  print(crc32_of(t, 0, t.len));
  let first = crc32_add(CRC32_START, t, 0, 4);
  print(crc32_end(crc32_add(first, t, 4, t.len)));
}
```

```text
3421780262
3421780262
```

**Proven:** everything about indexes and sizes, what `crc32_bit` does, and that no bytes change nothing (`crc32_of` of nothing is 0).
**Tested, not proven:** the value for one byte and more. What the prover knows of `bit_xor` is not enough to follow the eight steps of a byte
(SPEC.md, operations on bits). The answers of `tests/library/crc32_run.arcp` were computed with a program of our own and compared with zlib.

## hash: FNV-1a and a mix of 64 bits

Hash values for tables. **They do not protect against anybody who chooses the data on purpose.**

| Function | What it gives |
|---|---|
| `fnv32_add(h, t, from, to)` | FNV-1a with 32 bits: `h` with the bytes `t[from..to]` added. Begin with `FNV32_START` |
| `fnv64_add(h, t, from, to)` | the same with 64 bits. Begin with `FNV64_START` |
| `fnv32_byte(h, b)`, `fnv64_byte(h, b)` | the same for one byte `b`, given as a number below 256 |
| `mix64(z)` | the last step of splitmix64: numbers near each other give values far apart. 0 gives 0 |
| `add64(a, b)`, `mul64(a, m_high, m_low)` | `a + b` and `a * (m_high * 2^32 + m_low)`, both modulo 2^64 |

```arcp file=hash.arcp
use "library/hash.arcp";

fn main() {
  let t = "abc";
  print(fnv32_add(FNV32_START, t, 0, t.len), " ", fnv64_add(FNV64_START, t, 0, t.len));
  print(mix64(1));
}
```

```text
440920331 16654208175385433931
6238072747940578789
```

**Proven:** everything about indexes and sizes, the exact value of `add64`, `mul64_435` and `fnv32_byte`, and that no bytes change nothing.
**Tested, not proven:** the values of `fnv64_byte`, `mul64`, `mix64`, and of `fnv32_add` and `fnv64_add` for one byte and more
(`tests/library/hash_run.arcp`, with answers computed in two ways: with exact numbers and with machine words that go round).

## hex: hexadecimal (RFC 4648)

Lowercase and uppercase hexadecimal encoding and decoding (RFC 4648 §8). A part of a text or byte array is `t, from, to` with `from <= to <= t.len`.

`struct HexResult { len: u64, err: u64, ok: bool }`.

| Function | What it gives |
|---|---|
| `hex_is_digit(c)` | whether `c` is an ASCII hex digit (`0-9`, `A-F`, `a-f`) |
| `hex_nibble_lower(n)`, `hex_nibble_upper(n)` | lowercase or uppercase hex digit for `n < 16` |
| `hex_nibble_val(c)` | numeric value (0..15) of a hex digit `c` |
| `hex_encode(data, from, to, mut out, at, upper)` | encodes `data[from..to]` into `out[at..]` and returns `at + 2 * (to - from)` |
| `hex_encode_lower(...)`, `hex_encode_upper(...)` | convenience wrappers for lowercase and uppercase encoding |
| `hex_decode(t, from, to, mut out, at)` | decodes upper/lower/mixed hex into `out[at..]`; on error returns `ok = false` and `err` at the bad byte (or `to` for odd length) |

```arcp file=hex.arcp
use "library/hex.arcp";

fn main() {
  let msg = "foobar";
  let mut enc = [0u8; 16];
  let end = hex_encode_lower(msg, 0, msg.len, mut enc, 0);
  let mut dec = [0u8; 8];
  let r = hex_decode(enc, 0, end, mut dec, 0);
  print(enc[0..end], " ", r.ok, " ", dec[0..r.len]);
}
```

```text
666f6f626172 true foobar
```

All contracts are fully proven (zero proof debt): exact output nibbles, exact decoded nibbles, exact error position, and the round trip `hex_decode(hex_encode(x)) == x` (`tests/library/hex_roundtrip_proof.arcp`).

## base64: Base64 (RFC 4648)

Standard (`+/`) and URL-safe (`-_`) Base64 encoding and decoding, with or without `=` padding. Non-zero trailing pad bits are rejected.

`struct Base64Result { len: u64, err: u64, ok: bool }`.

| Function | What it gives |
|---|---|
| `b64_char(v, url)` | Base64 character for 6-bit value `v < 64` |
| `b64_is_char(c, url)` | whether `c` is a valid Base64 data character (excluding `=`) |
| `b64_val(c, url)` | 6-bit value (0..63) of a valid Base64 data character `c` |
| `b64_encoded_len(n, pad)` | exact encoded length for `n` input bytes |
| `b64_decoded_len(n)` | upper bound on decoded length for `n` encoded characters |
| `b64_encode(data, from, to, mut out, at, url, pad)` | encodes `data[from..to]` into `out[at..]` and returns `at + b64_encoded_len(to - from, pad)` |
| `b64_decode(t, from, to, mut out, at, url, pad)` | decodes `t[from..to]` into `out[at..]`; on error returns `ok = false` and `err` at the bad byte or length mismatch |

```arcp file=base64.arcp
use "library/base64.arcp";

fn main() {
  let msg = "foobar";
  let mut enc = [0u8; 16];
  let end = b64_encode(msg, 0, msg.len, mut enc, 0, false, true);
  let mut dec = [0u8; 16];
  let r = b64_decode(enc, 0, end, mut dec, 0, false, true);
  print(enc[0..end], " ", r.ok, " ", dec[0..r.len]);
}
```

```text
Zm9vYmFy true foobar
```

**Proven:** exact output length, alphabet validity for all full groups and remainder, padding bytes, frame preservation, all array/overflow safety.

**Tested, not proven:** the full round-trip `b64_decode(b64_encode(x)) == x` and exact byte values of `b64_decode` (AP0206: `if`/`else` and function calls cannot stand inside `forall` in contracts; covered by `tests/library/base64_roundtrip_bytes.arcp` across lengths 0..64 and all 4 modes with 0 mismatches, and `tests/library/base64_run_vectors.arcp`).

## utf8: UTF-8 (RFC 3629)

Validation, single-code-point decoding and encoding, and counting for UTF-8 (no overlong encodings, no UTF-16 surrogates U+D800..U+DFFF, maximum U+10FFFF). A part of a text is `t, from, to` with `from <= to <= t.len`.

`struct Utf8Decoded { code: u32, len: u64 }` with `len <= 4`, `len == 0 implies code == 0`, and `len > 0 implies utf8_is_scalar(code)`.

| Function | What it gives |
|---|---|
| `utf8_is_cont(b)` | whether `b` is a continuation byte (128..191) |
| `utf8_is_scalar(cp)` | whether `cp` is a valid Unicode scalar value (0..55295 or 57344..1114111) |
| `utf8_len_of(cp)` | how many UTF-8 bytes encode `cp` (1..4) |
| `utf8_step_len(t, at, to)` | length (1..4) of the valid UTF-8 sequence starting at `at`, or `0` when invalid |
| `utf8_decode(t, at, to)` | decodes one code point at `at`; returns `Utf8Decoded { code: 0, len: 0 }` when invalid or `at == to` |
| `utf8_encode(mut out, at, cp)` | writes the exact RFC 3629 bytes for `cp` at `at` and returns `at + utf8_len_of(cp)`; requires `utf8_is_scalar(cp)` and room |
| `utf8_find_invalid(t, from, to)` | byte index of the first invalid sequence in `t[from..to]`, or `to` when valid |
| `utf8_validate_table(t, from, to, mut pos)` | validates `t[from..to]` and writes every code point boundary into `pos[0..count + 1]`; returns the exact code point count `count` |
| `utf8_validate_and(t, from, to, mut step)` | validates `t[from..to]` and writes each code point's length (1..4) into `step[i - from]`; returns the first invalid index or `to` |
| `utf8_validate(t, from, to)` | whether `t[from..to]` is valid UTF-8 |
| `utf8_count(t, from, to)` | number of valid code points from `from` up to the first invalid byte (or `to`) |

```arcp file=utf8.arcp
use "library/utf8.arcp";

fn main() {
  let mut buf = [0u8; 10];
  let mut end = utf8_encode(mut buf, 0, 65);      // U+0041 'A'
  end = utf8_encode(mut buf, end, 233);           // U+00E9
  end = utf8_encode(mut buf, end, 8364);          // U+20AC
  end = utf8_encode(mut buf, end, 128512);        // U+1F600
  print(utf8_validate(buf, 0, end), " ", utf8_count(buf, 0, end));
  let d = utf8_decode(buf, 6, end);
  print(d.code, " ", d.len);
}
```

```text
true 4
128512 4
```

**Proven:** `utf8_encode` followed by `utf8_decode` returns the original `cp` and `utf8_len_of(cp)` (`tests/library/utf8_roundtrip_proof.arcp`); `utf8_decode` matches exact RFC 3629 byte formulas and rejects overlongs, surrogates, and code points above U+10FFFF; `utf8_validate_table` proves via a two-variable `forall` that every step `pos[i]..pos[i + 1]` decodes cleanly under RFC 3629 and gives the exact code point count `count`; `utf8_validate_and` proves every position marked `step[i - from] in 1..4` decodes cleanly; all indices and arithmetic are safe.

**Tested, not proven:** `utf8_validate` and `utf8_find_invalid` only prove that the first step at `from` is valid (when `err > from`) and that `err` is invalid (when `err < to`), not that every intermediate step in `from..err` decodes; `utf8_count` only bounds `count <= to - from` rather than proving it equals the exact number of step starts. Covered by `tests/library/utf8_run_vectors.arcp`, `tests/library/utf8_invalid_cases.arcp`, and `tests/library/utf8_run_roundtrip_all.arcp`.

## path: file paths

Paths are parts of byte arrays `(p, from, to)` with `/` (47) as the separator and `.` (46) for dots.

| Function | What it gives |
|---|---|
| `is_slash(c)` | whether byte `c` is `/` (47) |
| `path_is_abs(p, from, to)` | whether `p[from..to]` starts with `/` |
| `path_base_start(p, from, to)` | start index of the base name (trailing slashes ignored) |
| `path_base_end(p, from, to)` | end index of the base name (`/` for all-slash paths, empty for `""`) |
| `path_dir_end(p, from, to)` | end index of the folder part `p[from..d_end]` (trailing slashes stripped; `/` kept for root) |
| `path_ext_in_base(p, b_from, b_to)` | start index of the extension inside a base name (including `.`; leading dot ignored) |
| `path_ext_start(p, from, to)` | start index of the extension in `p[from..to]` (ends at `path_base_end`) |
| `path_join(mut out, a, a_from, a_to, b, b_from, b_to)` | joins `a` and `b` into `out`; absolute `b` replaces `a`; saturates at `out.len` |
| `is_normalized(p, from, to)` | whether `p[from..to]` has no `//`, no trailing `/` (except `/`), no `.` part, and no `..` part |
| `path_normalize(mut out, p, from, to)` | normalises `p[from..to]` into `out`: collapses `//`, drops `.`, resolves `..` without going above root, drops trailing `/` |

```arcp file=path.arcp
use "library/path.arcp";

fn main() {
  let mut out = [0u8; 64];
  let n = path_normalize(mut out, "/a/./b/../c//d/", 0, 15);
  let bs = path_base_start(out, 0, n);
  let be = path_base_end(out, 0, n);
  let d = path_dir_end(out, 0, n);
  let mut joined = [0u8; 64];
  let j = path_join(mut joined, out, 0, n, "file.txt", 0, 8);
  let es = path_ext_start(joined, 0, j);
  if bs <= be and be <= n and es <= j {
    print(out[0..n], " dir=", out[0..d], " base=", out[bs..be], " join=", joined[0..j], " ext=", joined[es..j]);
  }
}
```

```text
/a/c/d dir=/a/c base=d join=/a/c/d/file.txt ext=.txt
```

Proven: `path_normalize` always produces output with no `//`, no trailing `/` (except `/`), no `.` segment, no `..` segment, preserves absolute vs relative, has length `<= to - from`, and is proven idempotent (if the input is already normalized, the exact same bytes and length are returned). `path_join` proves exact output bytes for all five cases when `out` has room. `path_dir_end`, `path_base_start`, `path_base_end`, and `path_ext_start` prove all index bounds and delimiter properties.

## search_text: fast text search (Boyer-Moore-Horspool)

Finds a byte pattern inside a text slice using Boyer-Moore-Horspool.

| Function | What it gives |
|---|---|
| `search_text(t, from, to, pat)` | first place in `t[from..to]` where `pat` stands, or `to` |
| `search_text_part(t, from, to, pat, p_from, p_to)` | same, for a slice `pat[p_from..p_to]` |
| `bmh_build_skip(pat, p_from, p_to, mut skip)` | builds the 256-entry Boyer-Moore-Horspool shift table for non-empty `pat[p_from..p_to]` |
| `bmh_find_skip(t, from, to, pat, p_from, p_to, skip)` | searches using a prebuilt `skip` table |
| `bmh_find_skip_and(t, from, to, pat, p_from, p_to, skip, asked)` | same, proving no match at any caller-chosen `asked < r` |
| `bmh_find_part_and(t, from, to, pat, p_from, p_to, asked)` | builds `skip` and searches, proving no match at `asked < r` |
| `bmh_find_and(t, from, to, pat, asked)` | searches for `pat`, proving no match at `asked < r` |
| `bmh_count(t, from, to, pat)` | counts non-overlapping occurrences of non-empty `pat` in `t[from..to]` |

```arcp file=search_text.arcp
use "library/search_text.arcp";

fn main() {
  let hay = "GCATCGCAGAGAGTATACAGTACG";
  let r = search_text(hay, 0, hay.len, "GCAGAGAG");
  print(r);
  print(bmh_count("abababa", 0, 7, "ab"));
}
```

```text
5
3
```

**Proven:** the shift-table soundness property (`1 <= skip[c] <= m` and no earlier byte in `pat[m - skip[c] .. m - 1]` equals `c`); that a returned index `< to` is a match; and (in `bmh_find_and`, `bmh_find_part_and`, `bmh_find_skip_and`) that no earlier index `asked` matches.

## regex: Thompson NFA regular expressions

Compiles a regular expression into a Thompson NFA in caller-provided parallel arrays (no recursion: explicit stacks) and matches in strictly linear time `O((to - from) * nfa_len)` with no exponential backtracking.

Supported syntax: literals, escapes (`\.`, `\*`, `\+`, `\?`, `\|`, `\(`, `\)`, `\[`, `\]`, `\^`, `\$`, `\\`, `\n`, `\r`, `\t`, `\d`, `\w`, `\s`, `\D`, `\W`, `\S`), dot (`.`, any byte except `\n`), character classes (`[...]`, `[^...]`, ranges `a-z`), quantifiers (`*`, `+`, `?`), alternation (`|`), groups (`(...)`), and anchors (`^` start of slice, `$` end of slice).

| Function | What it gives |
|---|---|
| `regex_compile(pat, from, to, mut kind, mut ch, mut out1, mut out2, mut cls_start, mut cls_end, mut cls_neg, mut rng_lo, mut rng_hi)` | compiles `pat[from..to]` into parallel NFA arrays; returns `RegexProg { ok, err, err_pos, start, match_state, nfa_len, rng_len }` |
| `regex_match_full(..., t, from, to)` | whether the whole slice `t[from..to]` matches (`nfa_len <= 256`) |
| `regex_match_prefix(..., t, from, to)` | longest match starting at `from` within `t[from..to]` (`RegexMatch`) |
| `regex_find(..., t, from, to)` | leftmost-longest match anywhere in `t[from..to]` (`RegexMatch`) |
| `re_class_matches(c, start, end, neg, rng_lo, rng_hi)` | whether byte `c` matches a range-list character class |

```arcp file=regex.arcp
use "library/regex.arcp";

fn main() {
  let mut kind = [0u8; 64];
  let mut ch = [0u8; 64];
  let mut out1 = [0u64; 64];
  let mut out2 = [0u64; 64];
  let mut cs = [0u64; 64];
  let mut ce = [0u64; 64];
  let mut cn = [false; 64];
  let mut rlo = [0u8; 64];
  let mut rhi = [0u8; 64];
  let prog = regex_compile("[a-z]+", 0, 6, mut kind, mut ch, mut out1, mut out2, mut cs, mut ce, mut cn, mut rlo, mut rhi);
  if prog.ok {
    let m = regex_find(kind, ch, out1, out2, cs, ce, cn, rlo, rhi, prog.start, prog.match_state, prog.nfa_len, prog.rng_len, "123abc456", 0, 9);
    if m.found { print(m.start, " ", m.end); }
  }
}
```

```text
3 6
```

**Proven:** all compiled state indices, edge targets (`RE_NONE` or `< nfa_len`), node kinds (`kind <= RE_MATCH`), unique accepting state (`kind[i] == RE_MATCH` iff `i == match_state`, `out1[match_state] == RE_NONE`, `out2[i] == RE_NONE` for non-`RE_SPLIT` nodes), class ranges (`lo <= hi`, `cls_start <= cls_end <= rng_len`), and stack bounds; termination of compile and match; `seen` monotonicity and reachability soundness for `eps_stk`, `out_list` (via two-variable `forall`), and `hit_match` (`seen[match_state] == gen`); exact single-character class/step semantics; returned match spans satisfy `from <= start <= end <= to`.

**Tested, not proven:** full equivalence between the regex grammar, the compiled Thompson NFA, and reported matches including leftmost-longest semantics (covered by `tests/library/regex_run.arcp`).

## dns: DNS messages

`library/dns.arcp` encodes and decodes DNS messages (RFC 1035 / RFC 3596): the 12-byte header and flag fields, questions, and `A`, `AAAA`, `CNAME`, `MX`, and `TXT` resource records. Compressed names are decoded with backward-only pointers and a proven bound on pointer jumps (`max_jumps <= DNS_MAX_JUMPS`).

| Constant | Meaning |
|---|---|
| `DNS_OK`, `DNS_TOO_SHORT`, `DNS_BAD_NAME`, `DNS_TOO_MANY_JUMPS`, `DNS_BAD_RDATA`, `DNS_BUFFER_FULL`, `DNS_TOO_MANY_RECORDS` | result codes (`u8`: 0 to 6) |
| `DNS_TYPE_A`, `DNS_TYPE_NS`, `DNS_TYPE_CNAME`, `DNS_TYPE_MX`, `DNS_TYPE_TXT`, `DNS_TYPE_AAAA` | record types (`u16`) |
| `DNS_CLASS_IN` | Internet class (`1`) |
| `DNS_HEADER_LEN`, `DNS_MAX_LABEL`, `DNS_MAX_NAME`, `DNS_MAX_JUMPS` | RFC limits (`12`, `63`, `255`, `16`) |

| Function | What it does |
|---|---|
| `dns_get_u16(buf, pos)`, `dns_put_u16(mut out, at, v)` | big-endian `u16` decode and encode |
| `dns_get_u32(buf, pos)`, `dns_put_u32(mut out, at, v)` | big-endian `u32` decode and encode |
| `dns_make_flags(qr, opcode, aa, tc, rd, ra, rcode)` | packs DNS header flags (`opcode <= 15`, `rcode <= 15`) |
| `dns_flag_qr(f)`, `dns_flag_opcode(f)`, `dns_flag_aa(f)`, `dns_flag_tc(f)`, `dns_flag_rd(f)`, `dns_flag_ra(f)`, `dns_flag_rcode(f)` | extracts header flag fields |
| `dns_put_header(mut out, at, h)`, `dns_get_header(msg, from, to)` | writes/reads the 12-byte DNS header |
| `dns_put_name(mut out, at, name, from, to)` | encodes a dotted ASCII domain name into wire labels |
| `dns_skip_name(msg, msg_from, msg_to, start, max_jumps)` | skips and validates a possibly compressed wire name |
| `dns_decode_name(msg, msg_from, msg_to, start, max_jumps, mut out, out_at)` | decodes a possibly compressed wire name to dotted ASCII |
| `dns_put_question(...)`, `dns_parse_question(...)` | writes/reads a DNS question section entry |
| `dns_parse_rr(msg, msg_from, msg_to, pos, max_jumps)` | parses and validates a resource record (`A`, `AAAA`, `CNAME`, `NS`, `MX`, `TXT`) |
| `dns_rr_mx_pref(msg, rdata_from, rdata_to)` | reads the 16-bit preference from a validated `MX` record |
| `dns_put_rr_a(...)`, `dns_put_rr_aaaa(...)`, `dns_put_rr_cname(...)`, `dns_put_rr_mx(...)`, `dns_put_rr_txt(...)` | writes `IN`-class answer records |
| `dns_parse_message(msg, msg_from, msg_to, max_jumps, ...)` | parses header, questions, and answers into caller arrays |

```arcp file=dns.arcp
use "library/dns.arcp";

fn main() {
  let mut buf = [0u8; 128];
  let flags = dns_make_flags(false, 0, false, false, true, false, 0);
  let h = DnsHeader { id: 1, flags: flags, qdcount: 1, ancount: 0, nscount: 0, arcount: 0 };
  let p = dns_put_header(mut buf, 0, h);
  let q = dns_put_question(mut buf, p, "example.com", 0, 11, DNS_TYPE_A, DNS_CLASS_IN);
  if q.err == DNS_OK {
    let h2 = dns_get_header(buf, 0, q.next_pos);
    print(h2.id, " ", h2.qdcount);
  }
}
```

```text
1 1
```

**Proven:** big-endian `u16`/`u32`, flag packing, and header encode/decode round trips; all returned offsets lie inside `msg_from..msg_to`; compression pointer jump count stays `<= max_jumps` with backward-only pointers; writers never write past `out.len`.

**Tested, not proven:** full RFC 1035 wire acceptance/rejection and multi-record encode/decode round trips (covered by `tests/library/dns_cases.arcp`).

## websocket: WebSocket frames

`library/websocket.arcp` encodes and decodes RFC 6455 WebSocket frames with 7-bit, 16-bit, and 64-bit payload lengths, 4-byte XOR masking (in pure arithmetic), and control frames (`ping`, `pong`, `close`).

| Constant | Meaning |
|---|---|
| `WS_OK`, `WS_NEED_MORE`, `WS_BAD_FRAME`, `WS_BUFFER_FULL` | result codes (`u8`: 0 to 3) |
| `WS_OP_CONT`, `WS_OP_TEXT`, `WS_OP_BINARY`, `WS_OP_CLOSE`, `WS_OP_PING`, `WS_OP_PONG` | frame opcodes (`0, 1, 2, 8, 9, 10`) |

| Function | What it does |
|---|---|
| `ws_xor_u8(a, b)` | XOR of two bytes (exact bit formula in `ensures`) |
| `ws_mask_bytes(mut buf, from, to, k0, k1, k2, k3)` | masks or unmasks `buf[from..to]` in place with a 4-byte key |
| `ws_header_size(payload_len, masked)` | returns the exact header size (2 to 14 bytes) |
| `ws_put_frame(mut out, at, fin, opcode, masked, k0, k1, k2, k3, payload, p_from, p_to)` | encodes one RFC 6455 frame with 7/16/64-bit length |
| `ws_parse_frame(buf, from, to)` | parses one frame from `buf[from..to]`, validating RSV, opcode, control frame rules, and minimal length encoding |
| `ws_put_ping(...)`, `ws_put_pong(...)`, `ws_put_close(...)` | convenience writers for control frames (`<= 125` bytes; close reason `<= 123` bytes) |

```arcp file=websocket.arcp
use "library/websocket.arcp";

fn main() {
  let mut buf = [0u8; 64];
  let w = ws_put_frame(mut buf, 0, true, WS_OP_TEXT, true, 55, 250, 33, 61, "Hello", 0, 5);
  let f = ws_parse_frame(buf, 0, w.end);
  if f.err == WS_OK {
    ws_mask_bytes(mut buf, f.payload_from, f.payload_to, f.mask_key0, f.mask_key1, f.mask_key2, f.mask_key3);
    print(buf[f.payload_from..f.payload_to]);
  }
}
```

```text
Hello
```

**Proven:** exact byte-level XOR formula; exact header sizing for 7/16/64-bit lengths; all returned frame and payload bounds lie inside `from..to`; control frames enforce `FIN = 1` and length `<= 125`; writers never write past `out.len`.

**Tested, not proven:** full RFC 6455 frame encode/decode/mask round trips across all length modes (covered by `tests/library/ws_cases.arcp`).

## form: urlencoded and multipart form data

`library/form.arcp` parses `application/x-www-form-urlencoded` fields (with `+` and `%XX` decoding) and `multipart/form-data` bodies (RFC 7578) as byte ranges inside the input buffer.

| Constant | Meaning |
|---|---|
| `FORM_OK`, `FORM_BAD`, `FORM_TOO_MANY`, `FORM_BUFFER_FULL` | result codes (`u8`: 0 to 3) |

| Function | What it does |
|---|---|
| `form_parse_urlencoded(t, from, to, mut key_from, mut key_to, mut val_from, mut val_to)` | splits `&`-separated `key=value` pairs as byte ranges |
| `form_decode_value(src, from, to, mut out)` | decodes `+` to space and `%XX` escapes into `out`, refusing invalid escapes |
| `form_find_field(t, key_from, key_to, count, name)` | finds the first field whose raw key equals `name`, or returns `count` |
| `form_get_param(t, from, to, param)` | extracts a semicolon-separated parameter value (case-insensitive name, optional quotes) |
| `form_get_boundary(ct, from, to)` | extracts the `boundary` parameter from a `Content-Type` header value |
| `form_parse_multipart(t, from, to, boundary, b_from, b_to, mut hdr_from, mut hdr_to, mut body_from, mut body_to)` | splits a multipart body on `--<boundary>` into header and body byte ranges (CRLF or LF) |

```arcp file=form.arcp
use "library/form.arcp";

fn main() {
  let q = "user=alice+smith&role=admin";
  let mut kf = [0u64; 4];
  let mut kt = [0u64; 4];
  let mut vf = [0u64; 4];
  let mut vt = [0u64; 4];
  let r = form_parse_urlencoded(q, 0, q.len, mut kf, mut kt, mut vf, mut vt);
  if r.err == FORM_OK and r.count > 0 {
    let mut out = [0u8; 32];
    let d = form_decode_value(q, vf[0], vt[0], mut out);
    if d.ok { print(q[kf[0]..kt[0]], "=", out[0..d.len]); }
  }
}
```

```text
user=alice smith
```

**Proven:** all returned byte ranges lie inside `from..to`; counts never exceed caller array lengths; `hdr_from[i] <= hdr_to[i] <= body_from[i] <= body_to[i]`; decoded values never exceed `out.len`.

**Tested, not proven:** full acceptance/rejection of arbitrary urlencoded and multipart inputs (covered by `tests/library/form_cases.arcp`).

## html: escaping HTML text and attributes

`library/html.arcp` escapes all five HTML-significant ASCII bytes (`&` to `&amp;`, `<` to `&lt;`, `>` to `&gt;`, `"` to `&quot;`, `'` to `&#39;`), checks whether a byte slice is already escaped, computes exact escaped lengths, and decodes those five entities back.

| Constant | Meaning |
|---|---|
| `HTML_AMP`, `HTML_LT`, `HTML_GT`, `HTML_QUOT`, `HTML_APOS` | byte values of `&`, `<`, `>`, `"`, `'` (`u8`: 38, 60, 62, 34, 39) |

| Function | What it does |
|---|---|
| `html_is_special(c)` | whether `c` is `&`, `<`, `>`, `"`, or `'` |
| `html_escaped_len_byte(c)` | exact escaped byte count for one byte (`1`, `4`, `5`, or `6`) |
| `html_entity_at(out, i, end)` | whether `out[i..end]` starts with `&amp;`, `&lt;`, `&gt;`, `&quot;`, or `&#39;` |
| `html_entity_len_at(src, i, to)` | length of the escaped entity starting at `i` (`4`, `5`, or `6`), or `0` |
| `html_escaped_len_part(src, from, to, max_len)` | computes exact escaped byte length of `src[from..to]`; returns `HtmlLen { len, ok }` (`ok == false` if it would exceed `max_len`) |
| `html_escape_byte(mut out, at, c)` | writes the escaped form of `c`; requires `at + html_escaped_len_byte(c) <= out.len` |
| `html_escape_part(mut out, at, src, from, to)` | escapes `src[from..to]` into `out[at..]`; returns `HtmlEscape { end, read, ok }`. Never writes a partial entity if `out` fills up |
| `html_escape(mut out, at, src)` | escapes all of `src` into `out[at..]` |
| `html_escape_text_part`, `html_escape_text` | escaping for HTML text content (escapes all five bytes) |
| `html_escape_attr_part`, `html_escape_attr` | escaping for HTML attribute values (escapes all five bytes) |
| `html_escape_must(mut out, at, src, from, to)` | escapes `src[from..to]` and returns `end`; requires `to - from <= (out.len - at) / 6` |
| `html_is_escaped(s, from, to)` | whether `s[from..to]` has no raw `<`, `>`, `"`, `'`, and every `&` starts one of the five valid entities |
| `html_unescape_part(mut out, at, src, from, to)` | decodes the five entities in `src[from..to]`; copies all other bytes (including unrecognized `&`) verbatim |
| `html_unescape(mut out, at, src)` | decodes the five entities in all of `src` |

**Proven:** in every escaped output slice `out[at..end]`, no raw `<`, `>`, `"`, or `'` appears, and every `&` starts one of the five valid entities inside `at..end`; no partial entity is ever written; writers never write past `out.len` and leave `out[0..at]` and `out[end..out.len]` unchanged; `html_escape_byte` writes the exact entity bytes for each special character and copies every other byte verbatim; `html_is_escaped` is equivalent to the quantified escaping property.

**Tested, not proven:** the full-slice round trip `html_unescape(html_escape(s)) == s` across arbitrary byte sequences is tested in `tests/library/html_cases.arcp` rather than proven in a single contract.

## geom2d: 2D board geometry in nanometres

Exact integer 2D geometry for PCB and board checks (`i64` nanometres, no floats, no `i128`).
Coordinates are bounded by `GEOM_COORD_MAX = 1_000_000_000` (1 m; covers a 2 m x 2 m board), and
gaps by `GEOM_GAP_MAX = 1_000_000_000`. Polygon areas use `GEOM_AREA_COORD_MAX = 100_000_000` (100 mm)
and at most `GEOM_AREA_MAX_N = 400` vertices so the shoelace sum fits strictly in `i64`.

`geom_isqrt_u64` is a local helper with a `geom_` prefix to avoid name collisions (AP0102) until OPUS's
`library/number.arcp` is merged.

| Function | What it gives |
|---|---|
| `geom_isqrt_u64(n)` | floor integer square root: `r * r <= n < (r + 1) * (r + 1)` |
| `geom_dist_sq_pp(ax, ay, bx, by)` | exact squared distance `(bx - ax)^2 + (by - ay)^2` |
| `geom_cross(ox, oy, ax, ay, bx, by)` | cross product `(A - O) x (B - O)` |
| `geom_dot(ox, oy, ax, ay, bx, by)` | dot product `(A - O) . (B - O)` |
| `geom_orient(ox, oy, ax, ay, bx, by)` | `1` (CCW), `-1` (CW), or `0` (collinear), proven equal to sign of `geom_cross` |
| `geom_bbox_seg(s)`, `geom_bbox_points(px, py, n)` | tight bounding box covering segment endpoints or all `n` points |
| `geom_bbox_contains`, `geom_bbox_overlaps`, `geom_bbox_expand`, `geom_bbox_clear` | bounding-box containment, overlap, padding, and fast broad-phase separation |
| `geom_on_segment(px, py, ax, ay, bx, by)` | whether `(px, py)` lies on the closed segment from `A` to `B` |
| `geom_segments_intersect(a, b)` | exact closed-segment intersection test |
| `geom_clear_point_point(ax, ay, bx, by, gap)` | proven `true` exactly when `dist_sq >= gap^2` |
| `geom_clear_point_seg(px, py, s, gap)` | exact Euclidean point-to-segment clearance using wide `U128` compare (`cross^2 >= gap^2 * len_sq`) |
| `geom_clear_seg_seg(a, b, gap)` | exact Euclidean segment-to-segment clearance |
| `geom_point_in_polygon(px, py, vx, vy, n)` | exact integer ray casting: `1` inside, `0` boundary, `-1` outside |
| `geom_polygon_area2(vx, vy, n)` | exact twice signed area (shoelace; positive for CCW, negative for CW) |
| `geom_polygon_area_abs2(vx, vy, n)` | exact twice absolute area |
| `geom_arc_sagitta_upper(r, chord_len)` | conservative integer upper bound on arc-to-chord sagitta error (nm) |
| `geom_arc_chord_ok(r, chord_len, max_err)` | whether the chord deviates from the circular arc by at most `max_err` nm |

```arcp file=geom2d.arcp
use "library/geom2d.arcp";

fn main() {
  let s1 = Seg2 { ax: 0, ay: 0, bx: 1000, by: 0 };
  let s2 = Seg2 { ax: 0, ay: 300, bx: 1000, by: 300 };
  print("clear 300: ", geom_clear_seg_seg(s1, s2, 300), " clear 301: ", geom_clear_seg_seg(s1, s2, 301));
  let px = [0i64, 1000, 1000, 0];
  let py = [0i64, 0, 1000, 1000];
  print("pip: ", geom_point_in_polygon(500, 500, px, py, 4), " area2: ", geom_polygon_area2(px, py, 4));
  print("sagitta: ", geom_arc_sagitta_upper(1000, 1200));
}
```

```text
clear 300: true clear 301: false
pip: 1 area2: 2000000
sagitta: 200
```

**Proven:** all bounds and overflow freedom, `geom_isqrt_u64` exact floor root, `geom_dist_sq_pp`, `geom_orient` sign equivalence, `geom_bbox_seg` and `geom_bbox_points` containment, `geom_bbox_expand`, `geom_clear_point_point` exact squared-distance equivalence, `geom_polygon_area2` sum bounds, and `geom_arc_sagitta_upper` exact conservative sagitta bound (`(r - err)^2 <= r^2 - h^2 < (r - err + 1)^2`, tight to within 1 nm).

**Tested, not proven:** exact 128-bit reconstruction of `geom_mul_u64` (`hi * 2^64 + lo == a * b`), the interior `cross^2 >= gap^2 * len_sq` equivalence in `geom_clear_point_seg`, full Euclidean equivalence of `geom_clear_seg_seg`, Jordan curve semantics of `geom_point_in_polygon`, and the exact shoelace sum formula of `geom_polygon_area2`. Covered by `tests/library/geom2d_run.arcp`.

## netlist: plain line-based circuit netlists

Models circuits with sub-blocks, components, pins with electrical types, nets, power rails, and connections in caller-supplied parallel arrays. All names are stored as byte ranges `[from..to]` inside the input text `src`.

Line format (blank lines and lines starting with `#` are ignored):

```text
block <name> <parent|->
comp <ref> <value> <block|->
pin <comp> <num> <name> <in|out|bidir|passive|pwr_in|pwr_out|open_col|nc>
net <name> <none|pwr|gnd>
conn <net> <comp> <pin_num>
```

| Function | What it gives |
|---|---|
| `netlist_parse(src, from, to, mut b_..., mut c_..., mut p_..., mut n_..., mut k_...)` | parses lines into parallel arrays; returns `NetlistResult` (`err`, `line`, `col`, `pos`, and counts) |
| `netlist_write(mut out, at, src, b_count, ..., k_count, ...)` | writes the netlist in the same line-based format into `out[at..out.len]` |
| `nl_find_name(src, q_from, q_to, name_from, name_to, count)` | index of matching name, or `NL_NONE` |
| `nl_find_pin(p_comp, p_num, p_count, comp_idx, pin_num)` | index of matching `(comp, pin_num)`, or `NL_NONE` |
| `nl_parse_pin_type(t, from, to)` / `nl_put_pin_type(mut out, at, kind)` | parses / writes electrical pin type words |
| `nl_parse_rail(t, from, to)` / `nl_put_rail(mut out, at, kind)` | parses / writes power rail words |

Error codes (`NL_*`): `NL_OK` (0), `NL_BAD_SYNTAX` (1), `NL_BAD_PIN_TYPE` (2), `NL_BAD_RAIL` (3), `NL_DUP_BLOCK` (4), `NL_DUP_COMP` (5), `NL_DUP_NET` (6), `NL_DUP_PIN` (7), `NL_UNKNOWN_BLOCK` (8), `NL_UNKNOWN_COMP` (9), `NL_UNKNOWN_NET` (10), `NL_UNKNOWN_PIN` (11), `NL_TOO_MANY_BLOCKS` (12), `NL_TOO_MANY_COMPS` (13), `NL_TOO_MANY_NETS` (14), `NL_TOO_MANY_PINS` (15), `NL_TOO_MANY_CONNS` (16), `NL_OUT_OF_RANGE` (17).

Examples are in `tests/library/netlist_led_run.arcp` (LED with current-limiting resistor) and `tests/library/netlist_555_run.arcp` (NE555 astable blinker with sub-blocks).

**Tested, not proven:** full line-grammar acceptance equivalence and write-then-parse round trip equality across all entries. Proven: all spans stay inside `from..to`, all indices refer to declared entries, counts stay within caller arrays, `r.err == NL_OK` implies `r.pos == to`, `r.line >= 1`, `nl_find_pin` exact match/absence, and `netlist_write` never writes past `out.len`.

## erc: electrical rule checks for netlists

Checks a parsed netlist from `library/netlist.arcp` and writes findings into parallel arrays `f_rule`, `f_sev`, `f_pin`, `f_net`.

| Rule | Severity | Meaning |
|---|---|---|
| `ERC_UNCONNECTED` (1) | `ERC_ERR` | non-NC pin connected to 0 nets |
| `ERC_MULTI_NET` (2) | `ERC_ERR` | pin connected to more than 1 net |
| `ERC_NC_CONNECTED` (3) | `ERC_ERR` | `nc` pin connected to a net |
| `ERC_OUT_CONFLICT` (4) | `ERC_ERR` | more than 1 hard driver (`out` or `pwr_out`) on a net |
| `ERC_NO_PWR_RAIL` (5) | `ERC_ERR` | no net marked `pwr` |
| `ERC_NO_GND_RAIL` (6) | `ERC_ERR` | no net marked `gnd` |
| `ERC_PWR_UNDRIVEN` (7) | `ERC_ERR` | a `pwr` or `gnd` rail net has no hard driver (`out` or `pwr_out`) |
| `ERC_FLOATING_IN` (8) | `ERC_WARN` | an `in` pin has no signal driver (`out`/`pwr_out`/`bidir`/`open_col`/`passive`), or a `pwr_in` pin has no hard driver |

| Function | What it gives |
|---|---|
| `erc_check(p_count, p_type, n_count, n_rail, k_count, k_net, k_pin, mut f_rule, mut f_sev, mut f_pin, mut f_net)` | runs rules 1–8; returns `ErcResult` (`count`, `errors`, `warnings`, `truncated`) |
| `erc_format_finding(...)` | formats `ERROR|WARN <RULE> pin=<comp>.<num>:<name> net=<name>` into `out[at..out.len]` |
| `erc_has_rail(n_rail, n_count, rail)` | whether any net has the given rail kind |
| `erc_pin_conn_count(k_pin, k_count, pin)` | number of connections for `pin` |
| `erc_pin_first_conn(k_pin, k_count, pin)` | first connection index for `pin`, or `ERC_NONE` |
| `erc_net_hard_drivers(...)` / `erc_net_sig_drivers(...)` | counts hard or signal drivers on a net |

**Tested, not proven:** full equivalence between every emitted finding and the exact rule condition across all pin/net/connection combinations (indirect `p_type[k_pin[i]]` indexing inside `forall` is not supported in contracts today). Proven: valid rule codes `1..8`, exact rule-to-severity mapping (`ERC_FLOATING_IN` ↔ `ERC_WARN`), valid pin/net indices or `ERC_NONE`, `errors + warnings == count`, `truncated implies count == f_rule.len`, `erc_has_rail` absence, `erc_pin_first_conn` exactness, and formatting bounds.

## dc: exact rational DC operating-point solver

Solves DC operating points of resistive circuits (resistors, independent voltage sources, independent current sources)
using Modified Nodal Analysis (MNA) over exact `i64`/`i64` rationals (`Rat`, invariant `den > 0`).
Node `0` is ground (`0 V`); unknown node voltages are `1..n_nodes`. Dimension is `dim = (n_nodes - 1) + n_vsources` (`<= DC_MAX_DIM = 32`).

| Function | What it gives |
|---|---|
| `rat_zero()`, `rat_one()`, `rat_norm(num, den)` | rational constructors; `rat_norm` reduces by `gcd` with `den > 0` |
| `rat_neg`, `rat_abs`, `rat_add`, `rat_sub`, `rat_mul`, `rat_div`, `rat_cmp` | exact rational arithmetic returning `RatRes` / `CmpRes` with proven overflow checks |
| `dc_build_mna(...)` | stamps `DC_RESISTOR` (`0`), `DC_VSOURCE` (`1`), `DC_ISOURCE` (`2`) into flat MNA arrays; returns `DC_OK`, `DC_INVALID`, or `DC_OVERFLOW` |
| `dc_solve_linear(dim, mut a_num, mut a_den, mut rhs_num, mut rhs_den, mut x_num, mut x_den)` | exact Gaussian elimination with non-zero pivot search; returns `DC_OK`, `DC_SINGULAR`, or `DC_OVERFLOW` |
| `dc_node_voltage(node, n_nodes, dim, x_num, x_den)` | voltage at `node` (`0/1` for ground) |
| `dc_resistor_current(v1, v2, r)` | `(v1 - v2) / r` |
| `dc_branch_power(v1, v2, current)` | `(v1 - v2) * current` |
| `dc_check_power_rating(power, max_power)` | `0` within rating, `1` over rating, `2` overflow |
| `dc_kcl_residual(...)` | exact sum of currents leaving a node (equals `0/1` for an exact solution) |
| `dc_verify_ax_eq_rhs(dim, a_num, a_den, rhs_num, rhs_den, x_num, x_den, mut res_num, mut res_den)` | verifies `A * x == rhs` on the original MNA matrix; proven `DC_OK` implies every row residual is `0/1` |

**Tested, not proven:** that `dc_solve_linear`'s output vector satisfies `A * x == rhs` (Kirchhoff's current law at every node) for arbitrary `dim`, because expressing nested sums over matrix products is not supported in contracts yet. Proven: termination, array bounds, zero-denominator safety, overflow checks on every `i64` operation (`i64_mul_chk` uses the proven bound `[-3037000499, 3037000499]`), and `den > 0` on every rational. `dc_kcl_residual` checks KCL exactly at run time.

## board, drc, gerber, excellon, kicad: printed circuit boards for manufacturing

Integer-unit PCB model and manufacturing writers. All lengths and coordinates use `i64` nanometres (`1 mm = 1_000_000 nm`, `1 mil = 25_400 nm`) bounded to `[-1_000_000_000, 1_000_000_000]` (±1 m) so differences never overflow `i64`.

### `library/board.arcp`

Structs: `PointNm`, `Footprint`, `Pad`, `Trace`, `Via`, `Zone`, `BoardBox`. Structs placed in arrays carry no struct `invariant` (AP0112); use the one-line predicates `valid_coord`, `valid_size`, `valid_point`, `valid_pad`, `valid_trace`, `valid_via` in contracts.

Constants: layers (`LAYER_F_CU`, `LAYER_B_CU`, `LAYER_IN1_CU`, `LAYER_IN2_CU`, `LAYER_F_SILK`, `LAYER_B_SILK`, `LAYER_F_MASK`, `LAYER_B_MASK`, `LAYER_EDGE_CUTS`), pad shapes (`PAD_CIRCLE`, `PAD_RECT`, `PAD_OVAL`, `PAD_ROUNDRECT`), layer masks (`MASK_F_CU`, `MASK_B_CU`, `MASK_ALL_CU`), `NET_NONE`.

Functions: `is_copper_layer`, `pad_on_layer`, `masks_share_layer`, `via_on_layer`, `coord_diff`, `coord_min`, `coord_max`, `half_ceil`, `outline_bbox`, `point_in_bbox`, `point_on_bbox_pad`, `aabb_gap`, `board_add_trace`, `board_add_pad`, `board_add_via`.

### `library/drc.arcp`

Design rule checker emitting `DrcFinding { rule, item_a, item_b, x, y, actual, limit }` against `DrcRules`. Every finding names the rule code (`DRC_RULE_*`), item indices, coordinates in nm, actual measurement, and rule limit. Format findings with `put_drc_finding`.

Checks: `drc_check_trace_widths`, `drc_check_drills` (min/max drill + via annular ring), `drc_check_pads_inside`, `drc_check_pad_pad_clearance`, `drc_check_via_via_clearance`, `drc_check_pad_via_clearance`, `drc_check_trace_pad_clearance`, `drc_check_unrouted_nets`, and `drc_run_all`.

**Tested, not proven / future integration:** Clearance checks currently use conservative axis-aligned bounding boxes; exact Euclidean segment/arc clearance will plug into `library/geom2d.arcp` (AP25) when merged. `drc_check_unrouted_nets` checks that every net on 2+ pads has at least one trace; full graph connectivity will plug into `library/netlist.arcp` (AP26). Proven: array bounds, termination, no overflow, and finding buffer bounds.

### `library/gerber.arcp`

Gerber RS-274X / X2 writer using `%FSLAX46Y46*%` and `%MOMM*%`, so 1 coordinate unit equals 1 nanometre (1e-6 mm). Functions: `put_gerber_header`, `put_gerber_aperture_circle`, `put_gerber_aperture_rect`, `put_gerber_aperture_oval`, `put_gerber_select_aperture`, `put_gerber_flash`, `put_gerber_move`, `put_gerber_draw`, `put_gerber_region_start`, `put_gerber_region_end`, `put_gerber_region`, `put_gerber_end`.

### `library/excellon.arcp`

Excellon metric drill file writer (`M48`, `METRIC,TZ`, decimal mm from nm). Functions: `put_excellon_header`, `put_excellon_tool_def`, `put_excellon_body_start`, `put_excellon_tool_select`, `put_excellon_hit`, `put_excellon_end`.

### `library/kicad.arcp`

KiCad `.kicad_pcb` S-expression writer and reader helpers: `put_kicad_layer_name`, `put_kicad_pad_shape_name`, `put_kicad_header`, `put_kicad_net`, `put_kicad_outline`, `put_kicad_trace`, `put_kicad_via`, `put_kicad_pad`, `put_kicad_end`, `kicad_next_token`, `kicad_read_version`.

**Independent verification:** No independent Gerber/KiCad parser (`gerbv`, `kicad-cli`, `pcbnew`, `gerbonara`, `pcb_tools`) was installed when these libraries were authored, so generated Gerber/Excellon output was not verified by an external parser.
