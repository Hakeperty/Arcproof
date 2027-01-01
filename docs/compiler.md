# How the compiler works, and what you have to trust

The compiler is about 50,400 lines of ArcProof, not counting comments, in 71 files. They are in `compiler/`, and it starts at `compiler/main.arcp`. This page
says what the parts do, which of them can make a false program count as proven, and what has been done to find such mistakes.

## The way of a program

1. **Files.** All files that the program uses are found and put into one text. `use` lines, unused library functions and the `main` of a used
   file become spaces.
2. **Words.** The text becomes a list of words and signs.
3. **Tree.** The list becomes a tree: which part belongs to which.
4. **Types.** Every name gets its meaning and every value its type. Errors up to here end the work. Then structs and enums
   are taken apart: a struct becomes its fields, an enum the number of its case and the fields of all cases.
5. **Questions.** Each function becomes a list of questions: does this sum fit, is this index inside, is this `ensures` true here? A function
   that is called is only known by its contract, and a loop only by its invariants.
6. **Proofs.** For each question the prover looks for a proof, or for values that show it to be false. When it needs to know more about a product, an
   array or a `forall`, facts that are always true are added, and it looks again.
7. **Checking.** A separate small checker goes through each proof step by step. Then it is compared whether the question that was
   proven is the one that was asked. Only then does the question count.
8. **Machine code.** When every question is proven, the program is written: the bytes of an executable file, without another tool.

There is no switch to skip a proof, and no way in the language to say "take my word for it".

## The parts

"Trusted" means: a mistake there could make a false program count as proven, or make a program that does something else than its source says. A
mistake in a part that is not trusted can only make the compiler refuse a right program, or need longer.

| Part | What it does | Trusted |
|---|---|---|
| Main file | Starts the parts one after the other, and decides what counts as proven | yes |
| Command | Finds and reads the files, makes one text of them, saves the program | yes |
| Messages | What an error says: values, hints, missing invariants. Runs only when a program is refused already | no |
| Format | `arcproof fmt`: the layout of a file, and a second look whether its words are still the same. Not used for a proof | no |
| Parser | Makes words of the text, and a tree of the words | yes |
| Types | Names, types, constants, what may stand in a `forall`, and one function for each length of an array that is used | yes |
| Shapes | Takes structs and enums apart, so that the parts behind it only see numbers and yes/no values. What has to be true of a type becomes a question here | yes |
| Conditions | Makes the questions | yes |
| Facts about arrays | What is always true of arrays and of `forall` | yes |
| Choice of facts | Which of these facts a question gets. It has an array of its own, so it cannot change a fact | no |
| Examples | For AP0304, whether any input can meet a `requires`: looks once more whether the values that were found meet it | yes |
| Products | What is always true of the product of two variables, and which of these facts to use | the facts, not the choice |
| Operations on bits | What is always true of `bit_and`, `bit_or`, `bit_xor` and `shift_right` by a name (`conditions/bits.arcp`) | yes |
| Prover | Searches for a proof, or for values that show the question to be false | no |
| Checker | Goes through a proof and accepts or refuses it. Less than 1,000 lines | yes |
| Comparison of questions | Makes sure that the question that was proven is the one that was asked | yes |
| Writer | The machine code and the file around it | yes |
| Writer for ARM64 | With `--target linux-arm64`: the machine code for ARM64 and the file around it, from the same tree | yes, for the programs it writes |

The operating system and the processor are trusted too, and so is the compiler that builds the compiler, which is an older copy of itself.

A built program checks again while it runs that its calculations fit and that its indexes are inside. If a proof was wrong, the
program stops there instead of going on with a wrong number. That does not help against a wrong `ensures`. The writer uses no contract to leave
out such a check, only what the program itself has asked.

**With `build --fast` this second guard is gone.** Then the writer believes everything that is proven, contracts too, and a mistake in any part that is
called trusted above is no longer noticed by the running program: it can go on with a wrong number, or read and change memory outside an
array. The compiler in `bootstrap/` is built without `--fast`.

## The writer for ARM64

`build --target linux-arm64` uses everything up to the machine code unchanged, the short functions written in place too, and then
`compiler/writer/arm64_walk.arcp` and `compiler/writer/arm64.arcp` instead of the writer for x86-64. They are trusted in the same way: a
mistake there makes a program that does something else than its source says, but it cannot make a false program count as proven,
because they run only after everything is proven. What they are trusted for:

- **What they write.** Only programs of whole numbers and `bool`: names, calculations, comparisons, `as`, `and`, `or`, `not`, `if`, `while`,
  calls (also with several results, as structs have them), `return`, `print` and `print_error` of texts, numbers and yes/no, numbers and
  `bool`s as inputs of `main`, and the number that `main` returns. For every other node of the tree they say "not yet" and write nothing.
- **The same meaning as on x86-64.** Every value is in x0, the other side of a calculation waits on the stack, and every name has a place of
  its own in the frame; none of the faster ways of the x86-64 writer is used, so no fact about numbers is believed, not even with `--fast`.
  Inputs are worked out in the same order as on x86-64 (the last input of a call first, the left side of a calculation first).
- **The second guard.** Without `--fast` each calculation, minus and `as` is checked again where `w_again` and `w_as_type` check it on
  x86-64: in 64 bits with the flags (V with a sign, C without; a subtraction clears C when it borrows) and the product with its upper half
  (`smulh`/`umulh`); in 8, 16 and 32 bits by comparing the result with itself made smaller and larger again. With `--fast` the same checks are
  left out, and no other. ARM64 gives a number for a division by 0 and for the lowest number divided by -1, where x86-64 stops in the
  instruction; so both are checked before every division, in both ways. A failed check runs `udf` (SIGILL, as `ud2` on x86-64).
- **The instructions.** The parts that every program has (printing, reading the inputs of `main`, the start and the end) are fixed numbers
  that an assembler (LLVM) made from a text, with every distance inside them; the others are such numbers with registers and values added.
  Jumps, calls and addresses of texts are filled in at the end, with a check that each distance fits; a jump that depends on a condition jumps
  over a far jump. System calls: write 64, ppoll 73, exit_group 94.
- **The file.** The ELF head of x86-64 with machine 183 (AArch64), and parts that start at a multiple of 64 KB.

Tested: the programs in `tests/arm64.txt` and every output test that it can write are built for both machines, with and without `--fast`,
and CI runs the ARM64 ones on a real ARM64 machine of GitHub; both outputs and the exit number have to be the same as on x86-64. Not tested
yet with programs whose proof is wrong, as the x86-64 writer was: its second guard is checked only by reading the code it makes.

## What the writer believes about a loop, and where

To make a loop fast the writer uses what it knows about numbers: "this is below 100 here". Such a fact is true at one place of the program. Used at another
place it can be false, and then the program does something else than its source says. This happened twice in one step, see below. So each step has to answer two
questions: where is the fact true, and where is it used?

**Several passes at once** (`compiler/writer/turns.arcp`, only with `--fast`). Four passes of a short loop stand one behind the other, or two when the step is a name, and
one question stands for all of them: is the counter, with the steps of these passes added, still inside? That is one sum of 64 bits and one comparison with a
sign, and it is asked in front of the loop for the first time. These are the conditions:

- *The counter gets its step once, as the last thing in each pass, and nothing else in the pass gives it a value.* Otherwise the sum would not be what the counter will be.
- *The end does not change in the loop, and neither does a step that is a name.* Otherwise the answer would be about another end.
- *The loop goes towards its end: up with `<` or `<=`, down with `>` or `>=`, and the step is 1 or more. A step that is a name may be 0.* Then all passes in between are inside when the last one is.
- *An end that stands there as a number, and is small: the counter itself is compared, with another number.* Nothing is added to it, so nothing can go round. Without a
  sign, the end and that other number have to be 0 or more, because an end from 2^63 up would be a number below 0 in the instruction.
- *Otherwise the counter, the end and a step that is a name have to be numbers for which the sum cannot go round and the comparison means the same with a sign and without.*
  Only three things count for that: a type with less than 64 bits, because then all sums stay below 2^35 (a step also needs a type without a sign);
  a number that stands there, from 0 to 2^60; or the answer of the program itself. It asks in front of the loop whether the value is from 0 to 2^60, and when it
  is not, the loop runs as it is written.
- *Nothing else counts there: no condition of the loop, no invariant, no `requires` and no `ensures`.* The condition `c > e` says inside a pass that `e` is smaller than `c`. In
  front of the loop it says nothing yet.
- *What else the loop asks is asked again in front of each pass, and the counter is only looked at as a place in an array.* In a later pass the place is written with the steps that the
  counter is short of.

The other steps, and why the place where a fact is true is the place where it is used:

| Step | The fact | True where | Used where |
|---|---|---|---|
| Names in registers | none: which names a loop has, and where they are used | everywhere | in front of the loop and behind it the names are copied from and to their places |
| The last `if` of a loop, with what stands behind it moved to the start of the next pass | the condition of the loop was true, but only for names that got no new value since | at the end of a pass | there, before the names get their new values |
| Comparisons that are known | ranges of the two sides | at the comparison itself | there; what an `if` or a condition says ends with its block |
| Division by a known number | the range of the value that is divided | at the division | there |
| Contracts, only with `--fast` | an invariant | at the start of each pass and behind the loop | there; a name that gets a new value loses what was known |
| | a `requires` | where the function starts, or where it is written in the place of its call | there |
| | an `ensures` | behind the call | for the value of that call |

## Every check that `--fast` removes, and the proof behind it

The writer has one flag for run-time guards (`c[12]` and `h[36]` in `compiler/writer/`, and `I_CHECKS` in `compiler/writer/inline.arcp`). Without `--fast` the flag is 1 and the built program keeps its second guard. With `--fast` the flag is 0. This table lists every place where that flag changes the generated code:

| Place | What `--fast` removes or enables | Proof that justifies it |
|---|---|---|
| `w_again` (`writer/walk.arcp`) | Omits `w_in_type(..., W_STOP)` after `+`, `-`, `*`, unary `-`, `/` and `%`. Without `--fast`: 64-bit `+`, `-`, `*` and unary `-` emit `jo` (signed) or `jc` (unsigned); 8/16/32-bit operations emit a width check and `jne`; 8/16/32-bit `/` and `%` also check the quotient fits (catching the lowest signed value divided by `-1`). For 64-bit `/` and `%`, `flags` is `false`, so `w_in_type` emits no branch in either mode (for `i64`, `INT_MIN / -1` stops in the `idiv` instruction itself). | The fit obligations generated by `compiler/conditions/` and accepted by `compiler/checker/` proving each result lies inside its target integer type. Division by zero is not checked by `w_again` in either mode: general division uses `idiv`/`div`, which traps in hardware, and constant-divisor strength reduction (`w_divide_by`, `w_divide_large`) requires a nonzero divisor. |
| `w_two` (`writer/walk.arcp`) | Omits `cmp rcx, bits; jae W_STOP` in front of the `shr` of a `shift_right` by a name. Without it the processor would take the shift modulo 64. | The question `k < bits` that `compiler/conditions/bits.arcp` asks for each such shift in code. |
| `w_as_type` (`writer/walk.arcp`) | Omits the upper-bit check (`test rax, rax; js W_STOP`) when casting between signed and `u64`, and omits `w_in_type(r, ty, false, W_STOP)` for narrowing or range-changing `as` casts. | The cast-range proof obligations checked by `compiler/checker/` proving the source value fits in the target type. |
| `w_inside` (`writer/arrays.arcp`) | Omits `cmp reg, long; jae W_STOP` before array loads, stores and direct indexed accesses (`writer/fast.arcp`). The unsigned `jae` rejects negative indices too. | The bounds proof obligations checked by `compiler/checker/` proving `0 <= index < a.len`. |
| `w_learn` (`writer/facts.arcp`) | Allows learning range facts from `requires`, `ensures` and loop `invariant` clauses (`not fits`). Without `--fast`, `w_learn` returns early and only learns from conditions written in the executable code. | `requires` is proven at every call site, `ensures` at every return, and loop `invariant`s on entry and after every pass. |
| `i_drop_first` (`writer/inline.arcp`) | Drops a dead first assignment (`let a = expr;` or `a = expr;` overwritten before being read) for any non-array expression that has no side effects. Without `--fast`, only a literal or a name is dropped, because any other expression could stop the program. | Every expression in the proven program is proven not to overflow, cast out of range, divide by zero or index outside an array. |
| Multiplication lower-half folding (`writer/walk.arcp`) | Uses `w_factor` / `imul` directly for constant factors and sets `low_half = true` on general multiplication, ignoring signedness because the low 64 bits agree when the product fits. | The multiplication fit obligation proving the exact product fits in the destination type. |
| Fused index offsets (`w_index_of`, `writer/fast.arcp`) | Folds `a[i + k]` and `a[i - k]` (constant `k < 2^24`) into the memory addressing offset without checking `i + k` or `i - k` separately. | The fit obligation for `i + k` / `i - k` and the array bounds obligation for the result. |
| Direct element/register helpers (`w_direct`, `w_leaves_rcx`, `w_moves`, `w_fits_there` in `writer/fast.arcp` and `writer/walk.arcp`) | `w_direct` peels `as` casts around array elements; `w_leaves_rcx` evaluates subexpressions while a value waits in `rcx` (no guard code clobbers registers); `w_moves` emits in-place register `add`/`sub` for `x = x +/- v`; `w_fits_there` stores small constants directly into memory/array slots. | The peeled `as` casts cannot trap, and the in-place operations cannot overflow because their fit obligations are proven. |
| Loop unrolling and hoisted `if` (`writer/turns.arcp`) | `w_last_if` moves assignments after the last `if` without `else` in a loop to the start of the next pass; `turns.arcp` runs 4 passes (or 2 with a name step) per loop-bound check. | The structural conditions listed above (counter updated once last, fixed bound/step, direction matches comparison, and static or dynamic `0 .. 2^60` guard so sums cannot wrap). |

## Proven, and not proven

The compiler goes through itself like any other program. So for its own source it is proven that every index is inside its array, no
calculation overflows, nothing is divided by zero, every loop ends, and every contract in it holds. More than 25,000 questions are asked for that.

**It is not proven that the compiler is right.** There is no contract that says "whatever the checker accepts is true" or "the machine code does what the
source says". Those things are tested. That the compiler builds itself to the same bytes is a strong test, but not a proof: a mistake
could reproduce itself.

## What was tested

The first version of ArcProof was written in Rust. Each part of this one was compared with the part that it replaces, and then the whole.

- The compiler proves and builds its own source. The Rust version building it, that result building it, and the next one building it
  again gave the same file three times, byte for byte.
- For each of its own files, the program that it builds has the same bytes as that of the Rust version.
- For its own source, all questions are the same as in the Rust version, one by one.
- A list of small programs, right and wrong ones, gets the same bytes, or the same error code at the same place.
- 11,197 programs from the tests of the Rust version, many of them random and many of them wrong, were given to both. 11,118 got the same verdict and the
  same codes. No program was accepted that the Rust version refuses, and no right one was refused. The others were refused with another code.
- Copies of its own files with one damaged line were given to both, 144 with earlier versions of the same day. None was accepted that the Rust version
  refuses.
- In the part that makes the questions, also those about structs and enums, each statement was taken out on purpose, one by one, each test and sign was turned
  round, and each number made one larger. The tests notice it wherever a question or a fact changes; 12 places changed nothing and were read by hand.
  This found a mistake in the Rust version, not in this one: it did not ask whether a 0 that comes out of a struct is divided by.
- About 2,000 random programs with mistakes in them, most with false contracts too, were built by a copy of the compiler with its proofs taken out,
  and started 25,000 times. Built without `--fast`, they stopped in the same runs as those of the version before, which left out no check. In two programs with
  more than one mistake another one of them came first. Since then functions that return
  early are written in place too. That version was compared with the one before in the same way: 3,458 programs, 1,392 of them with functions that
  return early, and 41,000 runs, without a difference.
- Random loops that start anywhere, also far behind their end, were proven, built in both modes and compared with Python: 1,000 programs, 24,384 runs. This
  found a mistake that versions 0.4.0 to 0.6.0 have with `--fast`: a counter of 64 bits that starts near the highest number could go round, and then a loop
  ran that must not run. Build such programs again. Without `--fast` they were right.
- **The repair of that was not enough, and versions 0.4.0 to 0.6.1 have the same mistake for the end of a loop, with `--fast`.** `while c > e` with `e` from 2^63 up ran, or did not
  end, although it must not run at all. The first test did not find it, because its counters always started at an input. Now the conditions above decide, not the facts. Then
  10,000 random programs with loops were compared with Python, all built by this compiler: 5,000 that are proven, in 122,686 runs, and 5,000 without a proof, which
  also have to stop at the right place, in 24,264 runs that end and 29,565 that stop. They have counters of all types that go up and down, starts, ends and steps that are inputs, numbers,
  calculated values, fields of structs, elements of arrays or results of functions, ends that change in the loop, and loops in loops; most values are at the edges of their
  types. There was no difference. The same test finds the mistakes in the versions before. Build programs that were made with `--fast` again.
- The other steps that make programs faster were compared with Python in the same way: 1,000 proven programs, 20,000 runs, with short functions that return early, structs, small
  arrays, division by fixed numbers, `as`, and comparisons whose answer is known, at the edges of all types. There was no difference.
- With and without `--fast`, all programs in `tests/` and `examples/` get the same verdict, and those that run print the same.
- Each fact about the operations on bits (`conditions/bits.arcp`) was taken out once, or made wrong, in a copy of the compiler, and each of its
  questions was left out. Each time a test in `tests/language/bits2/` failed, except for the facts that follow from the others; `SAFETY.txt` there has
  the list. What the operations calculate was compared with Python for the edge values of all four types, built with and without `--fast`.
- Programs just above each size limit of the compiler, with a mistake at their end, are refused.

The last test was added because of a real mistake. An earlier build of this compiler cut off a main file of more than 900,000 bytes without saying
so, and called the program proven, although a false function stood behind that place. Other limits had the same fault. They were repaired
before this version, but it shows what kind of mistake a self-build does not find.

## What is still open

These checks have not been done, or not all of them. Until they are, treat "proven" as very likely and not as certain.

- **AP0304:** the part that looks at the examples is new. It was compared with 1,000 random functions for which all values were tried, and with
  over 100,000 invented or damaged examples; no wrong one was accepted. Larger programs still have to be compared.
- **Random programs:** products, `forall` with two names, functions for each length, and long texts need more comparisons with the Rust version.

These are known to be weaker than they should be. They refuse right programs, or take long; they do not accept wrong ones:

- constants of more than 64 bits are not settled (AP0390);
- some questions with products next to a `forall` are not settled (AP0392, AP0393), where the Rust version finds a proof;
- the limit counts for each search and not for the whole program, so a hard question can take minutes.
