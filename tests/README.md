# The tests

Every test is an ArcProof program. What has to come out stands in it as text:

```arcp
// expect: proven
// expect: refused AP0301 AP0303
```

`refused` comes with every error code that the compiler has to report. A line `// known gap: ...` behind it says what comes out today, when
that is not right yet. What must never happen, gap or not: a program that has to be refused is proven.

A line `// remarks: AP0403@4 AP0404@9` says which remarks `check` gives for a proven program, with their lines, in order; `// remarks:` alone
says that it gives none.

| Folder | What | Programs |
|---|---|---|
| `language/` | small programs for each rule of the language, right and wrong ones | 1,669 |
| `hard/` | mistakes that people really made in other languages, and work that is hard for provers. A program with a mistake has `_bug` in its name; `cases.txt` says where each comes from | 275 |
| `loops/` | ordinary loops. Those in `first/` and `second/` have no invariants, so most of them are refused; those in `by_hand/` have them | 43 |
| `programs/` | whole programs. The `.txt` beside each has what it prints, or the messages when it is refused | 28 |
| `library/` | tests for `library/*.arcp` (uses a `library -> ../../library` symlink) | 490 |
| `trust/` | one mistake for each check of the trusted parts about arrays, `forall`, calls, loops and products, next to a right program | 21 |

Of the 2,265 programs with `// expect:`, 2,250 give what is expected and 15 have a known gap. No program is proven that has to be refused.

## Run them

From the folder of this repository, for one test:

```console
$ bootstrap/arcproof check tests/hard/money/interest.arcp
proven
```

For all of them, compare the codes with the line `// expect:`. An ArcProof program can let another one take its place, but it cannot wait for
one, so there is no tool for that in ArcProof yet. In a terminal, this shows every program that is proven although it has to be refused. It prints nothing when all is right:

```console
$ grep -rl "^// expect: refused" tests --include=*.arcp | while read f; do bootstrap/arcproof check $f > /dev/null 2>&1 && echo $f; done
```

And this shows every program that is refused although it has to be proven. Those are the known gaps:

```console
$ grep -rl "^// expect: proven" tests --include=*.arcp | while read f; do bootstrap/arcproof check $f > /dev/null 2>&1 || echo $f; done
```

Some programs in `hard/` have a `.txt` beside them with what they print when they are built and started.
