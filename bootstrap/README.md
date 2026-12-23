# The first compiler

ArcProof is written in ArcProof, so a finished compiler is needed to build it. `arcproof` in this folder is one, for Linux on x86-64. It
needs no other program and no library. It is built from the source in `compiler/`, by itself.

## Check it

Go to the folder of this repository. First, that the file is the one that was put here:

```console
$ sha256sum bootstrap/arcproof
```

The number has to be the one in `SHA256.txt`. Then, that it comes from the source in `compiler/`:

```console
$ bootstrap/arcproof build compiler/main.arcp -o arcproof
$ cmp bootstrap/arcproof arcproof
$ ./arcproof build compiler/main.arcp -o arcproof2
$ cmp arcproof arcproof2
```

`cmp` says nothing when two files are the same, byte for byte. Both have to be. Each build proves the whole compiler, which takes about
half a minute and about 250 MB of memory.

This shows that program and source belong together. It does not show that the program is honest: a compiler could hide something in every
compiler that it builds. [docs/compiler.md](../docs/compiler.md) says what has to be trusted.

## When the compiler changes

1. `bootstrap/arcproof build compiler/main.arcp -o new1`
2. `./new1 build compiler/main.arcp -o new2`, and `./new2 build compiler/main.arcp -o new3`
3. `new2` and `new3` have to be the same, byte for byte. `new1` can be different when the change is in the machine code that the compiler writes.
4. Check the tests with `new2`: see [tests/README.md](../tests/README.md).
5. `new2` becomes `bootstrap/arcproof`, and its checksum goes into `SHA256.txt`.
