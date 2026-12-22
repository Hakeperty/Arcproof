#!/usr/bin/env python3
"""Writes the programs in stress/: the same idea at growing sizes, NAME_SIZE.arcp. Those with
"bug" in the name are wrong in one place, and have to be refused at every size.

Run it again after a change here. The times are measured by tests/hard.rs.
"""
from pathlib import Path

DIR = Path(__file__).resolve().parent / "stress"


def write(name, size, about, text, gap=None):
    expect = "refused AP0303" if "bug" in name else "proven"
    head = f"// {about}\n// Size {size}.\n// expect: {expect}\n"
    if gap:
        head += f"// known gap: AP0390, {gap}\n"
    (DIR / f"{name}_{size:03}.arcp").write_text(head + text.strip() + "\n")


def flags(n, extra=0):
    """Many yes/no values as inputs."""
    return ", ".join(f"c{i}: bool" for i in range(n))


def branches(n):
    body = "".join(f"  if x > {i * 7} {{ t = t + 1; }}\n" for i in range(n))
    return f"fn count(x: i32) -> (r: i32)\n  ensures 0 <= r and r <= {n}\n{{\n  let mut t = 0;\n{body}  return t;\n}}"


def branches_bug(n):
    return branches(n).replace(f"r <= {n}", f"r <= {n - 1}")


def branches_exact(n):
    body = "".join(f"  if c{i} {{ t = t + {i + 1}; }} else {{ t = t - {i + 1}; }}\n" for i in range(n))
    total = n * (n + 1) // 2
    return f"fn walk({flags(n)}) -> (r: i32)\n  ensures {-total} <= r and r <= {total}\n  ensures (r + {total}) % 2 == 0\n{{\n  let mut t: i32 = 0;\n{body}  return t;\n}}"


def nested(n):
    body = "".join("  " * (i + 1) + f"if x > {i * 3} {{\n" for i in range(n))
    body += "  " * (n + 1) + f"return x - {n * 3 - 3};\n"
    body += "".join("  " * (i + 1) + "}\n" for i in reversed(range(n)))
    return f"fn deep(x: i32) -> (r: i32)\n  ensures r >= 0\n  ensures x > {n * 3 - 3} implies r > 0\n{{\n{body}  return 0;\n}}"


def long_sum(n):
    names = [f"a{i}" for i in range(n)]
    need = "".join(f"  requires 0 <= {a} and {a} <= 1000\n" for a in names)
    return f"fn sum({', '.join(a + ': i32' for a in names)}) -> (r: i32)\n{need}  ensures 0 <= r and r <= {n * 1000}\n  ensures r >= {names[-1]}\n{{ return {' + '.join(names)}; }}"


def rest_chain(n):
    lets = "".join(f"  let r{i + 1} = (r{i} * 10 + d{i}) % 97;\n" for i in range(n))
    need = "".join(f"  requires 0 <= d{i} and d{i} <= 9\n" for i in range(n))
    whole = " + ".join([f"r0 * {10 ** n}"] + [f"d{i} * {10 ** (n - 1 - i)}" for i in range(n)])
    return f"fn rest(r0: i64, {', '.join(f'd{i}: i64' for i in range(n))}) -> (r: i64)\n  requires 0 <= r0 and r0 < 97\n{need}  ensures r == ({whole}) % 97\n{{\n{lets}  return r{n};\n}}"


def divide_chain(n):
    steps = "".join(f"  let q{i + 1} = q{i} / 3;\n" for i in range(n))
    return f"fn thirds(q0: i64) -> (r: i64)\n  requires 0 <= q0\n  ensures r == q0 / {3 ** n}\n{{\n{steps}  return q{n};\n}}"


def floor(n):
    return f"fn floor(f: i32) -> (r: i32)\n  ensures r * {n} <= f and f - r * {n} < {n}\n{{\n  let q = f / {n};\n  if f % {n} < 0 {{ return q - 1; }}\n  return q;\n}}"


def products(n):
    names = [(f"x{i}", f"y{i}") for i in range(n)]
    need = "".join(f"  requires 0 <= {a} and {a} <= 100 and 0 <= {b} and {b} <= 100\n" for a, b in names)
    return f"fn dot({', '.join(f'{a}: i32, {b}: i32' for a, b in names)}) -> (r: i32)\n{need}  ensures 0 <= r and r <= {n * 10000}\n{{ return {' + '.join(f'{a} * {b}' for a, b in names)}; }}"


def power(n):
    return f"fn power(x: i64) -> (r: i64)\n  requires 0 <= x and x <= 5\n  ensures r <= {5 ** n}\n{{ return {' * '.join(['x'] * n)}; }}"


def pigeons(n):
    """n + 1 pigeons in n holes: two have to share."""
    names = [f"p{i}" for i in range(n + 1)]
    need = "".join(f"  requires 1 <= {p} and {p} <= {n}\n" for p in names)
    pairs = " or ".join(f"{a} == {b}" for i, a in enumerate(names) for b in names[i + 1:])
    return f"fn share({', '.join(p + ': i32' for p in names)}) -> (yes: bool)\n{need}  ensures yes\n{{ return {pairs}; }}"


def odd_flags(n):
    """Whether an odd number of flags is set, from the left and from the right."""
    left = right = "c0"
    a = "".join(f"  let a{i} = {'c0' if i == 1 else f'a{i - 1}'} != c{i};\n" for i in range(1, n))
    b = "".join(f"  let b{n - 1 - i} = {f'c{n - 1}' if i == 1 else f'b{n - i}'} != c{n - 1 - i};\n" for i in range(1, n))
    return f"fn same({flags(n)}) -> (yes: bool)\n  ensures yes\n{{\n{a}{b}  return a{n - 1} == b0;\n}}"


NETS = {3: [(0, 1), (1, 2), (0, 1)], 4: [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)],
        5: [(0, 3), (1, 4), (0, 2), (1, 3), (0, 1), (2, 4), (1, 2), (3, 4), (2, 3)],
        6: [(0, 5), (1, 3), (2, 4), (1, 2), (3, 4), (0, 3), (2, 5), (0, 1), (2, 3), (4, 5), (1, 2), (3, 4)]}


def sort_net(n):
    """Sorts n numbers by swaps, and says whether they are in order."""
    lets = "".join(f"  let mut s{i} = x{i};\n" for i in range(n))
    swaps = "".join(f"  if s{a} > s{b} {{ let h{k} = s{a}; s{a} = s{b}; s{b} = h{k}; }}\n" for k, (a, b) in enumerate(NETS[n]))
    order = " and ".join(f"s{i} <= s{i + 1}" for i in range(n - 1))
    return f"fn sorted({', '.join(f'x{i}: i32' for i in range(n))}) -> (yes: bool)\n  ensures yes\n{{\n{lets}{swaps}  return {order};\n}}"


def calls(n):
    out = "fn f0(x: i32) -> (r: i32)\n  requires 0 <= x and x <= 1000\n  ensures x <= r and r <= x + 1\n{\n  if x < 1000 { return x + 1; }\n  return x;\n}\n"
    for i in range(1, n):
        out += f"fn f{i}(x: i32) -> (r: i32)\n  requires 0 <= x and x <= 1000\n  ensures x <= r and r <= x + {i + 1}\n{{ return f{i - 1}(x) + {1 if i else 0}; }}\n"
    return out


def tables(n):
    body = "".join(f"  if x < {(i + 1) * 100} {{ return x * {i % 9 + 1} / 10 + {i}; }}\n" for i in range(n))
    return f"fn price(x: i32) -> (r: i32)\n  requires 0 <= x and x <= 100000\n  ensures 0 <= r and r <= x + {n}\n{{\n{body}  return x;\n}}"


def pigeons_bug(n):
    """As many pigeons as holes: everybody can have one."""
    return pigeons(n).replace(f"1 <= p{n} and p{n} <= {n}", f"1 <= p{n} and p{n} <= {n + 1}")


COINS = [7, 11, 13, 17, 19, 23, 29, 31]


def exact_sum(n):
    """All coins are even, so an odd amount can never be reached."""
    names = [f"n{i}" for i in range(n)]
    terms = " + ".join(f"{a} * {6 * c}" for a, c in zip(names, COINS))
    need = "".join(f"  requires 0 <= {a} and {a} <= 50\n" for a in names)
    return f"fn never({', '.join(a + ': i32' for a in names)}) -> (yes: bool)\n{need}  ensures yes\n{{ return {terms} != 3001; }}"


SEARCH = "the number of cases grows too fast"
APART = "f / n and f % n get two separate quotients, and the number of cases grows with n"
FAMILIES = [
    ("branches", branches, "Many `if`s in a row that each add one.", [10, 20, 40, 80, 160], {}),
    ("branches_bug", branches_bug, "Many `if`s in a row, and a promise that is one too low.", [10, 40, 160], {}),
    ("flags_sum", branches_exact, "Many `if`s in a row on separate flags, and a promise about the exact rest of the sum.", [4, 8, 12, 16, 20, 24], {20: SEARCH, 24: SEARCH}),
    ("nested", nested, "`if`s inside each other.", [10, 20, 40, 80], {}),
    ("long_sum", long_sum, "One long sum.", [10, 25, 50, 90], {}),
    ("rest_chain", rest_chain, "The rest by 97 taken after every digit, against once at the end.", [2, 4, 6, 8, 12], {6: SEARCH, 8: SEARCH, 12: SEARCH}),
    ("divide_chain", divide_chain, "Dividing by 3 again and again, against dividing once.", [2, 4, 8, 16, 30], {16: SEARCH, 30: SEARCH}),
    ("floor", floor, "Rounding down with f / n and f % n. Size is n.", [10, 100, 1000, 10000, 65536], {65536: APART}),
    ("products", products, "A sum of products of two inputs.", [2, 4, 8, 16], {}),
    ("power", power, "One number multiplied with itself again and again.", [2, 3, 4, 5, 6, 8], {}),
    ("pigeons", pigeons, "One more pigeon than there are holes.", [3, 4, 5, 6, 7], {}),
    ("pigeons_bug", pigeons_bug, "One hole more, for the last pigeon only, so that nobody has to share.", [3, 5, 7], {}),
    ("odd_flags", odd_flags, "Counting flags from the left and from the right.", [4, 8, 12, 16], {}),
    ("sort_net", sort_net, "Numbers put in order by a fixed row of swaps.", [3, 4, 5, 6], {}),
    ("calls", calls, "Functions that each call the one before.", [10, 40, 160, 320], {}),
    ("table", tables, "A long price table with an early return in every line.", [10, 40, 80, 160], {}),
    ("exact_sum", exact_sum, "An odd amount from even coins, with more and more kinds of coins.", [2, 4, 8], {}),
]

if __name__ == "__main__":
    DIR.mkdir(exist_ok=True)
    for old in DIR.glob("*.arcp"):
        old.unlink()
    for name, make, about, sizes, gaps in FAMILIES:
        for size in sizes:
            write(name, size, about, make(size), gaps.get(size))
