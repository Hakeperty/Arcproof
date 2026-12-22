#!/usr/bin/env python3
"""Works out what each program in this folder has to print, and writes it beside the program as NAME.out.

It does not read or run the programs. The numbers come from Python's own whole numbers, which have no size limit, from its
calendar, and from its fractions. Where a program takes a short way, this file takes a different one.

  python3 expected.py          writes the files
  python3 expected.py --check  only says which ones differ
"""
import sys
from datetime import date, timedelta
from fractions import Fraction as F
from math import floor, ceil, isqrt, trunc
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = {}


def show(x):
    if isinstance(x, bool):
        return "true" if x else "false"
    assert isinstance(x, (int, str)), x
    return str(x)


def one(name, *values):
    """One line for each value."""
    OUT[name] = "".join(show(v) + "\n" for v in values)


def row(name, *values):
    """All values on one line, with spaces."""
    OUT[name] = " ".join(map(show, values)) + "\n"


def lines(name, *rows):
    """Each row is a list of pieces that are put directly after each other."""
    OUT[name] = "".join("".join(map(show, r)) + "\n" for r in rows)


def sp(*xs):
    return " ".join(map(show, xs))


I32 = (-2**31, 2**31 - 1)


def keep(x, lo, hi):
    return max(lo, min(hi, x))


def near(x):
    """To the nearest whole number, halves away from zero."""
    x = F(x)
    return floor(x + F(1, 2)) if x >= 0 else -floor(-x + F(1, 2))


# overflow
one("overflow/search_window", floor(F(0 + 10, 2)), (2147483640 + 2147483647) // 2, (2147483645 + 2147483647) // 2 + 1)
one("overflow/quotient", trunc(F(7, -2)), trunc(F(-7, 2)), 0, I32[1], I32[0])
one("overflow/distance_from_zero", 2**31, 1, 2**31 - 1)
one("overflow/batch_transfer", 1000 - 3 * 300, 1000, 1000)
one("overflow/repeat_text", 35, 65536 * 65535, 0)
one("overflow/uptime_counter", 1, 2**31 - 1, 0)
one("overflow/level_time", 50, 250, 250)
one("overflow/ticket", 300, 180, 225)
one("overflow/segments", 65535, 40000)
one("overflow/triangle", True, False, True)
one("overflow/picture_bytes", 1920 * 1080 * 4, 2**30, 0)
row("overflow/depth_counter", 200, 200, 0, 0)

# convert
one("convert/velocity", 20000, 32767, -32768)
one("convert/copy_length", 0, 64, 64)
one("convert/mixed_compare", -1 < 10, 10 < 10, 2147483647 < 4294967295)
one("convert/last_group", 2**63 - 1 + 2**63, 5, 0)
one("convert/low_half", max(65536 & 65535, 1), max(131071 & 65535, 70000 & 65535))
row("convert/signed_byte", *[int.from_bytes([x], "big", signed=True) for x in (0, 127, 128, 255)])
one("convert/two_bytes", *[int.from_bytes(x, "big") for x in (b"\xff\xff", b"\x01\x02")])
row("convert/digit", 0, 9, 10, 10)

# dates
length = lambda y: (date(y + 1, 1, 1) - date(y, 1, 1)).days
sunday = lambda d: d.isoweekday() % 7
row("dates/year_length", *map(length, (1900, 2000, 2023, 2024)))
one("dates/one_year_later", 28, 28, 31)
row("dates/count_down_years", 0, 1, 1)
row("dates/weekday", *[sunday(date(1970, 1, 1) + timedelta(n)) for n in (0, -1, -5, 20809)])
row("dates/clock_face", 12, 12, 1, 11)
row("dates/night_shift", 8 * 60, 8 * 60, 0)
one("dates/deadline_2038", 1147483648 + 10**9, 2**31)
row("dates/day_of_year", *[d.timetuple().tm_yday for d in (date(2024, 3, 1), date(2023, 3, 1), date(2024, 12, 31))])

# money
row("money/share_any", floor(F(1000, 3)), 0, floor(F(999999999, 7)))
row("money/nearest", *[near(F(x, 1000)) for x in (1499, 1500, -1499, -1501)])
row("money/half_to_even", *[round(F(x, 10)) for x in (25, 35, 26, 24, 45)])
row("money/tax_inside", floor(F(12100 * 100, 121)), 9999 - floor(F(9999 * 100, 121)), True)
row("money/round_trip", *[floor(floor(x * F(107, 100)) / F(107, 100)) for x in (1, 100, 12345)])
row("money/interest", floor(100000 * F(250, 10000)), 10**12, floor(3 * F(3333, 10000)))
row("money/discount", 1999 - floor(F(1999, 4)) - 500, 0, max(0, 1999 - 199 - 1900))

# safety
row("safety/check_flag", 1, 1)
row("safety/thrust", *[trunc(x * F(4448, 1000)) for x in (1000, -250, 1)])
row("safety/dose", min(10000, 70 * 150), min(10000, 120 * 150), floor(F(32, 10) * 15))
row("safety/braking", *[v + ceil(F(v * v, 10)) for v in (0, 14, 28, 100)])
row("safety/fuel", *[l * F(8, 10) >= k for l, k in ((20088, 16070), (20087, 16070), (12598, 22300))])
row("safety/two_sensors", 1000, -1, -1)

# protocol
row("protocol/heartbeat", 21, 0, 0, 0)
row("protocol/part_inside", 4294967295 + 2 <= 100, 98 + 2 <= 100, 99 + 2 <= 100)
row("protocol/later_number", *[0 < (b - a) % 2**32 < 2**31 for a, b in ((5, 6), (6, 5), (4294967295, 3), (3, 4294967295))])
row("protocol/next_place", 1, 0, 0, 0, 0)
row("protocol/waiting", (5 - 2) % 8, (2 - 5) % 8, 0)
row("protocol/pieces", *[ceil(F(a, b)) for a, b in ((3000, 1500), (3001, 1500), (0, 1500), (1, 1))])
row("protocol/fragment", 185 * 8 + 1480, 65535, 0)
row("protocol/new_bytes", *[len([i for i in range(a, b) if i >= 100]) for a, b in ((100, 150), (40, 60), (90, 150))])
row("protocol/character_length", len("A".encode()), len("é".encode()), 0, len("€".encode()), len("😀".encode()), 0)

# logic
row("logic/order_sign", -1, 1, 0)
row("logic/middle_of_three", *[sorted(x)[1] for x in ((1, 2, 3), (3, 1, 2), (2, 3, 1), (5, 5, 1))])
row("logic/overlap", *[bool(set(range(a, b)) & set(range(c, d))) for a, b, c, d in ((9, 10, 10, 11), (9, 12, 10, 11), (10, 11, 9, 12))])
row("logic/fence", *[len(range(0, n + 1, 100)) for n in (1000, 1050, 0)])
row("logic/hand_game", 0, 1, 2, 1)
row("logic/wrong_contract", 8)  # Wrong on purpose: the smaller one is 3.
row("logic/two_ways_join", 0 + 1 + 5, 10 + 1 + 0)
row("logic/either_not_both", True ^ True, True ^ False, False ^ False)

# solver
row("solver/checksum_step", 123456789 % 97)


# large/calendar. Python's calendar knows only the years 1 to 9999, which is enough here.
def exists(y, m, d):
    try:
        date(y, m, d)
        return True
    except ValueError:
        return False


days = lambda *d: (date(*d) - date(1970, 1, 1)).days
after = date(1999, 12, 31) + timedelta(1)
lines("large/calendar",
      ["1900-02-29 ", exists(1900, 2, 29), ", 2000-02-29 ", exists(2000, 2, 29), ", 2023-04-31 ", exists(2023, 4, 31)],
      ["days ", sp(days(1970, 1, 1), days(2000, 3, 1), days(1969, 12, 31), days(3000, 12, 31))],
      ["weekdays ", sp(sunday(date(1969, 7, 20)), sunday(date(2024, 2, 29)), sunday(date(1600, 1, 1)))],
      ["after 1999-12-31 comes ", after.year, "-", after.month, "-", after.day],
      ["a year after 2012-02-29: day ", 28],
      ["day 60 is in month ", (date(2023, 1, 1) + timedelta(59)).month, " or ", (date(2024, 1, 1) + timedelta(59)).month],
      [sp(True, True)])


# large/checksum, on the digits as text.
def luhn(text):
    odd = [int(c) for c in text[::-1][::2]]
    even = [sum(map(int, str(2 * int(c)))) for c in text[::-1][1::2]]
    return (sum(odd) + sum(even)) % 10 == 0


def ean(text):
    return next(d for d in range(10) if (sum(int(c) * (1 + 2 * (i % 2)) for i, c in enumerate(text)) + d) % 10 == 0)


def isbn10(text):
    return next(d for d in range(11) if (sum(int(c) * (10 - i) for i, c in enumerate(text)) + d) % 11 == 0)


def adler(data):
    import zlib
    return zlib.adler32(data)


account = 321428291234569876543216
lines("large/checksum",
      ["card ", sp(luhn("4539148803436467"), luhn("4539148803436468"), False)],
      ["book ", ean("978030640615")],
      ["old book ", sp(isbn10("030640615"), isbn10("080442957"))],
      ["account ", account % 97, " ", account % 97 == 1, " digits ", sp(98 - 96, 98 - 0)],
      ["bytes ", sp(adler(b"hello"), adler(b"\xff" * 5))],
      [sp(True, True, 0)])

# large/chess, by listing every square that a piece can reach.
LINE = [(1, 0), (0, 1), (-1, 0), (0, -1)]
SLOPE = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
JUMP = [(1, 2), (2, 1), (2, -1), (1, -2), (-1, -2), (-2, -1), (-2, 1), (-1, 2)]
board = {(c, r) for c in range(8) for r in range(8)}


def reach(kind, c, r):
    if kind == 1:
        go = {(c + a, r + b) for a, b in LINE + SLOPE}
    elif kind == 5:
        go = {(c + a, r + b) for a, b in JUMP}
    elif kind == 6:
        go = ({(c, r + 1)} if r >= 1 else set()) | ({(c, 3)} if r == 1 else set())
    else:
        ways = {2: LINE + SLOPE, 3: LINE, 4: SLOPE}[kind]
        go = {(c + a * n, r + b * n) for a, b in ways for n in range(1, 8)}
    return go & board


def king_way(start, end):
    seen, n = {start}, 0
    while end not in seen:
        seen |= set().union(*(reach(1, *s) for s in seen))
        n += 1
    return n


may = lambda k, a, b, c, d: (c, d) in reach(k, a, b)
lines("large/chess",
      ["king ", sp(may(1, 4, 0, 5, 1), may(1, 4, 0, 6, 0), may(1, 4, 0, 4, 0), may(1, 7, 7, 8, 7))],
      ["queen ", sp(may(2, 0, 0, 7, 7), may(2, 0, 0, 7, 6)), " rook ", may(3, 0, 0, 0, 7), " bishop ", may(4, 2, 0, 5, 3)],
      ["knight ", sp(may(5, 1, 0, 2, 2), may(5, 1, 0, 3, 1), may(5, 1, 0, 3, 2), may(5, 1, 0, -1, 1))],
      ["pawn ", sp(may(6, 4, 1, 4, 3), may(6, 4, 2, 4, 4), may(6, 4, 2, 4, 3), may(6, 4, 3, 4, 2))],
      ["squares ", sp([(c, r) for r in range(8) for c in range(8)].index((4, 3)), *[(c, r) for r in range(8) for c in range(8)][28], True), " colours ", sp(0, 1)],
      ["king moves ", sp(king_way((0, 0), (7, 3)), king_way((4, 4), (4, 4)))],
      ["jumps ", sp(*[len(reach(5, *s)) for s in ((0, 0), (1, 0), (1, 1), (3, 3))]), " queens ", sp(may(2, 0, 0, 1, 2), may(2, 0, 0, 2, 2))])


# large/dose
def dose(grams, per_kilo, factor, one, day, given):
    return min(floor(floor(F(grams, 1000) * per_kilo) * F(factor)), one, day - given)


adult = dose(70000, 15000, 1, 10**6, 4 * 10**6, 0)
liquid = floor(F(adult, 10000) * 100)
rate = lambda h, minutes: (lambda x: x if x <= 9999 else 0)(floor(F(h, 10) / F(minutes, 60)))
lines("large/dose",
      ["weight ", sp(0, 1, floor(F(154) * F("453.592")))],
      ["adult ", adult, ", weak kidneys ", dose(50000, 15000, "0.75", 10**6, 4 * 10**6, 0), ", too soon ", 0],
      ["child ", dose(7500, 15000, 1, 10**6, 450000, 0), ", last of the day ", dose(7500, 15000, 1, 10**6, 450000, 400000), ", odd ", 0],
      ["liquid ", liquid, ", pump ", sp(rate(liquid, 15), rate(liquid, 1), rate(100000, 1))],
      ["start ", sp(False, True, True)])

# large/elevator
lines("large/elevator",
      ["floors ", sp(1, 2, 3, 3)],
      ["too heavy ", 5, ", open ", 5, ", down ", 39],
      ["doors ", sp(True, False, True, False)],
      ["phases ", sp(1, 1, 2, 0), "; lights ", sp(1, 0)],
      [sp(True, True, True)])

# large/fixed_point, with exact fractions.
ONE = 65536
value = lambda f: F(f, ONE)
kept = lambda x: keep(x, *I32)
product = lambda a, b: kept(trunc(value(a) * value(b) * ONE))
divided = lambda a, b: kept(trunc(value(a) / value(b) * ONE))


def height(speed, time):
    return max(0, trunc(value(speed) * value(time) * ONE) - 5 * trunc(value(time)**2 * ONE))


lines("large/fixed_point",
      ["whole ", -3 * ONE, " floor ", sp(*[floor(value(f)) for f in (-1, 65535, -65536)]), " nearest ", sp(*[near(value(f)) for f in (98304, -98304, I32[1])])],
      ["fraction ", sp(*[int((value(f) - floor(value(f))) * ONE) for f in (98304, -1)])],
      ["plus ", sp(kept(I32[1] + 1), -200), " minus ", kept(I32[0] - 1)],
      ["times ", sp(product(98304, 98304), product(300 * ONE, 300 * ONE), product(-98304, 32768))],
      ["over ", sp(divided(65536, 196608), I32[1], I32[0], divided(I32[0], -1))],
      ["absolute ", sp(I32[1], 7)],
      ["between ", sp(500, 50), " smooth ", sp(trunc(F(800, 8)), 800 + trunc(F(-800, 8)))],
      ["bar ", sp(*[keep(floor(value(f) * 10), 0, 10) for f in (-5, 32768, 65535, 70000)]), " height ", sp(height(655360, 65536), height(655360, 655360))],
      ["root ", sp(*map(isqrt, (0, 15, 16, 255)))])

# large/loan
interest = lambda b, r: near(F(b) * F(r, 10000) / 12)


def after_months(b, r, p, n):
    paid = 0
    for _ in range(n):
        extra = interest(b, r)
        paid += extra
        if p > extra:
            b = max(0, b + extra - p)
    return b, paid


def grown(b, n):
    for _ in range(n):
        b += near(F(b * 3, 100))
    return b


lines("large/loan",
      ["interest ", sp(interest(1000000, 599), interest(1, 3600), interest(999999999, 3600))],
      ["can finish ", sp(10000 > interest(1000000, 1200), 10001 > interest(1000000, 1200))],
      ["after a month ", sp(after_months(1000000, 599, 50000, 1)[0], after_months(30000, 599, 50000, 1)[0], after_months(1000000, 1200, 9000, 1)[0])],
      ["after half a year ", sp(after_months(1000000, 599, 50000, 6)[0], after_months(250000, 1999, 50000, 6)[0])],
      ["interest in half a year ", after_months(1000000, 599, 50000, 6)[1]],
      ["unpaid ", sp(grown(10**9, 3), grown(17, 3)), " last ", sp(True, False)],
      ["late fees ", sp(0, *[min(p, keep(floor(F(p, 50)), 1500, 10000)) for p in (50000, 900000, 700)])],
      ["months ", sp(ceil(F(1000000, 50000)), ceil(F(1000001, 50000)))],
      ["paid out ", sp(1000000 - max(2500, floor(1000000 * F(15, 1000))), 50000 - 2500, 100 + 1 - 2)])

# large/number_reader, from the characters themselves.
lines("large/number_reader",
      ["whole ", sp(int("123"), -1, -1, -1)],
      ["signed ", sp(int("-42"), 1000000, int("+99999"), 1000000)],
      ["port ", sp(int("65535"), 0, 0, int("80"))],
      ["part ", sp(int("255"), -1, -1, int("0"))],
      ["hex ", sp(int("fF", 16), int("09", 16), -1)],
      ["cents ", sp(*[int(F(x) * 100) for x in ("12.5", "12.50", "12.05", "12")], -1)],
      ["digits ", sp(*map(ord, "407"), True)])

# large/packet
import ipaddress
total = sum((17664, 60, 7238, 16384, 16390))
while total > 65535:
    total = (total & 65535) + (total >> 16)
net = ipaddress.ip_network("10.0.0.0/8")
lines("large/packet",
      ["content ", sp(60 - 20, 0, 0, 60 - 15 * 4)],
      ["problems ", sp(1, 2, 3, 4, 5, 0)],
      ["piece ", sp(((32 << 8 | 185) & 0x1FFF) << 3, True, 2960, 0, 0)],
      ["new ", sp(len(range(1480, 2000)), 0), " options ", sp(21, 24, 23, 24)],
      ["inside ", sp(False, True), " sum ", total, " hop ", sp(0, 63)],
      ["piece size ", sp(max(n for n in range(0, 1481, 8)), max(n for n in range(0, 9, 8)))],
      ["net ", sp(ipaddress.ip_address("10.1.2.3") in net, ipaddress.ip_address("11.0.0.0") in net, ipaddress.ip_address(4294967295) in ipaddress.ip_network("255.255.255.0/24"))])


# large/payroll
def pay(minutes, wage):
    return floor(F(min(minutes, 9600) + max(0, minutes - 9600) * F(3, 2)) * wage / 60)


def tax(income):
    steps = [(1200000, 4000000, F(20, 100)), (4000000, 9000000, F(35, 100)), (9000000, 10**12, F(45, 100))]
    return floor(sum(max(0, min(income, to) - start) * part for start, to, part in steps))


health = lambda p: near(min(p, 650000) * F(935, 10000))
family = lambda n, p: max(0, n * 25000 - floor(F(max(0, p - 500000), 10)))


def month(minutes, wage, children, tenths):
    p = pay(minutes, wage)
    return max(0, p - floor(F(tax(p * 12), 12)) - health(p) - floor(F(p * tenths, 1000)) + family(children, p))


lines("large/payroll",
      ["gross ", pay(9600, 2500), ", with overtime ", pay(10201, 2500)],
      ["tax ", sp(tax(1200001), tax(4000000), tax(9000000), tax(12345678))],
      ["month tax ", floor(F(tax(4800000), 12)), ", insurance ", sp(health(400000), health(900000))],
      ["allowance ", sp(family(2, 400000), family(2, 800000), family(2, 2000000))],
      ["paid ", sp(month(9600, 2500, 2, 50), month(0, 1000, 0, 150), month(18000, 50000, 12, 0))],
      ["debt ", sp(0, 500, min(90000, floor(F(100001, 2))))],
      ["split ", floor(12345 * F(33, 100)), " ", True])

bad = 0
for name, text in OUT.items():
    file = HERE / (name + ".out")
    assert (HERE / (name + ".arcp")).exists(), name
    if "--check" in sys.argv:
        if not file.exists() or file.read_text() != text:
            bad += 1
            print("differs:", name)
    else:
        file.write_text(text)
print(len(OUT), "outputs", "checked" if "--check" in sys.argv else "written")
sys.exit(bad > 0)
