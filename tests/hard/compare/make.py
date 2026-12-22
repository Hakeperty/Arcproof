#!/usr/bin/env python3
"""The mistakes of this collection written in Rust and in C, and what the compilers and checkers of those languages say.

Writes compare/NAME.rs, compare/NAME.c and the table compare/table.txt. Each mistake is written as a person would write it in that
language, not as badly as possible. Needs rustc, clippy-driver, gcc and clang. Set ARCPROOF to the arcproof program.
"""
import os
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ARCPROOF = os.environ.get("ARCPROOF", str(HERE.parents[2] / "target/release/arcproof"))

# Program in the collection: Rust, C.
CASES = {
"overflow/search_window_sum_bug": ("pub fn middle(low: i32, high: i32) -> i32 { (low + high) / 2 }",
    "int middle(int low, int high) { return (low + high) / 2; }"),
"overflow/quotient_bug": ("pub fn quotient(a: i32, b: i32) -> i32 {\n    if b == 0 { return 0; }\n    a / b\n}",
    "int quotient(int a, int b) {\n    if (b == 0) return 0;\n    return a / b;\n}"),
"overflow/remainder_bug": ("pub fn rest(a: i64, b: i64) -> i64 {\n    assert!(b != 0);\n    a % b\n}",
    "int64_t rest(int64_t a, int64_t b) {\n    if (b == 0) abort();\n    return a % b;\n}"),
"overflow/divisor_zero_bug": ("pub fn average(total: u32, items: u32) -> u32 { total / items }",
    "uint32_t average(uint32_t total, uint32_t items) { return total / items; }"),
"overflow/distance_from_zero_bug": ("pub fn size(x: i32) -> i32 { if x >= 0 { x } else { -x } }",
    "int size(int x) { return x >= 0 ? x : -x; }"),
"overflow/batch_transfer_bug": ("pub fn pay(balance: u64, receivers: u64, amount: u64) -> u64 {\n    let total = receivers * amount;\n    if total > balance { return balance; }\n    balance - total\n}",
    "uint64_t pay(uint64_t balance, uint64_t receivers, uint64_t amount) {\n    uint64_t total = receivers * amount;\n    if (total > balance) return balance;\n    return balance - total;\n}"),
"overflow/uptime_counter_bug": ("pub fn tick(hundredths: i32) -> i32 { hundredths + 1 }",
    "int tick(int hundredths) { return hundredths + 1; }"),
"overflow/level_time_bug": ("pub fn time(level: u8) -> u8 { level * 10 + 40 }",
    "uint8_t level_time(uint8_t level) { return level * 10 + 40; }"),
"overflow/ticket_bug": ("pub fn owed(credit: u32, bet: u32, win: u32) -> u32 { credit - bet + win }",
    "uint32_t owed(uint32_t credit, uint32_t bet, uint32_t win) { return credit - bet + win; }"),
"overflow/picture_bytes_bug": ("pub fn bytes(width: u32, height: u32) -> u32 {\n    if width > 32768 || height > 32768 { return 0; }\n    width * height * 4\n}",
    "uint32_t bytes(uint32_t width, uint32_t height) {\n    if (width > 32768 || height > 32768) return 0;\n    return width * height * 4;\n}"),
"convert/velocity_bug": ("pub fn packed(speed: i64) -> i16 { speed as i16 }",
    "int16_t packed(int64_t speed) { return speed; }"),
"convert/copy_length_bug": ("pub fn to_copy(wanted: i32, room: i32) -> u32 {\n    if wanted > room { return room as u32; }\n    wanted as u32\n}",
    "uint32_t to_copy(int wanted, int room) {\n    if (wanted > room) return room;\n    return wanted;\n}"),
"convert/mixed_compare_bug": ("pub fn below(balance: i32, limit: u32) -> bool { (balance as u32) < limit }",
    "bool below(int balance, uint32_t limit) { return balance < limit; }"),
"convert/two_bytes_swapped_bug": ("pub fn joined(high: u8, low: u8) -> u16 { u16::from(low) * 256 + u16::from(high) }",
    "uint16_t joined(uint8_t high, uint8_t low) { return (uint16_t)(low * 256 + high); }"),
"convert/digit_bug": ("pub fn digit(code: u8) -> u8 {\n    let v = code - b'0';\n    if v > 9 { 10 } else { v }\n}",
    "uint8_t digit(uint8_t code) {\n    int v = code - '0';\n    return v > 9 ? 10 : (uint8_t)v;\n}"),
"dates/year_length_1900_bug": ("pub fn days(year: i32) -> i32 { if year % 4 == 0 { 366 } else { 365 } }",
    "int days(int year) { return year % 4 == 0 ? 366 : 365; }"),
"dates/weekday_bug": ("pub fn weekday(days: i64) -> i64 { (days + 4) % 7 }",
    "int64_t weekday(int64_t days) { return (days + 4) % 7; }"),
"dates/deadline_2038_bug": ("pub fn deadline(now: i32, wait: i32) -> i32 { now + wait }",
    "int32_t deadline(int32_t now, int32_t wait) { return now + wait; }"),
"money/percent_first_bug": ("pub fn seven(cents: i64) -> i64 { cents / 100 * 7 }",
    "int64_t seven(int64_t cents) { return cents / 100 * 7; }"),
"safety/check_flag_bug": ("pub fn must_check(flag: u8) -> u8 { flag + 1 }",
    "uint8_t must_check(uint8_t flag) { flag++; return flag; }"),
"protocol/heartbeat_bug": ("pub fn answer(_received: u32, claimed: u16) -> u32 { u32::from(claimed) }",
    "uint32_t answer(uint32_t received, uint16_t claimed) { (void)received; return claimed; }"),
"protocol/part_inside_bug": ("pub fn inside(start: u32, length: u32, size: u32) -> bool { start + length <= size }",
    "bool inside(uint32_t start, uint32_t length, uint32_t size) { return start + length <= size; }"),
"logic/order_sign_bug": ("pub fn order(a: i32, b: i32) -> i32 { a - b }",
    "int order(int a, int b) { return a - b; }"),
"logic/fits_impossible_bug": ("pub fn answer(x: u32) -> u32 {\n    assert!(100 <= x);\n    assert!(x < 100);\n    0\n}",
    "uint32_t answer(uint32_t x) {\n    if (!(100 <= x)) abort();\n    if (!(x < 100)) abort();\n    return 0;\n}"),
}

# Noise that says nothing about the mistake: missing documents, headers, prototypes, line endings and the like.
C_NOISE = {"-Wmissing-prototypes", "-Wdeclaration-after-statement", "-Wunsafe-buffer-usage", "-Wpre-c23-compat", "-Wc++98-compat", "-Wpadded"}
R_NOISE = {"missing_docs", "must_use_candidate", "missing_const_for_fn", "missing_panics_doc"}


def run(*cmd):
    p = subprocess.run(cmd, capture_output=True, text=True, cwd=HERE)
    return p.stderr + p.stdout


def rust(cmd, file, *flags):
    text = run(cmd, "--edition=2021", "--crate-type=lib", "--emit=obj", "-O", "-o", "out.tmp", "--error-format=json", *flags, file)
    (HERE / "out.tmp").unlink()  # Fails when the code did not compile.
    found = set(re.findall(r'"code":\{"code":"([^"]+)"', text))
    return sorted(x.replace("clippy::", "") for x in found if x.replace("clippy::", "") not in R_NOISE)


def c(cmd, file, *flags):
    return sorted(set(re.findall(r"\[(-W[^\]=]+)", run(cmd, "-std=c17", "-O2", "-c", "-o", "/dev/null", *flags, file))) - C_NOISE)


def arc(text):
    file = HERE / "without.tmp"
    file.write_text(text)
    out = run(ARCPROOF, "check", file.name)
    file.unlink()
    return " ".join(sorted(set(re.findall(r": (AP\d+)", out)))) or "proven"


rows = [["mistake", "ArcProof", "same, no ensures", "rustc", "clippy", "clippy, pedantic", "clippy, arithmetic", "gcc -Wall -Wextra -fanalyzer", "gcc with -Wconversion -Wsign-conversion too", "clang -Weverything"]]
for name, (r, k) in CASES.items():
    stem = name.split("/")[1].removesuffix("_bug")
    arcp = (HERE.parent / (name + ".arcp")).read_text()
    why = re.search(r"^// Guards against: (.*)$", arcp, re.M)[1]
    (HERE / f"{stem}.rs").write_text(f"// {why}\n{r}\n")
    (HERE / f"{stem}.c").write_text(f"// {why}\n#include <stdbool.h>\n#include <stdint.h>\n#include <stdlib.h>\n{k}\n")
    rs, cs = f"{stem}.rs", f"{stem}.c"
    plain = rust("clippy-driver", rs)
    pedantic = [x for x in rust("clippy-driver", rs, "-Wclippy::pedantic", "-Wclippy::nursery") if x not in plain]
    strict = rust("clippy-driver", rs, "-Aclippy::all", "-Wclippy::arithmetic_side_effects", "-Wclippy::as_conversions")
    cells = [rust("rustc", rs), plain, pedantic, strict, c("gcc", cs, "-Wall", "-Wextra", "-fanalyzer"), c("gcc", cs, "-Wall", "-Wextra", "-fanalyzer", "-Wconversion", "-Wsign-conversion"), c("clang", cs, "-Weverything")]
    rows.append([stem, arc(arcp), arc("".join(l for l in arcp.splitlines(True) if not l.startswith("  ensures")))] + [", ".join(x) or "-" for x in cells])
wide = [max(len(r[i]) for r in rows) for i in range(len(rows[0]))]
text = "\n".join("  ".join(x.ljust(w) for x, w in zip(r, wide)).rstrip() for r in rows) + "\n"
text += """
"-" means that nothing was said about the mistake. Remarks about style, missing documents and prototypes are left out.
"same, no ensures": what ArcProof says when the `ensures` are taken away. "proven" there means that it finds the mistake only
because somebody wrote down what the function has to do.
The lint arithmetic_side_effects is about every + - * / % that can overflow. It says the same about the right versions.
Rust also checks sums while the program runs: always for / and %, and for + - * in debug builds. Release builds wrap around.
"""
(HERE / "table.txt").write_text(text)
print(text)
