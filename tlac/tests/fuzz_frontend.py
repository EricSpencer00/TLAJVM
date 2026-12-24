#!/usr/bin/env python3
"""Differential fuzzing of the unproved front end against SANY and TLC.

Random constant expressions, with few parentheses and with bulleted junction lists, are evaluated by
tlac. Everything tlac *accepts* must be accepted by SANY and have the same value in TLC.

usage: fuzz_frontend.py TLAC_COMMAND [COUNT] [SEED]     (TLC_CP = classpath containing tla2tools)
"""
import os, random, re, shlex, subprocess, sys, tempfile

cmd = shlex.split(sys.argv[1])
count = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
rnd = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)

def paren(s): return f"({s})" if rnd.random() < 0.35 and "\n" not in s else s
def int_(d):
    r = rnd.random()
    if d == 0 or r < 0.2: return str(rnd.randint(0, 9))
    if r < 0.3: return paren("-" + int_(d - 1))
    if r < 0.5: return paren(f"{int_(d-1)} {rnd.choice(['%', chr(92)+'div'])} {rnd.randint(1, 5)}")
    if r < 0.6: return f"(IF {bool_(d-1)} THEN {int_(d-1)} ELSE {int_(d-1)})"
    if r < 0.65: return f"(LET k == {int_(d-1)} IN k + k)"
    return paren(f"{int_(d-1)} {rnd.choice('+-*')} {int_(d-1)}")
def set_(d):
    r = rnd.random()
    if r < 0.4: return f"{int_(d-1)}..{int_(d-1)}"
    if r < 0.8 or d < 2: return "{" + ", ".join(int_(0) for _ in range(rnd.randint(1, 3))) + "}"
    return paren(f"{set_(d-1)} {rnd.choice([chr(92)+'cup', chr(92)+'cap', chr(92)])} {set_(d-1)}")
def bool_(d):
    r = rnd.random()
    if d <= 0 or r < 0.1: return rnd.choice(["TRUE", "FALSE", "1 < 2", "3 = 4"])
    if r < 0.35: return paren(f"{int_(d-1)} {rnd.choice(['=', '#', '<', '>', '<=', '>=', '=<', '/='])} {int_(d-1)}")
    if r < 0.45: return paren(f"{int_(d-1)} {rnd.choice([chr(92)+'in', chr(92)+'notin'])} {set_(d)}")
    if r < 0.55: return paren("~" + bool_(d - 1))
    if r < 0.65: return f"({rnd.choice([chr(92)+'E', chr(92)+'A'])} k \\in {rnd.randint(0,2)}..{rnd.randint(1,4)} : {bool_(d-1).replace('3', 'k', 1)})"
    return paren(f"{bool_(d-1)} {rnd.choice(['/'+chr(92), chr(92)+'/', '=>', '<=>'])} {bool_(d-1)}")
def layout(d, col):
    """Bulleted list whose bullets start at column `col`; sometimes misindented on purpose."""
    op = rnd.choice(["/\\", "\\/"])
    lines = []
    for i in range(rnd.randint(1, 3)):
        c = col + (rnd.choice([-1, 1, 3]) if i and rnd.random() < 0.15 else 0)
        item = layout(d - 1, c + 3) if d > 0 and rnd.random() < 0.4 else bool_(2)
        lines.append((" " * c if i else "") + op + " " + item)
    return "\n".join(lines)

exprs = []
while len(exprs) < count:
    r = rnd.random()
    e = int_(4) if r < 0.4 else bool_(4) if r < 0.75 else " " * 8 + layout(2, 8)
    if len(e) < 400: exprs.append(e)

with tempfile.TemporaryDirectory() as d:
    open(f"{d}/in", "w").write("%%\n".join(e + "\n" for e in exprs))
    out = subprocess.run(cmd + ["--eval", f"{d}/in"], capture_output=True, text=True, check=True).stdout.split("\n")[:-1]
    assert len(out) == len(exprs), (len(out), len(exprs))
    bad = [(e, o) for e, o in zip(exprs, out) if "INTERNAL" in o]
    if bad: sys.exit(f"tlac disagrees with itself: {bad[0]}")
    acc = [(e, o) for e, o in zip(exprs, out) if not o.startswith("REJECT")]
    def tlc(items):
        """Values by index, or None if SANY rejects the module."""
        with open(f"{d}/Fuzz.tla", "w") as f:
            f.write("---- MODULE Fuzz ----\nEXTENDS Integers, TLC\n")
            for i, (e, _) in items: f.write(f"D{i} ==\n{e}\n")
            f.write("VARIABLE z\nInit == z = 0 " + " ".join(f"/\\ PrintT(<<{i}, D{i}>>)" for i, _ in items) + "\nNext == z' = z\n====\n")
        open(f"{d}/Fuzz.cfg", "w").write("INIT Init\nNEXT Next\n")
        r = subprocess.run(["java", "-Xss16m", "-cp", os.environ["TLC_CP"], "tlc2.TLC", "-workers", "1", "-nowarning", "Fuzz.tla"],
                           cwd=d, capture_output=True, text=True)
        if "Parsing or semantic analysis failed" in r.stdout: return None
        return {int(i): v for i, v in re.findall(r"^<<(\d+), (.*)>>$", r.stdout, re.M)}
    def check(items):
        got = tlc(items)
        if got is None or len(got) != len(items):
            if len(items) == 1: return [(items[0][1], "SANY/TLC error" if got is None else "TLC evaluation error")]
            h = len(items) // 2
            bad = check(items[:h])
            return bad if bad else check(items[h:])   # first failure is enough
        return [(it, got[i]) for i, it in items if got[i] != it[1]]
    bad = check(list(enumerate(acc)))
if bad:
    (e, o), t = bad[0]
    sys.exit(f"front end disagrees with TLA+ on:\n{e}\n  tlac: {o}\n  TLC:  {t}")
if len(acc) < count // 5: sys.exit("too few accepted expressions for a meaningful test")
print(f"front end: {len(acc)} accepted expressions agree with SANY/TLC; {count - len(acc)} rejected by tlac")
