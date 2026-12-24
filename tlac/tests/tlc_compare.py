#!/usr/bin/env python3
"""Compare the state graph explored by the generated Lean program with TLC's.

usage: tlc_compare.py SPEC.tla SPEC.cfg LEAN_GRAPH   (TLC_CP = classpath containing tla2tools)

This tests the unproved step, TLA+ text -> Lean. Action labels are compared up to the parameter and
case suffixes that tlac appends.
"""
import os, re, shutil, subprocess, sys, tempfile

tla, cfg, lean = sys.argv[1:4]
name = os.path.basename(tla)[:-4]
with tempfile.TemporaryDirectory() as d:
    shutil.copy(tla, d)
    # Safety graph only: liveness properties do not change it.
    keep, skip = [], False
    for line in open(cfg):
        w = line.split()
        if w and w[0] in ("PROPERTY", "PROPERTIES"): skip = True
        elif w and re.match(r"[A-Z_]{4,}$", w[0]): skip = False
        if not skip: keep.append(line)
    open(f"{d}/{name}.cfg", "w").writelines(keep)
    r = subprocess.run(["java", "-cp", os.environ["TLC_CP"], "tlc2.TLC", "-workers", "1", "-nowarning", "-deadlock",
                        "-dump", "dot,actionlabels", "g.dot", f"{name}.tla"], cwd=d, capture_output=True, text=True)
    if "No error has been found" not in r.stdout:
        sys.exit("TLC failed:\n" + r.stdout[-2000:])
    dot = open(f"{d}/g.dot").read()

def norm(label):
    vals = dict(re.findall(r"/\\ (\w+) = (.*)", label.replace("\\\\", "\\").replace("\\n", "\n").replace('\\"', '"')))
    # Model values print bare in TLC and quoted in Lean.
    return tuple(sorted((k, v.strip().strip('"')) for k, v in vals.items()))

nodes = {i: norm(l) for i, l in re.findall(r'^(-?\d+) \[label="((?:[^"\\]|\\.)*)"', dot, re.M)}
edges = {(nodes[a], l.split("(")[0], nodes[b]) for a, b, l in re.findall(r'^(-?\d+) -> (-?\d+) \[label="([^"]*)"', dot, re.M)}

def vec(s):
    return tuple(sorted((k, v.strip('"')) for k, v in (x.split("=", 1) for x in s.split(" "))))
ln, le = set(), set()
for line in open(lean):
    p = line.rstrip("\n").split("|")
    if p[0] == "N": ln.add(vec(p[1]))
    elif p[0] == "E": le.add((vec(p[1]), p[2], vec(p[3])))

labels = sorted({l for _, l, _ in edges}, key=len, reverse=True)
def base(l):
    return next((x for x in labels if l == x or l.startswith(x + "_")), l)
le = {(a, base(l), b) for a, l, b in le}
if set(nodes.values()) != ln:
    sys.exit(f"{name}: state sets differ: TLC only {list(set(nodes.values()) - ln)[:2]}, Lean only {list(ln - set(nodes.values()))[:2]}")
strip = lambda s: {(a, b) for a, _, b in s}
if strip(edges) != strip(le):
    sys.exit(f"{name}: transitions differ: TLC only {list(strip(edges) - strip(le))[:2]}, Lean only {list(strip(le) - strip(edges))[:2]}")
lab = "with equal action labels" if edges == le else "labels not comparable"
if len(ln) < 2 or not edges: sys.exit(f"{name}: vacuous graph")
print(f"{name}: identical graph in TLC and Lean: {len(ln)} states, {len(strip(edges))} transitions, {lab}")
