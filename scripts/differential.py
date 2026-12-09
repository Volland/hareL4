#!/usr/bin/env python3
"""Replay a corpus of vertep recordings through harel-oracle (openspec conformance#vertep Migration Gate).

Usage: scripts/differential.py CORPUS_DIR [--variant appendixD|prose] [--json REPORT] [--baseline FILE]

CORPUS_DIR holds NAME.scxml and NAME.jsonl pairs (tools/vertep-records writes them). Each pair is
replayed with `harel-oracle --compare`; the outcome is `agree`, `differ` (a trace differs) or
`fail` (a record could not be replayed: tape mismatch, untranslatable request, import error).
Prints a summary and every non-agreeing document with its first message, and exits 1 unless
every document agrees.

With --baseline FILE (lines `name<TAB>outcome<TAB>category<TAB>reason`, `#` comments), the
documents it lists are known differences: the run exits 0 when every other document agrees and
every listed document still has its listed outcome. A listed document that now agrees, or fails
another way, is reported so the baseline is kept exact.
"""
import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ORACLE = os.path.join(ROOT, ".lake", "build", "bin", "harel-oracle")


def first_line(text):
    for line in text.splitlines():
        if line.strip():
            return line.strip()
    return ""


def run(corpus, name, variant):
    chart = os.path.join(corpus, name + ".scxml")
    records = os.path.join(corpus, name + ".jsonl")
    if os.path.getsize(records) == 0:
        return "empty", "no records (vertep did not start the session)"
    p = subprocess.run([ORACLE, "--chart", chart, "--records", records, "--compare", "--variant", variant],
                       capture_output=True, text=True, timeout=600)
    errors = [json.loads(l)["error"] for l in p.stdout.splitlines() if l.startswith('{"error"')]
    if p.returncode == 0:
        return "agree", ""
    if p.returncode == 3:
        return "fail", first_line(p.stderr)
    if errors:
        return "fail", errors[0].splitlines()[0]
    return "differ", "\n".join(p.stderr.strip().splitlines()[:3])


def load_baseline(path):
    known = {}
    with open(path) as f:
        for line in f:
            if line.strip() and not line.startswith("#"):
                name, outcome, category, reason = line.rstrip("\n").split("\t", 3)
                known[name] = (outcome, category, reason)
    return known


def main():
    args = sys.argv[1:]
    if not args:
        print(__doc__)
        sys.exit(3)
    corpus = args[0]
    variant = args[args.index("--variant") + 1] if "--variant" in args else "appendixD"
    names = sorted(f[:-6] for f in os.listdir(corpus) if f.endswith(".jsonl"))
    results = {}
    for n in names:
        results[n] = run(corpus, n, variant)
    counts = {}
    for outcome, _ in results.values():
        counts[outcome] = counts.get(outcome, 0) + 1
    for n, (outcome, msg) in results.items():
        if outcome != "agree":
            print(f"{outcome:7} {n}: {msg}")
    print("differential:", ", ".join(f"{k} {v}" for k, v in sorted(counts.items())), f"of {len(names)}")
    if "--json" in args:
        with open(args[args.index("--json") + 1], "w") as f:
            json.dump({n: {"outcome": o, "message": m} for n, (o, m) in results.items()}, f, indent=1)
    if "--baseline" not in args:
        sys.exit(0 if counts.get("agree", 0) == len(names) else 1)
    known = load_baseline(args[args.index("--baseline") + 1])
    bad = []
    for n, (outcome, _) in results.items():
        if n in known and known[n][0] != outcome:
            bad.append(f"baseline: {n} is {outcome}, listed as {known[n][0]} ({known[n][1]})")
        elif n not in known and outcome != "agree":
            bad.append(f"baseline: {n} is {outcome} and not listed")
    for n in known:
        if n not in results:
            bad.append(f"baseline: {n} is listed but not in the corpus")
    cats = {}
    for outcome, category, _ in known.values():
        cats[category] = cats.get(category, 0) + 1
    print("baseline:", ", ".join(f"{k} {v}" for k, v in sorted(cats.items())))
    for b in bad:
        print(b)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
