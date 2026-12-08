#!/usr/bin/env python3
"""Theorem and axiom check (openspec verification-hygiene).

For every capability listed in scripts/delivered-capabilities.txt, read
openspec/specs/<capability>/spec.md, split it into requirement blocks and

  * fail when a requirement that obligates a proof (the modal phrase from
    openspec/config.yaml) has no `Theorem:` line;
  * collect every `Theorem: `Name`` line, then ask Lean whether each name is a
    theorem and which axioms it depends on, failing on a missing name, a
    non-theorem, or any axiom other than propext, Quot.sound, Classical.choice.

Usage: python3 scripts/check_theorems.py   (run from the repository root, after `lake build`)
"""
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.environ.get("HAREL_ROOT") or os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PHRASE = "SHALL " + "prove"  # split so this file never matches itself
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
LIBS = ["Core", "Termination", "Native", "Tape", "System", "Xml", "Scxml", "Check", "Dsl", "Conformance"]


def delivered():
    path = os.path.join(ROOT, "scripts", "delivered-capabilities.txt")
    with open(path) as f:
        return [l.strip() for l in f if l.strip() and not l.startswith("#")]


def requirements(cap):
    path = os.path.join(ROOT, "openspec", "specs", cap, "spec.md")
    with open(path) as f:
        text = f.read()
    blocks = re.split(r"^### Requirement: ", text, flags=re.M)[1:]
    for b in blocks:
        title = b.splitlines()[0].strip()
        body = re.split(r"^#### Scenario:", b, flags=re.M)[0]
        yield title, body


# @tg: implements:: [[openspec:verification-hygiene#Theorem-Bound Requirements]]
# @tg: implements:: [[openspec:verification-hygiene#Axiom Hygiene]]
def main():
    errors = []
    names = []  # (capability, requirement, theorem)
    for cap in delivered():
        for title, body in requirements(cap):
            thms = re.findall(r"^Theorem: `([^`]+)`", body, flags=re.M)
            if PHRASE in body and not thms:
                errors.append(f"{cap}#{title}: proof-obligating requirement has no Theorem: line")
            names += [(cap, title, t) for t in thms]
    if names:
        lines = ["import Lean"] + [f"import Harel.{l}" for l in LIBS] + [
            "open Lean Elab Command",
            'elab "#harel_check_thm " id:ident : command => do',
            "  let n := id.getId",
            "  match (← getEnv).find? n with",
            '  | none => logInfo m!"HAREL MISSING {n}"',
            "  | some (.thmInfo _) =>",
            "    let axs ← liftCoreM (Lean.collectAxioms n)",
            '    logInfo m!"HAREL AXIOMS {n} {axs.toList}"',
            '  | some _ => logInfo m!"HAREL NOTTHM {n}"',
        ] + [f"#harel_check_thm {t}" for _, _, t in names]
        with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
            f.write("\n".join(lines) + "\n")
            tmp = f.name
        out = subprocess.run(["lake", "env", "lean", tmp], cwd=ROOT, capture_output=True, text=True)
        os.unlink(tmp)
        text = out.stdout + out.stderr
        if out.returncode != 0 and "HAREL" not in text:
            print(text)
            sys.exit("theorem check: Lean failed")
        where = {t: f"{c}#{r}" for c, r, t in names}
        for m in re.finditer(r"HAREL (MISSING|NOTTHM|AXIOMS) (\S+)(?: \[(.*?)\])?", text):
            kind, n, axs = m.group(1), m.group(2), m.group(3)
            req = where.get(n, "?")
            if kind == "MISSING":
                errors.append(f"{req}: theorem {n} does not exist")
            elif kind == "NOTTHM":
                errors.append(f"{req}: {n} is not a theorem")
            else:
                bad = [a.strip() for a in (axs or "").split(",") if a.strip() and a.strip() not in ALLOWED]
                if bad:
                    errors.append(f"{req}: theorem {n} uses forbidden axioms {bad}")
                else:
                    print(f"ok  {n}")
        seen = set(re.findall(r"HAREL \w+ (\S+)", text))
        for _, _, t in names:
            if t not in seen:
                errors.append(f"{where[t]}: theorem {t} was not checked")
    for e in errors:
        print("FAIL", e)
    if errors:
        sys.exit(1)
    print(f"theorem check: {len(names)} theorems ok")


if __name__ == "__main__":
    main()
