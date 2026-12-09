#!/usr/bin/env python3
"""Layering check (openspec verification-hygiene#Layering Enforced).

Every module under Harel/<Lib>/ (and the root Harel/<Lib>.lean) may import only the Harel
libraries its layer allows."""
import os
import re
import sys

ROOT = os.environ.get("HAREL_ROOT") or os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ALLOWED = {
    "Core": set(), "Xml": set(),
    "Termination": {"Core"}, "Native": {"Core"}, "Tape": {"Core"}, "System": {"Core"},
    "Scxml": {"Core", "Xml"},
    "Check": {"Core", "Native"}, "Dsl": {"Core", "Native", "Xml", "Scxml"},
    "Conformance": {"Core", "Termination", "Native", "Tape", "System", "Xml", "Scxml", "Check", "Dsl"},
}


# @tg: implements:: [[openspec:verification-hygiene#Layering Enforced]]
def main():
    errors = []
    base = os.path.join(ROOT, "Harel")
    for dirpath, _, files in os.walk(base):
        for fn in files:
            if not fn.endswith(".lean"):
                continue
            path = os.path.join(dirpath, fn)
            rel = os.path.relpath(path, base)
            lib = rel.split(os.sep)[0].removesuffix(".lean")
            if lib not in ALLOWED:
                errors.append(f"{rel}: not in a known library")
                continue
            with open(path) as f:
                for line in f:
                    m = re.match(r"\s*import\s+Harel\.(\w+)", line)
                    if m and m.group(1) != lib and m.group(1) not in ALLOWED[lib]:
                        errors.append(f"Harel/{rel}: Harel.{lib} may not import Harel.{m.group(1)}")
    for e in errors:
        print("FAIL", e)
    if errors:
        sys.exit(1)
    print("layering check: ok")


if __name__ == "__main__":
    main()
