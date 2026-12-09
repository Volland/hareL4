#!/usr/bin/env python3
"""IRP manifest check (openspec conformance, IRP Manifest).

Tests/irp/applicability.tsv must list every test of the W3C manifest (Tests/irp/manifest.xml) once,
with the manifest's conformance status, `yes` or `no`, and a reason for every `no`.
Usage: check_irp_manifest.py [DIR]   (default Tests/irp)
"""
import re
import sys
from pathlib import Path


# @tg: implements:: [[openspec:conformance#IRP Manifest]]
def main():
    root = Path(sys.argv[1] if len(sys.argv) > 1 else "Tests/irp")
    manifest = dict(re.findall(r'<test id="(\d+)" conformance="(\w+)"', (root / "manifest.xml").read_text()))
    errors = []
    seen = {}
    for n, line in enumerate((root / "applicability.tsv").read_text().splitlines(), 1):
        if not line or line.startswith("#"):
            continue
        cols = line.split("\t")
        if len(cols) != 4:
            errors.append(f"line {n}: expected 4 tab-separated columns")
            continue
        tid, status, applies, reason = cols
        if tid in seen:
            errors.append(f"line {n}: test {tid} is listed twice")
        seen[tid] = True
        if tid not in manifest:
            errors.append(f"line {n}: test {tid} is not in the manifest")
        elif status != manifest[tid]:
            errors.append(f"line {n}: test {tid} is {manifest[tid]} in the manifest, not {status}")
        if applies not in ("yes", "no"):
            errors.append(f"line {n}: applies must be yes or no")
        if applies == "no" and not reason.strip():
            errors.append(f"line {n}: test {tid} ({status}) is excluded without a reason")
    for tid in manifest:
        if tid not in seen:
            errors.append(f"test {tid} of the manifest is missing")
    for e in errors:
        print(e)
    applicable = sum(1 for l in (root / "applicability.tsv").read_text().splitlines() if "\tyes\t" in l)
    print(f"irp manifest: {len(manifest)} tests, {applicable} applicable, {len(errors)} errors")
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
