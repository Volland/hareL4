#!/usr/bin/env bash
# Toolchain, dependency, target and licence policy (openspec verification-hygiene).
set -euo pipefail
cd "${HAREL_ROOT:-$(dirname "$0")/..}"
fail() { echo "FAIL $*"; exit 1; }
# @tg: implements:: [[openspec:verification-hygiene#Toolchain Policy]]
tc=$(cat lean-toolchain)
[[ "$tc" =~ ^leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+$ ]] || fail "lean-toolchain '$tc' is not a stable release"
python3 -c 'import json,sys; p=json.load(open("lake-manifest.json"))["packages"]; sys.exit(1 if p else 0)' \
  || fail "lake-manifest.json lists packages"
grep -Eq 'require ' lakefile.lean && fail "lakefile.lean has a require"
want="Harel.Check Harel.Conformance Harel.Core Harel.Dsl Harel.Native Harel.Scxml Harel.System Harel.Tape Harel.Termination Harel.Xml"
got=$(grep -o 'lean_lib «[^»]*»' lakefile.lean | sed 's/lean_lib «\(.*\)»/\1/' | sort | tr '\n' ' ' | sed 's/ $//')
[[ "$got" == "$want" ]] || fail "lean_lib targets are '$got', expected '$want'"
[[ -f LICENSE-MIT && -f LICENSE-APACHE ]] || fail "licence files missing"
grep -q 'license := "MIT OR Apache-2.0"' lakefile.lean || fail "package licence is not MIT OR Apache-2.0"
if grep -rn --include='*.lean' -E '\bsorry\b|native_decide|^\s*partial\s+def' Harel >/dev/null; then
  grep -rn --include='*.lean' -E '\bsorry\b|native_decide|^\s*partial\s+def' Harel
  fail "sorry, native_decide or partial def in Harel/"
fi
echo "policy check: ok"
