#!/usr/bin/env bash
# Self-test of the verification-hygiene checks: each case builds a small copy of the package in a
# temporary directory, breaks one rule, and expects the matching check to fail.
set -uo pipefail
HERE="$(cd "$(dirname "$0")/.." && pwd)"
TMP="$(mktemp -d)"; trap 'rm -rf "$TMP"' EXIT
pass=0; failn=0
fresh() {  # a minimal copy of the package (stub library roots, no specs delivered)
  rm -rf "$TMP/p"; mkdir -p "$TMP/p/Harel" "$TMP/p/scripts" "$TMP/p/openspec/specs"
  cp "$HERE"/{lakefile.lean,lean-toolchain,lake-manifest.json,LICENSE-MIT,LICENSE-APACHE} "$TMP/p/"
  for L in Core Termination Native Tape System Xml Scxml Check Dsl Conformance; do echo "" > "$TMP/p/Harel/$L.lean"; done
  echo "" > "$TMP/p/scripts/delivered-capabilities.txt"
}
spec() {  # spec CAP BODY: a one-requirement spec, delivered
  mkdir -p "$TMP/p/openspec/specs/$1"
  printf '# %s\n\n## Requirements\n\n### Requirement: R\n%s\n\n#### Scenario: S\n- **WHEN** x\n- **THEN** y\n' "$1" "$2" > "$TMP/p/openspec/specs/$1/spec.md"
  echo "$1" >> "$TMP/p/scripts/delivered-capabilities.txt"
}
expect_fail() {  # expect_fail NAME CMD...
  local name=$1; shift
  if HAREL_ROOT="$TMP/p" "$@" >"$TMP/out" 2>&1; then echo "FAIL $name: check passed"; cat "$TMP/out"; failn=$((failn+1))
  else echo "ok   $name"; pass=$((pass+1)); fi
}
expect_ok() {
  local name=$1; shift
  if HAREL_ROOT="$TMP/p" "$@" >"$TMP/out" 2>&1; then echo "ok   $name"; pass=$((pass+1))
  else echo "FAIL $name"; cat "$TMP/out"; failn=$((failn+1)); fi
}
P="$HERE/scripts"

# @tg: verifies:: [[openspec:verification-hygiene#Theorem-Bound Requirements#Missing theorem]]
fresh; spec cap 'The package SHALL prove it.

Theorem: `Harel.Spec.macrostep_deterministic`'
expect_fail "missing theorem" python3 "$P/check_theorems.py"

# @tg: verifies:: [[openspec:verification-hygiene#Theorem-Bound Requirements#Requirement without a named theorem]]
fresh; spec cap 'The package SHALL prove it.'
expect_fail "requirement without theorem" python3 "$P/check_theorems.py"

# @tg: verifies:: [[openspec:verification-hygiene#Theorem-Bound Requirements#Undelivered capability]]
fresh; spec cap 'The package SHALL prove it.'; echo "" > "$TMP/p/scripts/delivered-capabilities.txt"
expect_ok "undelivered capability skipped" python3 "$P/check_theorems.py"

# @tg: verifies:: [[openspec:verification-hygiene#Axiom Hygiene#Sorry rejected]]
fresh; printf 'set_option warningAsError false\ntheorem Harel.bad : 1 = 2 := sorry\n' > "$TMP/p/Harel/Core.lean"
(cd "$TMP/p" && lake build >/dev/null 2>&1)
spec cap 'The package SHALL prove it.

Theorem: `Harel.bad`'
expect_fail "sorry rejected" python3 "$P/check_theorems.py"
grep -q sorryAx "$TMP/out" && echo "     (reports sorryAx)"

# @tg: verifies:: [[openspec:verification-hygiene#Axiom Hygiene#native_decide rejected in the core]]
fresh; printf 'set_option warningAsError false\ntheorem Harel.nd : 2 + 2 = 4 := by native_decide\n' > "$TMP/p/Harel/Core.lean"
(cd "$TMP/p" && lake build >/dev/null 2>&1)
spec cap 'The package SHALL prove it.

Theorem: `Harel.nd`'
expect_fail "native_decide rejected" python3 "$P/check_theorems.py"
grep -oE "forbidden axioms \[.*\]" "$TMP/out" | sed "s/^/     /"

# @tg: verifies:: [[openspec:verification-hygiene#Warnings Are Errors#Stray sorry]]
fresh; printf 'theorem Harel.helper : 1 = 2 := sorry\n' > "$TMP/p/Harel/Core.lean"
expect_fail "stray sorry fails lake build" bash -c 'cd "$HAREL_ROOT" && lake build'

# @tg: verifies:: [[openspec:verification-hygiene#Dependency Policy#Manifest inspected]]
fresh; expect_ok "empty manifest accepted" "$P/check_policy.sh"
fresh; python3 -c 'import json,sys; p=sys.argv[1]; d=json.load(open(p)); d["packages"]=[{"name":"mathlib"}]; json.dump(d,open(p,"w"))' "$TMP/p/lake-manifest.json"
expect_fail "manifest with a package" "$P/check_policy.sh"

# @tg: verifies:: [[openspec:verification-hygiene#Toolchain Policy#Release candidate refused]]
fresh; echo "leanprover/lean4:v4.37.0-rc1" > "$TMP/p/lean-toolchain"
expect_fail "release candidate refused" "$P/check_policy.sh"

# @tg: verifies:: [[openspec:verification-hygiene#Layered Libraries#Targets listed]]
fresh; printf '\nlean_lib «Harel.Extra» where\n' >> "$TMP/p/lakefile.lean"
expect_fail "extra library target" "$P/check_policy.sh"

# @tg: verifies:: [[openspec:verification-hygiene#Layering Enforced#Core stays independent]]
fresh; mkdir -p "$TMP/p/Harel/Core"; echo "import Harel.Xml" > "$TMP/p/Harel/Core/Bad.lean"
expect_fail "Core imports Xml" python3 "$P/check_layering.py"

# @tg: verifies:: [[openspec:verification-hygiene#Licence#Licence files]]
fresh; rm "$TMP/p/LICENSE-APACHE"
expect_fail "licence file missing" "$P/check_policy.sh"

# @tg: verifies:: [[openspec:conformance#IRP Manifest#Unexplained exclusion]]
mkdir -p "$TMP/irp"; cp "$HERE/Tests/irp/manifest.xml" "$TMP/irp/"
sed 's/^\(144\tmandatory\t\)yes\t$/\1no\t/' "$HERE/Tests/irp/applicability.tsv" > "$TMP/irp/applicability.tsv"
expect_fail "IRP exclusion without a reason" python3 "$P/check_irp_manifest.py" "$TMP/irp"
cp "$HERE/Tests/irp/applicability.tsv" "$TMP/irp/applicability.tsv"
expect_ok "IRP manifest as committed" python3 "$P/check_irp_manifest.py" "$TMP/irp"

echo "check self-test: $pass passed, $failn failed"
[[ $failn -eq 0 ]]
