#!/usr/bin/env bash
# Compile every test file under Tests/ against the built package; `#guard` and `example` fail the run.
set -euo pipefail
cd "$(dirname "$0")/.."
status=0
for f in $(find Tests -name '*.lean' 2>/dev/null | sort); do
  if lake env lean -DwarningAsError=true "$f"; then echo "ok  $f"; else echo "FAIL $f"; status=1; fi
done
exit $status
