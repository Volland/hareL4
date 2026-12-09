#!/usr/bin/env bash
# Builds a throwaway downstream project that requires hareL4 and declares a chart with the DSL,
# so the package is checked the way Reservoir users consume it.
set -euo pipefail
root="$(cd "${HAREL_ROOT:-$(dirname "$0")/..}" && pwd)"
dir="$(mktemp -d)"
trap 'rm -rf "$dir"' EXIT
cp "$root/lean-toolchain" "$dir/"
cat > "$dir/lakefile.lean" <<EOF
import Lake
open Lake DSL
package consumer
require hareL4 from "$root"
lean_lib Consumer
EOF
cat > "$dir/Consumer.lean" <<'EOF'
import Harel.Core
import Harel.Native
import Harel.Scxml
import Harel.Check
import Harel.Dsl

open Harel

statechart light where
  event toggle : {}
  state off where
    on toggle → lit
  state lit where
    on toggle → off

example : Native.ChartOk light.sig light := light.typed
example := light.roundTrip
EOF
(cd "$dir" && lake build Consumer >/dev/null) || { echo "FAIL downstream project does not build"; exit 1; }
echo "consumer check: ok"
