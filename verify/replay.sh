#!/usr/bin/env bash
# Exact replay for the Cevik Problem 7.3 package (unital JB-algebras, order-continuous JB-norm).
# Exits 0 iff the standalone Lean 4 audit and the exact rational verifier both pass.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
if ! command -v lean >/dev/null 2>&1; then
  if [ -x "$HOME/.elan/bin/lean" ]; then export PATH="$HOME/.elan/bin:$PATH"; fi
fi
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
echo "[replay] Lean 4 standalone audit (strict warnings, autoImplicit false)"
python3 verify/audit_lean.py lean/CevikJBOrderContinuous.lean --strict-warnings --require-autoimplicit-false > "$TMP/audit.json"
python3 - "$TMP/audit.json" <<'PY'
import json, sys
res = json.load(open(sys.argv[1]))
print(f"[replay] audit verdict={res['verdict']} theorems={res['theorems_checked']} warnings={res['compiler_warnings_count']} uninhabited={res['uninhabited_structures']}")
if res["verdict"] != "PASS" or res["compiler_warnings_count"] != 0 or res["uninhabited_structures"]:
    print(json.dumps(res, indent=2)); sys.exit(1)
PY
echo "[replay] Exact rational verifier (9 positive + 10 Red-Beam controls)"
python3 verify/verify_cevik.py > "$TMP/verify.log"
tail -n 2 "$TMP/verify.log"
echo "[replay] OK"
