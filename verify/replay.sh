#!/usr/bin/env bash
# One-command replay: exact Python verifier + standalone Lean 4 compile + strict Lean audit.
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== 1. Exact Fraction + 256-bit mpmath.iv verifier =="
python3 -B verify/verify_karagulyan.py

echo ""
echo "== 2. Standalone zero-Mathlib Lean 4 compile =="
lean --version
lean lean/KaragulyanHaarCounterexample.lean
echo "Lean 4 type-check: PASS (0 errors)"

echo ""
echo "== 3. Strict Lean 4 audit (forbidden tokens, autoImplicit, exhaustive axioms) =="
python3 -B verify/audit_lean.py lean/KaragulyanHaarCounterexample.lean --strict-warnings --require-autoimplicit-false

echo ""
echo "ALL REPLAY CHECKS PASSED"
