#!/usr/bin/env bash
set -euo pipefail

export OPENBLAS_NUM_THREADS=1
export OMP_NUM_THREADS=1
export MKL_NUM_THREADS=1

echo "=== 1. PYTEST ==="
/srv/venv/science/bin/pytest -v tests/test_adversarial.py

echo "=== 2. LEAN 4.36.0 BUILD & AXIOM AUDIT ==="
lake build
lake env lean -DwarningAsError=true lean/AuditAxioms.lean > lean_audit.txt
TOTAL_THMS=$(grep -Ec "depends on|does not depend on any axioms" lean_audit.txt || true)
ZERO_AX=$(grep -c "does not depend on any axioms" lean_audit.txt || true)
echo "LEAN_THEOREMS_AUDITED=$TOTAL_THMS (AXIOM_FREE=$ZERO_AX)"
if grep -E "sorryAx|Classical\.choice|ofReduceBool|trustCompiler" lean_audit.txt; then
    echo "ERROR: BAD AXIOMS FOUND!"
    exit 1
else
    echo "ZERO_BAD_AXIOMS=true"
fi

echo "=== 3. LATEX COMPILATION ==="
cd paper
latexmk -pdf -interaction=nonstopmode main.tex > /dev/null
echo "--- LaTeX log check ---"
grep -E "Overfull|Underfull|Warning|Error|Undefined" main.log | grep -v "Underfull" | head -n 40 || echo "CLEAN_LATEX_LOG"
pdfinfo main.pdf | grep -E "Pages|Page size"
sha256sum main.pdf
ls -la main.pdf
