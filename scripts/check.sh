#!/usr/bin/env bash
# What supports the claims besides the build. Run `lake build` first; it takes some minutes.
#   scripts/check.sh            all checks
#   scripts/check.sh --update   write the reference outputs Checks/*.ref again (then read the difference)
# 1. Axioms.lean   the axioms of the final theorems, and of every other declaration of the two libraries
# 2. meta code     the sources contain none that could put something into Lean's environment unseen (scripts/meta.py)
# 3. Surface.lean  the definitions that each final theorem depends on, compared with Checks/surface.ref
# 4. Charges.lean  the counted programs do no work that is not counted, compared with Checks/charges.ref
# The tests by brute force are the library `Tests`: `lake build Tests` runs them.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .lake/checks
lake build --no-build RangeLIS > /dev/null || { echo "Run \`lake build\` first."; exit 1; }
fail=0
run() {
  # without the first line `module`, see the note in the file
  sed -e '1{/^module$/d}' -e 's/^public import /import /' "Checks/$1.lean" > ".lake/checks/$1.lean"
  lake env lean ".lake/checks/$1.lean" > ".lake/checks/$2.out" 2>&1 || { cat ".lake/checks/$2.out"; echo "FAILED: $1.lean"; exit 1; }
}
compare() {
  if [ "${update:-}" ]; then cp ".lake/checks/$2.out" "Checks/$2.ref"; echo "written: Checks/$2.ref"
  elif diff -u "Checks/$2.ref" ".lake/checks/$2.out"; then echo "ok: $1"
  else echo "CHANGED: $1"; fail=1; fi
}
[ "${1:-}" = --update ] && update=1
run Axioms axioms
if grep "depends on axioms" .lake/checks/axioms.out | grep -v ': \[propext, Classical.choice, Quot.sound\]$'; then echo "FAILED: other axioms"; exit 1; fi
if grep -q sorry .lake/checks/axioms.out; then echo "FAILED: sorry"; exit 1; fi
compare "axioms: only propext, Classical.choice, Quot.sound" axioms
python3 scripts/meta.py
run Surface surface; compare "definitions under the final theorems" surface
run Charges charges; compare "no uncounted work" charges
exit $fail
