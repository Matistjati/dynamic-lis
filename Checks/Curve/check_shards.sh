#!/bin/bash
# all parts of the check side by side: check_shards.sh SHARDS ; output .lake/curve.raw.* (a part that crashes has no END: merge.py fails)
K=${1:-4}
find .lake -maxdepth 1 -name 'curve.edges*' -delete; find .lake -maxdepth 1 -name 'curve.raw.*' -delete
G=$(grep -c . .lake/curve_groups)   # the groups of modules: the first in SHARDS parts, each other one in one part
for s in $(seq 0 $((K-1))); do python3 Checks/Curve/curve_charges.py checker .lake/CC$s.lean 0/$s/$K >/dev/null || exit 1; done
for g in $(seq 1 $((G-1))); do python3 Checks/Curve/curve_charges.py checker .lake/CC$((K+g-1)).lean $g/0/1 > /dev/null || exit 1; done
cat Checks/Curve/curve_mutants.lean Checks/Curve/curve_filled.lean > .lake/curve_tests.lean
python3 Checks/Curve/curve_charges.py checker .lake/CCM.lean 0/0/1 .lake/curve_tests.lean > /dev/null || exit 1
sed -i 's/^#charges$//' .lake/CCM.lean   # the mutants alone, beside the other parts
LEAN_NUM_THREADS=1 lake env lean .lake/CCM.lean > .lake/curve.mutants 2>&1 &
for s in $(seq 0 $((K+G-2))); do LEAN_NUM_THREADS=1 lake env lean .lake/CC$s.lean > .lake/curve.raw.$s 2>&1 & done; wait
for f in $(ls .lake | grep '^curve.edges'); do cat .lake/$f; echo; done | sort -u > .lake/curve.graph
grep -h -A3 "error" .lake/curve.raw.* | cut -c1-600 | head -20
sed 's/^.*info: //' .lake/curve.mutants | grep 'definitions\|error' | cut -c1-900
grep -h "^PROGRAMS\|info: PROGRAMS\|^COMPLAINTS" .lake/curve.raw.*
