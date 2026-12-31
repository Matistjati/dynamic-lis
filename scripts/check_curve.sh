#!/usr/bin/env bash
# The second proof of the main theorem of paper 2, by a longer algorithm (RangeLIS/Curve/). Run it in the root of the project.
#   scripts/check_curve.sh [STEP...]     default: lean quick
#   lean      builds the folder. No proof is missing, no word like axiom or native_decide occurs, the statements, the axioms and the definitions behind the statements are those of
#             Checks/Curve/curve.ref, and the tests of `curve_sized` notice it if a number is taken out of one of its predicates
#   charges   the counted programs do no work that is not counted (what is accepted, and why: Checks/Curve/curve_charges.md), and no array is read after it was written in place;
#             programs with hidden work, written for this purpose, must be refused. JOBS=4
#   quick     the tests that take some minutes: programs against brute force, with planted errors. JOBS=4
#   full      the long tests. JOBS=4
#   update    writes Checks/Curve/curve.ref again (then read the difference, and compare what changed with the table in RangeLIS/Curve/CURVE.md)
# The kernels: scripts/kernels.sh curve. What it cannot show: that a Lean statement says what the text says.
set -uo pipefail
cd "$(dirname "$0")/.."
C=Checks/Curve; J=${JOBS:-4}
mkdir -p .lake
for x in ${@:-lean quick}; do case $x in
  lean) bash $C/check_curve.sh || exit 1;;
  charges) lake build Curve > .lake/curve-build.out 2>&1 || { tail -20 .lake/curve-build.out; exit 1; }
           python3 -B $C/curve_modules.py && bash $C/check_curve_charges.sh "$J" && bash $C/check_curve_old.sh || exit 1;;
  quick|full) python3 -B $C/curve_runs.py $x "$J" || exit 1;;
  update) lake build Curve && lake env lean $C/CurveText.lean > $C/curve.ref || exit 1; echo "written: $C/curve.ref";;
  *) echo "no such step: $x"; exit 2;;
esac; done
