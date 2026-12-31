#!/usr/bin/env bash
# The whole curve for ranges, paper 2 (RangeLIS/Short/). Run it in the root of the project.
#   scripts/check_short.sh [STEP...]     default: lean quick
#   lean      builds the folder. No proof is missing, no word like axiom or native_decide occurs, and the statements, the axioms and the definitions behind the statements are those of
#             Checks/Short/short.ref
#   charges   the counted programs do no work that is not counted, except what is on a list with reasons (Checks/Short/short_known.txt, short_read.txt, and the lists in Checks/Curve that the
#             two proofs share), and no array is read after it was written in place; 22 and 17 programs with such errors, written for this purpose, must be refused. JOBS=4
#   quick     the tests that take some minutes: parts of the program against brute force, with planted errors, and the steps that they count against bounds computed separately. JOBS=4
#   full      the long tests. JOBS=4
#   update    writes Checks/Short/short.ref again (then read the difference, and compare what changed with the paper)
# The kernels: scripts/kernels.sh short. What it cannot show: that a Lean statement says what the text says, and that a reason on a list is true.
set -uo pipefail
cd "$(dirname "$0")/.."
C=Checks/Short; J=${JOBS:-4}
mkdir -p .lake
for x in ${@:-lean quick}; do case $x in
  lean) bash $C/check_short.sh || exit 1;;
  charges) lake build Short > .lake/short-build.out 2>&1 || { tail -20 .lake/short-build.out; exit 1; }
           bash $C/check_short_charges.sh "$J" && KEEP=1 bash $C/check_short_old.sh || exit 1;;
  quick|full) python3 -B $C/short_runs.py $x "$J" || exit 1;;
  update) lake build Short && lake env lean $C/ShortText.lean > $C/short.ref || exit 1; echo "written: $C/short.ref";;
  *) echo "no such step: $x"; exit 2;;
esac; done
