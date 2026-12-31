#!/usr/bin/env bash
# The theorems about programs of a word RAM (RangeLIS/Machine/): sources, build, trusted definitions, axioms. Run it in the root of the project.
#   scripts/check_machine.sh            build and check; the largest process needs 12 GB
#   scripts/check_machine.sh --update   write the reference output Checks/machine.ref again (then read the difference: it is a change of what a reader has to trust)
# 1. RangeLIS/Machine/All.lean imports every file of the folder, and nothing else in the library imports one of them: the translator there is meta code.
# 2. No file has one of the words sorry, native_decide, axiom, unsafe, implemented_by, extern, csimp, not even in a comment. `admit` is also the name of an operation, so only the tactic is refused.
# 3. `lake build Machine` succeeds, without a warning about a missing proof.
# 4. Checks/Machine.lean has no error (it has tests of its own), and its output is Checks/machine.ref.
# The translator need not be trusted: the theorems are about its output. `lake comparator` checks them again with Lean's kernel, `lake comparator --paranoid` with others.
set -uo pipefail
cd "$(dirname "$0")/.."
fail() { echo "MACHINE FAILED: $1"; exit 1; }
D=RangeLIS/Machine
mkdir -p .lake/checks
diff <(cd $D && ls ./*.lean | sed 's#^\./##; s#\.lean$##' | grep -vx All | sort) <(sed -n 's/^import RangeLIS\.Machine\.//p' $D/All.lean | sort) || fail "All.lean does not import exactly the files of $D"
! grep -rnE --include='*.lean' --exclude-dir=Machine 'import RangeLIS\.Machine' RangeLIS.lean RangeLIS || fail "the library imports the machine files"
! grep -nwE 'sorry|sorryAx|mkSorry|native_decide|axiom|unsafe|implemented_by|extern|csimp' $D/*.lean || fail "a word that is not allowed"
! grep -nE '(^|by|;|·|=>|>)[[:space:]]*admit[[:space:]]*($|;|\)|<;>|--)' $D/*.lean || fail "the tactic admit"
lake build Machine > .lake/checks/machine-build.out 2>&1 || { grep -A8 '^error' .lake/checks/machine-build.out | head -60; fail "lake build Machine"; }
! grep 'declaration uses' .lake/checks/machine-build.out || fail "a proof is missing"
lake env lean Checks/Machine.lean > .lake/checks/machine.out 2>&1 || { grep -A5 'error' .lake/checks/machine.out; fail "Checks/Machine.lean"; }
if [ "${1:-}" = --update ]; then cp .lake/checks/machine.out Checks/machine.ref; echo "written: Checks/machine.ref"; fi
diff -u Checks/machine.ref .lake/checks/machine.out || fail "the output is not Checks/machine.ref"
grep 'all .* are printed$\|uses only definitions of\|^no declaration\|theorems use no' .lake/checks/machine.out | sed 's/^.*info: //'
echo "MACHINE OK: $(ls $D/*.lean | wc -l) files"
