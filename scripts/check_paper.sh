#!/usr/bin/env bash
# The numbered statements of the text in Lean (RangeLIS/PaperText/). Run it in the root of the project.
#   scripts/check_paper.sh              build and check
#   scripts/check_paper.sh charges      what the programs in RangeLIS/PaperText do without a step, and whether a program that paper 1 names reads an array in an old state (Checks/Paper/); after the build
#   scripts/check_paper.sh runs         two tests of programs of paper 1 against search and brute force, with planted errors: those that compute the parameters, and those of lem:sweeps; after the build
#   scripts/check_paper.sh --update     write the reference output Checks/paper.ref again (then read the difference, and compare what changed with the paper)
# 1. RangeLIS/PaperText/All.lean imports every file of the folder, no file has a word like sorry or axiom, and nothing else in the library imports the folder.
# 2. `lake build PaperText` succeeds, without a warning about a missing proof.
# 3. The output of Checks/PaperText.lean (all statements, the definitions behind them, the axioms) is Checks/paper.ref.
# 4. scripts/paper_labels.py: every label of the list Checks/paper_labels.txt has its Lean theorems, and there are no others.
# It cannot show that a Lean statement says what the text says. This was compared for each statement by AI systems that had written neither.
set -uo pipefail
cd "$(dirname "$0")/.."
fail() { echo "PAPER FAILED: $1"; exit 1; }
D=RangeLIS/PaperText
if [ "${1:-}" = charges ]; then   # the main library has the programs of the theorems in Headline/
  lake build RangeLIS PaperText > /dev/null 2>&1 || fail "the build"
  bash Checks/Paper/check_paper_charges.sh && bash Checks/Paper/check_paper_old.sh; exit
fi
if [ "${1:-}" = runs ]; then
  lake build PaperText > /dev/null 2>&1 || fail "the build"
  a=0; lake env lean Checks/Paper/PaperUniform.lean & python3 -B Checks/Paper/paper_sweeps.py || a=1; wait $! || a=1; exit $a
fi
mkdir -p .lake/checks
diff <(cd $D && ls ./*.lean | sed 's#^\./##; s#\.lean$##' | grep -vx All | sort) <(sed -n 's/^import RangeLIS\.PaperText\.//p' $D/All.lean | sort) || fail "All.lean does not import exactly the files of $D"
! grep -rnE --include='*.lean' --exclude-dir=PaperText --exclude-dir=Curve --exclude-dir=Short 'import RangeLIS\.PaperText' RangeLIS.lean RangeLIS || fail "the library imports the files on the paper"
! grep -nwE 'sorry|sorryAx|mkSorry|native_decide|axiom|unsafe|implemented_by|extern|csimp' $D/*.lean || fail "a word that is not allowed"
lake build PaperText > .lake/checks/paper-build.out 2>&1 || { grep -A8 '^error' .lake/checks/paper-build.out | head -60; fail "lake build PaperText"; }
! grep 'declaration uses' .lake/checks/paper-build.out || fail "a proof is missing"
lake env lean Checks/PaperText.lean > .lake/checks/paper.out 2>&1 || { grep -A5 'error' .lake/checks/paper.out | head -40; fail "Checks/PaperText.lean"; }
if [ "${1:-}" = --update ]; then cp .lake/checks/paper.out Checks/paper.ref; echo "written: Checks/paper.ref"; shift; fi
diff -u Checks/paper.ref .lake/checks/paper.out > .lake/checks/paper.diff || { head -80 .lake/checks/paper.diff; fail "the output is not Checks/paper.ref"; }
python3 scripts/paper_labels.py .lake/checks/paper.out || fail "labels"
echo "PAPER OK: $(ls $D/*.lean | wc -l) files"
