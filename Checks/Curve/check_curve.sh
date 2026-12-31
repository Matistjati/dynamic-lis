#!/bin/bash
# The theorems on the whole curve (RangeLIS/Curve/).  Run in the root of the project:   bash Checks/Curve/check_curve.sh
# 1. RangeLIS/Curve/All.lean imports every file of the folder; no file has one of the words sorry, native_decide, axiom, unsafe, implemented_by, extern, csimp; nothing else in the library imports the folder, except RangeLIS/Short/, which the library does not import either.
# 2. `lake build Curve` succeeds, without a warning about a missing proof.
# 3. The output of Checks/Curve/CurveText.lean (the final theorems and those of the paper's table: statements, axioms, and the definitions behind them) is Checks/Curve/curve.ref.
#    A difference: compare with the text of the paper again, then cp .lake/curve.out Checks/Curve/curve.ref.
# 4. Checks/Curve/curve_hole_mutants.py: the predicates of `curve_sized` see a number 10^100 in the state, and the tests notice it if a number is taken out of a predicate.
# What it cannot show: that a Lean statement says what the text says.
set -uo pipefail
fail() { echo "CURVE FAILED: $1"; exit 1; }
D=RangeLIS/Curve
diff <(cd $D && ls ./*.lean | sed 's#^\./##; s#\.lean$##' | grep -vx All | sort) <(sed -n 's/^import RangeLIS\.Curve\.//p' $D/All.lean | sort) || fail "All.lean does not import exactly the files of $D"
! grep -rn --include='*.lean' --exclude-dir=Curve --exclude-dir=Short 'import RangeLIS\.Curve' RangeLIS.lean RangeLIS || fail "the library imports the files on the curve"
python3 -I - $D <<'PY' || fail "a word that is not allowed"
import glob, re, sys
bad = 0
for f in sorted(glob.glob(sys.argv[1] + '/*.lean')):
    t = re.sub(r'/-.*?-/', lambda m: '\n' * m.group(0).count('\n'), open(f).read(), flags=re.S)
    for i, l in enumerate(t.split('\n'), 1):
        if re.search(r'\b(sorry|sorryAx|mkSorry|native_decide|axiom|unsafe|implemented_by|extern|csimp)\b', l.split('--')[0]): print(f, i, l); bad = 1
sys.exit(bad)
PY
lake build Curve > .lake/curve-build.out 2>&1 || { grep -A8 '^error' .lake/curve-build.out | head -60; fail "lake build"; }
! grep 'declaration uses' .lake/curve-build.out || fail "a proof is missing"
lake env lean Checks/Curve/CurveText.lean > .lake/curve.out 2>&1 || { grep -A5 'error' .lake/curve.out | head -40; fail "Checks/Curve/CurveText.lean"; }
diff -u Checks/Curve/curve.ref .lake/curve.out | head -80 | tee .lake/curve.diff; [ ! -s .lake/curve.diff ] || fail "the output is not Checks/Curve/curve.ref"
python3 -B Checks/Curve/curve_hole_mutants.py 3 > .lake/curve-holes.out 2>&1 || { tail -30 .lake/curve-holes.out; fail "the tests with 10^100 (Checks/Curve/curve_hole_mutants.py)"; }
echo "CURVE OK: $(($(ls $D/*.lean | wc -l) - 1)) modules, $(tail -1 .lake/curve.out | sed 's/^.*info: //')"
