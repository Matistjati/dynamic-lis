#!/bin/bash
# The short proof of the theorems on the whole curve (RangeLIS/Short/).  Run in the root of the project:   bash Checks/Short/check_short.sh
# 1. RangeLIS/Short/All.lean imports every file of the folder and nothing else in the library imports the folder; no file has one of the words sorry, native_decide, axiom, unsafe, implemented_by, extern, csimp; the library imports no test.
# 2. `lake build Short` succeeds, without a warning about a missing proof.
# 3. The output of Checks/Short/ShortText.lean (the final theorems and those of the table in SHORT.md: statements, axioms, and the definitions behind them) is Checks/Short/short.ref.
#    A difference: compare with the text of the paper again, then cp .lake/short.out Checks/Short/short.ref.
# What it cannot show: that a Lean statement says what the text says.
# HOLES=1: for a rehearsal before all proofs are ready; a missing proof is printed and is no error.
set -uo pipefail
fail() { echo "SHORT FAILED: $1"; exit 1; }
hole() { [ -n "${HOLES:-}" ] && echo "HOLE: $1" || fail "$1"; }
D=RangeLIS/Short
diff <(cd $D && ls ./*.lean | sed 's#^\./##; s#\.lean$##' | grep -vx All | sort) <(sed -n 's/^import RangeLIS\.Short\.//p' $D/All.lean | sort) || fail "All.lean does not import exactly the files of $D"
! grep -rn --include='*.lean' --exclude-dir=Short 'import RangeLIS\.Short' RangeLIS.lean RangeLIS || fail "the library imports the files of the short proof"
! grep -n 'import Tests' $D/*.lean || fail "the library imports a test"
python3 -I - $D <<'PY' || hole "a word that is not allowed"
import glob, re, sys
bad = 0
for f in sorted(glob.glob(sys.argv[1] + '/*.lean')):
    t = re.sub(r'/-.*?-/', lambda m: '\n' * m.group(0).count('\n'), open(f).read(), flags=re.S)
    for i, l in enumerate(t.split('\n'), 1):
        if re.search(r'\b(sorry|sorryAx|mkSorry|native_decide|axiom|unsafe|implemented_by|extern|csimp)\b', l.split('--')[0]): print(f, i, l); bad = 1
sys.exit(bad)
PY
lake build Short > .lake/short-build.out 2>&1 || { grep -A8 '^error' .lake/short-build.out | head -60; fail "lake build"; }
! grep 'declaration uses' .lake/short-build.out || hole "a proof is missing"
lake env lean Checks/Short/ShortText.lean > .lake/short.out 2>&1 || { grep -A5 'error' .lake/short.out | head -40; fail "Checks/Short/ShortText.lean"; }
diff -u Checks/Short/short.ref .lake/short.out | head -80 | tee .lake/short.diff; [ ! -s .lake/short.diff ] || fail "the output is not Checks/Short/short.ref"
echo "SHORT OK: $(($(ls $D/*.lean | wc -l) - 1)) modules, $(tail -1 .lake/short.out | sed 's/^.*info: //')"
