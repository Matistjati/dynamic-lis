#!/bin/bash
# What the counted programs in RangeLIS/Curve/ do without charging for it.  Run in the root of the project, after the build:   bash Checks/Curve/check_curve_charges.sh [SHARDS]
# 1. curve_modules.py: which built modules can be imported together (two files sometimes declare the same name; the rest is a second group).
# 2. curve_charges.py: Checks/Curve/Charges.lean of the library with the rules of curve_charges.md, for every definition in the folder that returns steps or a record of programs, and all that it calls; in SHARDS parts side by side, one core each.
# 3. curve_mutants.lean: 26 programs with hidden work must be refused, each for its reason, and two honest ones accepted; merge.py must call each of the 26 NEW, too.
# 3a. curve_filled.lean: the same from exactly the programs of the theorem `curve` as roots (proved there by `rfl`): `Filled.text`, `Filled.cells` (empty cells), `Filled.lists`, `Filled.grows` (lists), `scratch` (small n), `tradeText` (paper 2, for S² > n).
# 4. merge.py: the complaints must be those of curve_known.txt, and every line of the lists WRAPS, GROWS, PAIRS, CARRIES, GIVEN, NUMBER one of curve_read.txt, each with a reason; NEW must be 0.  Not compared, to be read (in .lake/curve_out): HOLDS, COPIES, FIELDS, CLASS.
# Not seen: see the head of curve_charges.py.  Old arrays have their own check: check_curve_old.sh.
set -uo pipefail
[ -s .lake/curve_groups ] || python3 Checks/Curve/curve_modules.py || exit 1
bash Checks/Curve/check_shards.sh "${1:-4}" || exit 1
H=$(pwd); M="$H/.lake/curve.mutants"; mkdir -p .lake/curve_out; cd .lake/curve_out; rm -f NEW.txt
python3 "$H/Checks/Curve/merge.py" "$H"/.lake/curve.raw.* && [ -f NEW.txt ] || { echo "CURVE CHARGES FAILED: a part did not end"; exit 1; }
grep -q '26 bad definitions rejected' "$M" && grep -q '2 good definitions accepted' "$M" || { echo "CURVE CHARGES FAILED: the planted programs"; exit 1; }
python3 "$H/Checks/Curve/merge.py" --planted 26 "$M" || { echo "CURVE CHARGES FAILED: a planted program is taken for a known one"; exit 1; }
sed 's/^.*info: //' "$M" | sed '/^COMPLAINTS/,/^END/d' | grep -v 'FILLED\|: error\|definitions' | sed '/^$/d' > FILLED.txt; grep -q FILLED "$M" && ! grep -q ': error' "$M" || { head -5 "$M"; echo "CURVE CHARGES FAILED: the filled form"; exit 1; }
sort -u FILLED.txt > F.tmp; cat COMPLAINTS.txt GIVEN.txt HOLDS.txt CLASS.txt WRAPS.txt COPIES.txt GROWS.txt PAIRS.txt NUMBER.txt | sort -u > A.tmp; echo "complaints of the filled form that no part has: $(comm -23 F.tmp A.tmp | grep -v ' Filled' | wc -l)"; comm -23 F.tmp A.tmp | head -20
[ ! -s NEW.txt ] || { echo "CURVE CHARGES FAILED: lines without a reason"; exit 1; }
echo "CURVE CHARGES OK: $(wc -l < PROGRAMS.txt) programs, every line has a reason"
