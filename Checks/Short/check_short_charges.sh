#!/bin/bash
# What the counted programs in RangeLIS/Short/ do without a step.  Run in the root of the project after the build:   bash Checks/Short/check_short_charges.sh [SHARDS]
# 1. short_modules.py: the modules that can be imported together; those that are not built are printed.  2. short_charges.py: the checker of the curve, for this folder.
# 3. short_mutants.lean: 22 planted programs refused, 2 honest ones accepted; short_merge.py must call each of the 22 NEW, too.
# 4. short_merge.py: complaints must be in curve_known.txt or short_known.txt, lines of WRAPS, GROWS, PAIRS, CARRIES, GIVEN, NUMBER in curve_read.txt or short_read.txt, each with a reason; NEW must be 0.  Not compared: OPAQUE, HOLDS, COPIES, CLASS.
# Not seen: numbers that grow by sums or from event to event by `2 * x`; whether a reason is true.  An array that is written while the old one is kept: Checks/Short/check_short_old.sh.
set -uo pipefail
C=$(cd "$(dirname "$0")" && pwd); K=${1:-4}
python3 "$C/short_modules.py" || exit 1
G=$(grep -c . .lake/short_groups)
find .lake -maxdepth 1 -name 'short.raw.*' -delete; find .lake -maxdepth 1 -name 'short.edges*' -delete
run() { python3 "$C/short_charges.py" checker ".lake/SC$1.lean" "$2" ${3:-} > /dev/null || { echo ": error: no checker for $1" > ".lake/short.raw.$1"; return; }; [ -z "${3:-}" ] || sed -i 's/^#charges$//' ".lake/SC$1.lean"; LEAN_NUM_THREADS=1 lake env lean ".lake/SC$1.lean" > ".lake/short.raw.$1" 2>&1; }
for s in $(seq 0 $((K-1))); do run $s 0/$s/$K & done
for g in $(seq 1 $((G-1))); do run g$g $g/0/1 & done
run M 0/0/1 "$C/short_mutants.lean" & wait
mv .lake/short.raw.M .lake/short.mutants; sed 's/^.*info: //' .lake/short.mutants | grep 'definitions\|error' | cut -c1-900
grep -h -A3 'error' .lake/short.raw.* | cut -c1-500 | head -22
mkdir -p .lake/short_out; cd .lake/short_out; rm -f NEW.txt
python3 "$C/short_merge.py" ../short.raw.* && [ -f NEW.txt ] || { echo "SHORT CHARGES FAILED: a part did not end"; exit 1; }
grep -q '22 bad definitions rejected' ../short.mutants && grep -q '2 good definitions accepted' ../short.mutants || { echo "SHORT CHARGES FAILED: the planted programs"; exit 1; }
python3 "$C/short_merge.py" --planted 22 ../short.mutants || { echo "SHORT CHARGES FAILED: a planted program is taken for a known one"; exit 1; }
[ ! -s NEW.txt ] || { echo "SHORT CHARGES: lines without a reason: $(wc -l < NEW.txt)"; exit 1; }
echo "SHORT CHARGES OK: $(wc -l < PROGRAMS.txt) programs, every line has a reason"
