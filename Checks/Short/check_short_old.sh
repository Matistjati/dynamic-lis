#!/bin/bash
# Is an array read in an old state by a program of RangeLIS/Short?  Run in the root of the project after the build:   bash Checks/Short/check_short_old.sh
# 1. the modules that can be imported together; 2. Checks/Curve/curve_old.lean for this folder, one run for each group; 3. short_old_mutants.lean: planted programs refused, honest ones accepted; 4. short_old_merge.py: complaints without a reason are NEW; there must be none.
# The rules are those of curve_old.lean, common to three checks (check_curve_old.sh, check_paper_old.sh); #old takes each state that goes into an unknown program and comes out for written, #old_real only the true writes. Both lists are compared.
# Seen, too: insertIdx!, Function.update, an inner array taken with getD, and a write to the elements of a list inside of a traversal (Old.elems, Old.slot).
# Not seen: what a program in a field of a record does with a state if its result has another type; array functions of Lean that are not in `prims` (map, mapIdx, insertionSort, …: work for each cell, so the check for uncounted work sees them);
# a second error of the same kind in a program that already has a line in a list of reasons; and whether a tree, which the reasons take as changed by path copying, holds an array that is written.
set -uo pipefail
C=$(cd "$(dirname "$0")" && pwd); H=$C
[ -n "${KEEP:-}" ] || python3 "$H/short_modules.py" || exit 1
G=$(grep -c . .lake/short_groups)
find .lake -maxdepth 1 -name 'sold.*' -delete
run() { python3 "$C/short_old.py" ".lake/SO$1.lean" "$2" "$3" && LEAN_NUM_THREADS=1 lake env lean ".lake/SO$1.lean" > ".lake/sold.$1" 2>&1; }
for g in $(seq 0 $((G-1))); do run g$g $g - & done
run M 0 "$C/short_old_mutants.lean" & wait
python3 "$C/short_old_merge.py" "$G"
