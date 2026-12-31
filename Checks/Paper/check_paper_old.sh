#!/bin/bash
# Is an array read in an old state by a program that paper 1 names?  Run in the root of the project after the build:   bash Checks/Paper/check_paper_old.sh
# 1. Checks/Paper/paper_old.py: the checker of Checks/Curve/curve_old.lean, common to three checks, for all programs in the statements of the theorems of Checks/Paper/paper1_labels.txt and of the Headline theorems, and for all that they reach
#    (PaperText, Corridor, CubeOuter, CubeBlock, …). Two runs: `all`, where a state that goes into an unknown program and comes out counts as written, and `real`, with the true writes only: each sees places that the other one takes for new states.
# 2. paper_old_mutants.lean: 20 planted programs refused, 4 honest ones accepted.  3. paper_old_merge.py: a complaint without a line in paper_old_known.txt is NEW, and there must be none; the same for a program of check_paper_charges.sh that is not read.
# AFTER: written, then named. ALIAS: what was made from the old state is used. SHARED: written, and named in another argument. BESIDE: old and new state in one value. PART: a cell is written, and its container named. LOOP: written inside of a function that is called often.
# Not seen (planted and accepted): what a program in a field of a record does with a state if its result has another type; array functions of Lean that are not in `prims` (map, mapIdx, insertionSort, …: they do work for each cell, so
# check_paper_charges.sh is the check for them). Not seen either: a second error of the same kind in a program that already has a line in paper_old_known.txt; and whether a tree, which the reasons take as changed by path copying, holds an
# array that is written. A pure `let` of a cell counts as a reading at the place where it is used, so some complaints are only about the order of the text. A search for mistakes, with reasons by reading; no proof.
set -uo pipefail
cd "$(dirname "$0")/../.." || exit 1
lake build --no-build RangeLIS.PaperText.All > /dev/null 2>&1 || { echo "PAPER OLD STATES FAILED: the files are not built from these sources"; exit 1; }
find .lake -maxdepth 1 -name 'pold.*' -delete
run() { python3 -B Checks/Paper/paper_old.py ".lake/PO$1.lean" "$2" && LEAN_NUM_THREADS=1 lake env lean ".lake/PO$1.lean" > ".lake/pold.$1" 2>&1; }
run all all & run real real & run M Checks/Paper/paper_old_mutants.lean & wait
python3 -B Checks/Paper/paper_old_merge.py
