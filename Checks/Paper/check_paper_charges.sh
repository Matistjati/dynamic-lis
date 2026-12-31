#!/bin/bash
# What the counted programs in RangeLIS/PaperText/ do without charging for it. Run in the root of the project, after scripts/check_paper.sh:   bash Checks/Paper/check_paper_charges.sh
# 1. The checker is Checks/Curve/Charges.lean of the library with a few more rules (Checks/Paper/paper_charges.py; the reasons are in Checks/Paper/paper_charges.md). It reads every definition in the folder that returns steps, and what it calls.
#    Printed are the programs, the plain functions that they take as constant-time, the values of all functions that are given to them, all powers, who uses work that is paid in parts, and the complaints. Then 35 programs with hidden work
#    must be refused, twelve of them about work that is paid in parts, its log and its budget. The programs for any parts (`Cube.Whole.X`) are read with the parts of the text filled in (`Cube.Filled.X`, equal by `rfl`).
#    Not printed, but compared with Checks/Paper/paper_read.txt, where each line has its reason: products, powers, and doublings in recursions (a number that is squared in every round soon has too many bits), and what is put into the stream of random
#    bits, the only function that a state may hold. A new line is a failure. Not seen: a number that grows by sums, or by a doubling between two events.
# 2. Checks/Paper/PaperComputes.lean: which of the prices, specifications and accounts, which the checker does not open, does a program compute? For `cubePre`, `cubeRun`, `textS`, `cubePreW`, and for `textT` and the
#    same programs with `partsT`, for `tradeText` and the programs for lists: none. For `cubeAssignW`, `cubeRunW`, in both forms: only the budget, a number that they read. It may depend on the parameters only.
#    The same for the programs for the whole array with empty positions and lists, which may read the sizes of thm:cube and the number of cells, too.
# 3. Notations are not seen by the checker: there are exactly five in the folder, and they were read (section 3 of `paper_charges.md`).
# The output must be Checks/Paper/paper_charges.ref. A new line has to be read, and get its reason in paper_charges.md, before the .ref is replaced.
# What it cannot show: see the header of Charges.lean; work inside of the statement of a theorem; and that an array is not read again after it was written in place.
set -uo pipefail
fail() { echo "PAPER CHARGES FAILED: $1"; exit 1; }
rm -f .lake/paper_charges.out .lake/paper_charges.all .lake/paper_charges.raw .lake/paper_computes.raw .lake/PaperCharges.lean .lake/PaperComputes.lean
python3 Checks/Paper/paper_charges.py checker .lake/PaperCharges.lean || fail "Checks/Curve/Charges.lean has another form"
lake build --no-build RangeLIS.PaperText.All > /dev/null 2>&1 || fail "the files are not built from these sources"
run() { lake env lean "$1" > "$2" 2>&1 || { grep -A5 error "$2" | head -30; fail "$1"; }; }
run .lake/PaperCharges.lean .lake/paper_charges.all
python3 Checks/Paper/paper_charges.py read .lake/paper_charges.all > .lake/paper_charges.raw || fail "a number or a stream that is not in Checks/Paper/paper_read.txt: read it, and give a reason"
python3 Checks/Paper/paper_charges.py computes .lake/paper_charges.raw .lake/PaperComputes.lean || fail "the list of programs"
run .lake/PaperComputes.lean .lake/paper_computes.raw
{ sed 's/^.*info: //' .lake/paper_charges.raw; echo "COMPUTED"; sed 's/^.*info: //' .lake/paper_computes.raw; echo "NOTATIONS"; grep -hoE '^ *(local |scoped )*(notation|notation3|infix[lr]?|prefix|postfix|macro|syntax|elab)[^=]*' RangeLIS/PaperText/*.lean | sort; } > .lake/paper_charges.out
diff -u Checks/Paper/paper_charges.ref .lake/paper_charges.out | head -80 | tee .lake/paper_charges.diff; [ ! -s .lake/paper_charges.diff ] || fail "the output is not Checks/Paper/paper_charges.ref"
echo "PAPER CHARGES OK: $(sed -n 's/^PROGRAMS //p' .lake/paper_charges.out) programs, $(sed -n 's/^COMPLAINTS //p' .lake/paper_charges.out) complaints, all known; $(awk '/ bad definitions rejected/{s+=$1} END{print s}' .lake/paper_charges.out) programs with hidden work refused"
