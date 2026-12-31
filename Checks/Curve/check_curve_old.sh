#!/bin/bash
# Is an array read after it was written in place?  And: is a list that is made without a step taken by a function that does not go to its end (curve_lists.lean, curve_takers.txt)?  Run in the root of the project after check_curve_charges.sh:  bash Checks/Curve/check_curve_old.sh
# The rules, and what they do not see: head of curve_old.lean, which check_short_old.sh and check_paper_old.sh use, too.  18 planted programs must be refused, 3 honest ones accepted.
set -uo pipefail
find .lake -maxdepth 1 -name 'old.*' -delete
imp=$(grep -h '^import' .lake/CC0.lean)
{ echo "$imp"; cat Checks/Curve/curve_old.lean Checks/Curve/curve_old_mutants.lean; } > .lake/OLDM.lean
{ echo "$imp"; cat Checks/Curve/curve_old.lean; sed -n '/^namespace Filled/,/^end Filled/p' Checks/Curve/curve_filled.lean; echo '#old all Filled.text Filled.cells Filled.lists Filled.grows RangeLIS.Curve.Top.scratch RangeLIS.PaperText.Below.Trade.tradeText'
  echo '#old_reads RangeLIS.Curve.Ind.heightT RangeLIS.Curve.Ind.layerOf RangeLIS.Curve.Ind.flatOf RangeLIS.Curve.Ind.itemsT RangeLIS.Curve.Ind.takeT RangeLIS.Curve.Ind.captureT RangeLIS.Curve.Quest.heightT RangeLIS.Curve.Quest.weightsT RangeLIS.Curve.Quest.clipsT RangeLIS.Curve.Quest.layerBirthT RangeLIS.Curve.Quest.itemT RangeLIS.Curve.Ind.Comp.GroupSt.kit RangeLIS.Curve.Ind.Comp.GroupSt.ask RangeLIS.Curve.Ind.Comp.GroupSt.terms RangeLIS.Curve.Ind.Tall.Flank.lend RangeLIS.Curve.Ind.Tall.Flank.scoreT RangeLIS.Curve.Ind.Tall.Flank.desk RangeLIS.Curve.Ind.Tall.Layer.readA RangeLIS.Curve.Ind.Tall.Layer.readC RangeLIS.Curve.Ind.Tall.Layer.stand RangeLIS.Curve.Ind.Tall.Flank.grabT RangeLIS.Curve.Low.Cross.lent RangeLIS.Curve.Low.Cross.keptT RangeLIS.Curve.Low.Cross.profileT RangeLIS.Curve.Low.Cross.grabT RangeLIS.Curve.Low.famReadT RangeLIS.Curve.Ind.Logs.kitOf RangeLIS.Curve.Little.readA RangeLIS.Curve.Little.readC'; } > .lake/OLDA.lean
sed 's/^#old all /#old_true all /; /^#old_reads/d' .lake/OLDA.lean > .lake/OLDT.lean   # the same roots, only the true writes: it sees places that the first run takes for new states
{ echo "$imp"; cat Checks/Curve/curve_old.lean Checks/Curve/curve_lists.lean; sed -n '/^namespace Filled/,/^end Filled/p' Checks/Curve/curve_filled.lean; echo '#free_lists Planted.oneLayer Filled.text Filled.cells Filled.lists Filled.grows RangeLIS.Curve.Top.scratch RangeLIS.PaperText.Below.Trade.tradeText'; } > .lake/OLDL.lean
LEAN_NUM_THREADS=1 lake env lean .lake/OLDL.lean > .lake/old.lists 2>&1 &
LEAN_NUM_THREADS=1 lake env lean .lake/OLDM.lean > .lake/old.mutants 2>&1 &
LEAN_NUM_THREADS=1 lake env lean .lake/OLDT.lean > .lake/old.true 2>&1 &
LEAN_NUM_THREADS=1 lake env lean .lake/OLDA.lean > .lake/old.all 2>&1 & wait
python3 Checks/Curve/old_merge.py
