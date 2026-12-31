#!/usr/bin/env bash
# The final theorems and everything that they use, Mathlib's part included, checked again by three programs that do not use Lean's kernel. Run it in the root of the project after
# `lake build` (and `lake build Machine`, `lake build PaperText`, `lake build Short`, `lake build Curve`):
#   scripts/kernels.sh main [JOBS]    the theorems of Checks/kernels.txt
#   scripts/kernels.sh paper [JOBS]   the theorems of RangeLIS/PaperText
#   scripts/kernels.sh short [JOBS]   the theorems of Checks/Short/short_names.txt: the final theorems of paper 2, and those in the table of RangeLIS/Short/SHORT.md
#   scripts/kernels.sh curve [JOBS]   the theorems of Checks/Curve/curve_names.txt: those of the second proof, and those in the table of RangeLIS/Curve/CURVE.md
# It needs at most 10 GB, and 3 to 6 minutes for one group with 8 threads. The programs come with Lean:
#   nanoda      a kernel in Rust, written independently of Lean's; it also refuses every axiom except the three standard ones
#   con-leche   a kernel in Lean with a proof that it accepts no proof of False (mode --verified)
#   con-ron     a port of con-leche to Rust
# Controls: a theorem with the type of another one, and an axiom of False. Every kernel must refuse both, for that reason.
# This says that the theorems follow from the definitions in the export. It says nothing about what the definitions mean.
set -uo pipefail
cd "$(dirname "$0")/.."
what=${1:-main}; jobs=${2:-4}; O=$PWD/.lake/build/kernels-$what
fail() { echo "KERNELS FAILED: $1"; exit 1; }
mkdir -p "$O"
T=$(dirname "$(lake env which lean)")
for b in leanexport nanoda_bin con-leche con-ron; do [ -x "$T/$b" ] || fail "no $b in $T"; done
case $what in
  main) mods=$(cut -d' ' -f1 Checks/kernels.txt | sort -u); names=$(cut -d' ' -f2 Checks/kernels.txt)
        small="RangeLIS.Corridor.two_le_lg RangeLIS.Corridor.lt_two_pow_lg"; from=RangeLIS.Corridor.Rate;;
  paper) mods=RangeLIS.PaperText.All; names=$(grep -oE '^(.*info: )?[A-Za-z_.0-9]+ :$' Checks/paper.ref | sed -E 's/^.*info: //; s/ :$//; s/^/RangeLIS.PaperText./' | sort -u)
        small="RangeLIS.PaperText.lem_winners RangeLIS.PaperText.lem_interval"; from=RangeLIS.PaperText.All;;
  curve) mods=RangeLIS.Curve.All; names=$(sed "/^#/d; s/ .*//; /^$/d" Checks/Curve/curve_names.txt | sort -u)
        small="RangeLIS.Curve.Text.lem_peak RangeLIS.Curve.Text.lem_star"; from=RangeLIS.Curve.All;;
  short) mods=RangeLIS.Short.All; names=$(sed "/^#/d; s/ .*//; /^$/d" Checks/Short/short_names.txt | sort -u)
        small="RangeLIS.Short.exists_hull RangeLIS.Short.exists_within"; from=RangeLIS.Short.All;;
  *) echo "usage: scripts/kernels.sh main|paper|short|curve [JOBS]"; exit 2;;
esac
n=$(wc -w <<< "$names")
lake env "$T/leanexport" $mods -- $names > "$O/all.ndjson" 2> "$O/export.err" || { cat "$O/export.err"; fail "export"; }
echo "export: $n theorems, $(wc -l < "$O/all.ndjson") lines"
lake env "$T/leanexport" $from -- $small > "$O/small.ndjson" || fail "export of the controls"
python3 -B scripts/kernel_controls.py swap "$O/small.ndjson" "$O/swap.ndjson" $small || python3 -B scripts/kernel_controls.py swap "$O/small.ndjson" "$O/swap.ndjson" ${small#* } ${small% *} || exit 1
python3 -B scripts/kernel_controls.py false "$O/small.ndjson" "$O/false.ndjson" || exit 1
kernel() { # NAME FILE: the exit code of one kernel
  case $1 in
    nanoda) printf '{"export_file_path":"%s","use_stdin":false,"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"num_threads":%s,"print_success_message":true}' "$2" "$jobs" > "$2.json"; "$T/nanoda_bin" "$2.json";;
    *) "$T/$1" --verified --jobs="$jobs" "$2";;
  esac
}
one() { local t=$SECONDS; kernel "$1" "$2" > "$2.$1.out" 2>&1; echo $? > "$2.$1.exit"; echo "$1 $(basename "$2"): exit $(cat "$2.$1.exit"), $((SECONDS - t)) s: $(tail -1 "$2.$1.out" | cut -c1-160)"; }
bad=0
for k in nanoda con-leche con-ron; do   # one kernel after the other, each with JOBS threads
  for f in all small swap false; do one $k "$O/$f.ndjson"; done
  for f in all small; do [ "$(cat "$O/$f.ndjson.$k.exit")" = 0 ] || { echo "FAILED: $k refused $f"; bad=1; }; done
  for f in swap false; do [ "$(cat "$O/$f.ndjson.$k.exit")" != 0 ] || { echo "FAILED: $k accepted the control $f"; bad=1; }; done
  grep -qE 'def_eq|type mismatch' "$O/swap.ndjson.$k.out" || { echo "FAILED: $k refused the control swap for another reason"; bad=1; }
  grep -qE 'unpermitted axiom|non-standard axiom' "$O/false.ndjson.$k.out" || { echo "FAILED: $k refused the control false for another reason"; bad=1; }
done
grep -q 'Checked [0-9]* declarations with no typechecker errors' "$O/all.ndjson.nanoda.out" || { echo "FAILED: nanoda printed no success line"; bad=1; }
rm -f "$O/all.ndjson" "$O/swap.ndjson" "$O/false.ndjson"
[ $bad = 0 ] && echo "KERNELS OK: $n theorems in nanoda, con-leche and con-ron, 6 controls refused" || fail "see above"
