#!/bin/bash
# Runs the RAM programs of Ram.intervalLIS and Ram.wholeLIS on small arrays against brute force (a test, not a proof). Run in the root of the project, after check_machine.sh:   scripts/run_ram.sh [cores]
# RamExport.lean writes the programs, ram_sim.cpp is the machine (jit=1: the loop is translated to C++; run_ram_below.sh, for the third theorem, compares this with the interpreter). Results, programs and simulator: .lake/ram.
# 0. The exported files are the two programs: their lengths and fingerprints are those that ProgramSize.lean and ProgramPrint.lean prove (3 minutes and 21 GB for each, one after the other). A changed file must be refused.
# 1. First.program, with the word size of the theorem.
# 2. Second.program cannot be run to the end (its preprocessing is too long): only its first 10^11 instructions. A program with six smaller numbers, made in the same way, is run to the end.
# 3. First.program with one changed instruction (48 mutants), on one of the arrays, with only as many cells as the right program needs there. For at least 43 the simulator must say BAD, and number 28 (instruction 312367, it loses pairs) must be found by the recount.
# After preprocessing and after each operation ram_sim counts all references again: every count must be right and no pair lost.
set -uo pipefail
# All parts together stay below 32 GB, as in checks.toml: under the cap of the check, or, without one, under a cap of its own.
cap=$(cat "/sys/fs/cgroup$(sed -n 's/^0:://p' /proc/self/cgroup)/memory.max" 2>/dev/null || echo max)
if [ "$cap" = max ] && [ -z "${RAM_CAPPED:-}" ]; then export RAM_CAPPED=1; exec bash "$0" "$@"; fi
c=${1:-8}; o=.lake/ram; p=$o/ram_program.txt; w=$o/ram_program_whole.txt; v=$o/ram_program_small.txt; s=$o/ram_sim; rm -rf .lake/ram; mkdir -p .lake/ram
(ulimit -s unlimited; RAM_OUT=$o lake env lean -s 4000000 Checks/RamExport.lean) > $o/export || { cat $o/export; exit 1; }
g++ -O3 -march=native -std=c++17 -o $s scripts/ram_sim.cpp -lgmpxx -lgmp -ldl || exit 1
grep 'pairs' $o/export
fail() { echo "$1: RAM RUN FAILED"; exit 1; }
# proved FILE N: Checks/FILE.lean has no error and prints the axioms of N theorems, only the three usual ones
proved() {
  (ulimit -s unlimited; exec lake env lean -s 4000000 Checks/$1.lean) > $o/$1.out 2>&1 || { grep -A5 error $o/$1.out; fail "Checks/$1.lean"; }
  tr '\n' ' ' < $o/$1.out | grep -o 'depends on axioms: \[[^]]*\]' > $o/$1.axioms
  [ "$(wc -l < $o/$1.axioms)" = "$2" ] && ! sed 's/.*\[//; s/\]//' $o/$1.axioms | tr ',' '\n' | tr -d ' ' | grep -vx 'propext\|Classical.choice\|Quot.sound' || fail "axioms of Checks/$1.lean"
}
value() { tr '\n' ' ' < $o/$1.out | sed -n "s/.*\b$2 : [^=]* = [^0-9]*\([0-9]*\).*/\1/p"; }   # the number in the theorem $2 of Checks/$1.lean
same() { [ -n "$2" ] && [ "$2" = "$3" ] || fail "$1: $3 in the file, $2 in the theorem"; echo "$1: $2, as in the theorem"; }
proved ProgramSize 6; proved ProgramPrint 2
same "length of First.program" "$(value ProgramSize first_length)" "$(wc -l < $p)"; same "length of Second.program" "$(value ProgramSize second_length)" "$(wc -l < $w)"
same "fingerprint of First.program" "$(value ProgramPrint first_print)" "$(python3 scripts/fingerprint.py $p)"; same "fingerprint of Second.program" "$(value ProgramPrint second_print)" "$(python3 scripts/fingerprint.py $w)"
awk 'NR >= 100000 && $1 == "c" && length($3) < 6 && !d {$3 = $3 + 1; d = 1} {print}' $p > $o/changed   # one number is larger by one
[ "$(diff $p $o/changed | grep -c '^>')" = 1 ] && x=$(python3 scripts/fingerprint.py $o/changed) && [ -n "$x" ] && [ "$x" != "$(value ProgramPrint first_print)" ] || fail "a changed file has the same fingerprint"
{ for e in 1 2; do for k in 1 2 3; do echo "$s $p jit=1 n=1 E=$e count=3 ops=10 vals=2 empty=0.3 seed=1$e$k cover=2 > $o/n1_$e$k"; done; done
  for e in 1 2 3; do for k in 1 2 3; do echo "$s $p jit=1 n=2 E=$e count=1 ops=16 vals=3 empty=0.2 seed=2$e$k cover=2 > $o/n2_$e$k"; done; done
  for e in 2 3 4; do echo "$s $p jit=1 n=3 E=$e count=1 ops=12 vals=4 empty=0.1 neg=1 seed=3$e cover=2 > $o/n3_$e"; done
  echo "$s $p jit=1 n=2 E=2 count=1 ops=12 vals=1000000000 empty=0 neg=1 seed=41 cover=2 > $o/n2_big"
  echo "$s $p jit=1 n=5 E=6 count=2 ops=8 vals=6 empty=0.1 seed=51 cover=2 > $o/n5"
  echo "$s $p jit=1 n=9 E=10 count=1 ops=8 vals=9 empty=0 seed=91 cover=2 > $o/n9"
  echo "$s $w jit=1 tape=1 n=2 ops=1 vals=3 seed=1 prep=1 max=100000000000 > $o/start"
  echo "$s $v jit=1 tape=1 L=200 d=1 n=2 ops=3 vals=3 empty=0.3 seed=7 cover=2 > $o/w2_tape"
  for k in 1 2; do echo "$s $v jit=1 tape=1 L=200 d=0 n=2 ops=8 vals=3 empty=0.3 seed=$k cover=2 > $o/w2_$k"; echo "$s $v jit=1 tape=1 L=200 d=0 n=3 ops=8 vals=4 empty=0.3 neg=1 seed=$k cover=2 > $o/w3_$k"; done
  echo "$s $v jit=1 tape=1 L=200 d=0 n=4 ops=8 vals=4 empty=0.2 seed=1 cover=2 > $o/w4"
  echo "$s $v jit=1 tape=1 L=200 d=0 n=6 ops=8 vals=6 empty=0.2 seed=1 cover=2 > $o/w6"; } > $o/jobs
xargs -P "$c" -d '\n' -I{} sh -c '{}' < $o/jobs
q="n=2 E=2 count=1 ops=16 vals=3 empty=0.2 seed=222"   # the scenario n2_22
{ for m in $(seq 1 48); do echo "timeout 600 $s $p jit=1 $q max=40000000000 cells=$(sed -n "s/.*at most \([0-9]*\) cells.*/\1/p" $o/n2_22) mut=$m skip=$o/n2_22 > $o/mut_$m"; done; } > $o/mutjobs
xargs -P "$c" -d '\n' -I{} sh -c '{}' < $o/mutjobs
echo "First.program:"; grep -h 'scenarios' $o/n[1-9]* | sed 's/^[0-9]* instructions; //'
echo "Second.program: $(grep -h -o 'init: .*' $o/start)"
echo "the second program with smaller numbers:"; grep -h 'scenarios' $o/w[2-9]* | sed 's/^[0-9]* instructions; //'
# the loop is the same in both programs: its first 281 and its last 1699 instructions, with the table between them. Numbers are counted from the end for the second part.
unrun() { local n; n=$(wc -l < "$1"); shift; cat "$@" | grep 'not run' | sort | uniq -c | awk -v f=$# '$1 == f' | awk -v n="$n" '$4 < 281 {print $4} $4 >= n - 1699 {print "end-" n - $4}' | sort; }
unrun $p $o/n[1-9]* > $o/unrun1; unrun $v $o/w[2-9]* > $o/unrun2
echo "instructions of the loop that were never run: $(wc -l < $o/unrun1) of 1980 in First.program, $(comm -12 $o/unrun1 $o/unrun2 | wc -l) also not in the second program with smaller numbers"
# noticed: the simulator says BAD (a wrong answer, a stop of the machine, a wrong recount). A mutant without a result, for example because the translation does not compile, is an error of this script.
noticed=$(grep -l '^BAD' $o/mut_[1-9]* | wc -l); [ "$(grep -l '^BAD\|BAD 0;' $o/mut_[1-9]* | wc -l)" = 48 ] || fail "a mutant has no result"
echo "mutants that were noticed: $noticed of 48 ($(cat $o/mut_[1-9]* | grep "^mutant" | sort -u | wc -l) different ones), $(cat $o/mut_[1-9]* | grep -c '^BAD.*counted again') of them by the recount"
echo "references counted again: $(cat $o/n[1-9]* $o/w[2-9]* | sed -n 's/.*counted again: \([0-9]*\) times.*/\1/p' | awk '{s += $1} END {print s}') times in the runs of the right programs"
grep -q 'init: too long' $o/start || { cat $o/start; echo "RAM RUN FAILED"; exit 1; }
! grep -h -A1 '^BAD' $o/n[1-9]* $o/w[2-9]* || { echo "RAM RUN FAILED"; exit 1; }
[ "$(cat $o/n[1-9]* $o/w[2-9]* | grep -c 'BAD 0;')" = "$(cat $o/jobs | grep -vc '/start')" ] || { echo "a run has no result: RAM RUN FAILED"; exit 1; }
[ -z "$(grep -L 'counted again: [1-9]' $o/n[1-9]* $o/w[2-9]*)" ] || fail "a run without a recount"
[ "$noticed" -ge 43 ] || fail "too few mutants were noticed"
grep -q 'instruction 312367,' $o/mut_28 && grep -q '^BAD.*counted again' $o/mut_28 || fail "mutant 312367"
echo "RAM RUN OK"
