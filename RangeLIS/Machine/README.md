# Three LIS structures as programs of a small machine

The theorems in `RangeLIS/Headline/` count steps of Lean functions in the cost model of the library. Here three of these structures are **programs of a machine**:

* **first theorem**: range LIS, deterministic, for every trade-off between assignments and queries (`Headline.CorridorWorst`);
* **second theorem**: the LIS of the whole array after every assignment, in `n^(1/3)` up to logarithms, with random words (`Headline.CubeSpace`);
* **third theorem**: range LIS with **both** operations in `n^(4/9)` up to logarithms, with random bits (`Headline.BelowHalf`).

Each of them is proved for two machines:

* a **word RAM**: `Ram.lean` (the machine), `RamIO.lean` (input, operations, answers), `RamStatement.lean`, `RamStatementWhole.lean` and `RamStatementBelow.lean` (the three theorems), 266 lines together. These files import only Mathlib and `Statement.lean`,
  from which they use the problem and the words for the bounds (`Op`, `lis`, `answer`, `Correct`, `Each`, `bits`), not its machine;
* a small **machine with pairs**, defined in one file, `Statement.lean`, which imports only Mathlib. The translator makes programs of this machine, and the RAM program executes them.

A reader who wants to know what is claimed on the word RAM reads these five files and the sections about data, the problem and the bounds of `Statement.lean`, and nothing else. For the machine with pairs: `Statement.lean`,
`WholeLIS` in `CubeFinalStmt.lean`, and `BelowHalfLIS` in `BelowRoomClaim.lean`.

## What is proved

### First theorem: range LIS

**`Ram.intervalLIS : Ram.IntervalLIS`** (`RamMain.lean`), without hypotheses. There is **one program of the word RAM** such that for all `a` and `ε > 0`, every `α` in `[0, 1]`, every array, every adaptive
policy and at most `n ^ a` operations, on words of `(1000 + 2 a) · bits` bits: all answers are right; no result of an instruction is too large for a word; preprocessing, **every single** assignment and **every
single** query stay within the numbers of instructions of the statement; and the memory has `N` cells, with the input in it. The bounds are those of the next theorem, with another constant `C`. The program
does not know `ε`. **`Ram.First.program_words`** is the same with the name of the program, `Ram.First.program`, and for any longer words. This program is
a definite list of 314,001 instructions: 1,980 are the loop, the others write a table of 13,054 pairs into the memory (see "The word RAM"). It was run on small arrays (see "Runs of the RAM programs").

**`Space.intervalLIS : Final.IntervalLIS`** (`SpaceFinal.lean`), without hypotheses. There are two programs such that for all `a` and `ε > 0`, every `α` in `[0, 1]`, every array, every adaptive policy and at
most `n ^ a` operations, on words of `(1000 + 2 a) · bits` bits: all answers are right, no number is ever too large for a word, preprocessing, **every single** assignment and **every single** query stay
within the times of the statement, and **at every moment** at most `N` pairs are in use, that is, can be reached from the program and its registers. The bounds are in the statement; each has one factor
`C · bits`, where `C` depends only on `a` and `ε`. The programs can know `a` from the word size, but not `ε`.

**`Top.IntervalLIS_time : IntervalLISTime`** (`FinalMainTime.lean`) is the same with `(s + 1) * N` in place of `N`, where `s` is the number of operations: a theorem about time, correctness and word size
only. It follows from the first (`Top.time_of_full`). It is kept because it is proved without the files `Space*.lean`: who doubts the argument about memory still has the times.

**`Top.explicit_run`** (`FinalNumbers.lean`) is the same run with its numbers, without `ε` and `α`: one constant `k` such that for every `a` and every period `E` from `1` to `n + 1`, with `Φ = Phi 153 n` and
words of `L = (1000 + 2 a) · bits` bits, `k ≤ 10 ^ 37`, preprocessing takes `k L (n + 1) Φ` steps, an assignment `k L (n / E + 1) Φ`, a query `k L E Φ`, and at most `k L (n + E + 1) Φ` pairs are in use. These are at most
`D L n²` with an absolute `D` (`pairs_sq`; `D` is enormous, at least `k · 2 ^ 103937`, since it covers `Φ` for all `n`). That a machine with addresses needs no word size that depends on `ε` is proved in another
way: `Φ ≤ 2 ^ (153 (bits + 1))`, so all addresses of the RAM are words of `L` bits, for every `n` (`First.cells_fit` in `RamMain.lean`). `Top.interval_numbers` has both: these numbers, and the bounds of `IntervalLIS`.

**`Ram.Rc.exists_ram`** (`RcFinal.lean`) is the step between the two machines, for **every** pair of programs `init`, `prog`: there are a RAM program and a constant `C` such that `t` steps are at most `C (t + 1)`
instructions, for each single operation, and `C (tape + n + S + 1)` cells are enough if at every moment at most `S` pairs are in use, for any number of operations.

### Second theorem: the LIS of the whole array

**`Ram.wholeLIS : Ram.WholeLIS`** (`RamMainWhole.lean`), without hypotheses. There are **one program of the word RAM** and one constant `C` such that for all `a`, `e`, every array of `n ≥ 2` cells, every adaptive policy and at most
`n ^ a` assignments: with probability at least `1 - n^(-e)` over the random words, every answer is the length of the LIS after the assignment, **every single** assignment takes at most `n^(1/3) · b` instructions, preprocessing at most
`n · b`, and the memory has `n · b` cells, with the random words and the array in it. Here `b = C · d³ · bits^47` with `d = 2 a + e + 8`; words have `(1000 + d) · bits` bits, and there are `64 d · bits` random words.
This is Monte Carlo, also for time and memory: on the other random words nothing is said, also not that the program halts.

**`Ram.Second.explicit`** (the same file): this holds with `C = 2 ^ 1000` and the program `Ram.Second.program`, also for longer words. The program is a definite list of 736,701 instructions; the loop is that of the first program,
the table has 30,742 pairs.

**`CubeFinal.whole_lis : CubeFinal.WholeLIS`** (`CubeFinalWhole.lean`), without hypotheses: the same for the machine with pairs, with the same numbers; the space is the number of pairs that can be reached, at every moment.
`CubeFinal.claim` (`CubeFinalNumbers.lean`): with `C = 2 ^ 951`.

**It is about growth only.** Because of `bits^47` the bound `n^(1/3) · b` is above `n` for all `n` up to about `2 ^ 676`, even with `C = 1`, and with the proved `C = 2 ^ 1000` up to about `2 ^ 2300`.

### Third theorem: range LIS, both operations below `√n`

**`Ram.belowHalfLIS : Ram.BelowHalfLIS`** (`RamBelowJoin.lean`), without hypotheses. For all `a`, `c` there are **one program of the word RAM** and numbers `W`, `C`, `k` such that for every array of `n ≥ 1` cells without empty ones, every
adaptive policy, words of `W · bits` bits and `512 (2 a + c + 12) · bits²` random bits, with `b = C · bits^k`:

* **On every string of random bits**, for any number of operations, also after wrong answers: preprocessing takes at most `n · b` instructions, **every single** query at most `n^(4/9) · b`; in every prefix of the run the assignments take
  together at most `n^(4/9) · b` times their number; and the memory has `n · b` cells, with the random bits and the array in it.
* **With probability at least `1 - (64 (n + 2))^(-(c + 1))`** all answers to the first `n ^ a` operations are right, in a run with these times.

The time of an assignment is amortised, and one of them can take long: some build a part of the structure anew.

**`Ram.Third.explicit`** (`RamMainBelow.lean`) says what depends on what: the program and `k` depend on `a` and `c` only, `W` can be any number from some `W₁` on, and `C` is then a constant times `W`.

**`BelowJoin.below_lis : BelowRoom.BelowHalfLIS`** (`BelowJoin.lean`), without hypotheses: the same for the machine with pairs; the space is the number of pairs that can be reached, at every moment.

**`Ram.Third.numbers`** (`RamBelowNumbers.lean`): the same with numbers, without hypotheses. `k = 214` for all `a`, `c`; every `W ≥ 12200 + 32 (a + c)`; `C = 2 ^ (4112 + 5 (a + c)) · W`.

**`Ram.paper_form`** (`RamBelowPaper.lean`): the form of the paper. For each `β`, values up to `n ^ β`, `n ^ β` operations and error `n ^ (-β)`, all bounds with `log n` only.

**It is about growth only.** `n^(4/9) · b < n` means `n > b^(9/5)`. With `k = 214`, `C = 1` and `B = n` this is so only from about `n = 2 ^ 4699` on, and with the `C` of the proof (`a = c = 0`) from about `n = 2 ^ 12677` on (computed outside Lean). The
second bound of the theorem with counted steps, `C n^(17/36)` without logarithms, is not carried over to the machines.

**The words are long.** A word has `W · bits` bits with `W = 12200` for `a = c = 0`. This is `O(log (n + B))`, but more than any computer has in one word: for numbers of 60 bits a computer would need more than 11,000 words of 64 bits for each
of ours. Part of it is slack: with 1100 in place of the summand 2000 in `roomG` (`BelowJoinWide.lean`) the proofs still go through. Nobody has tried to make `W` small.

**Values.** Times, memory and random bits have logarithms of `n + B`, not of `n`. For values up to `n ^ β` this is the same; for much larger values the theorem with counted steps says more.

### The three theorems next to each other

| | 1 `IntervalLIS` | 2 `WholeLIS` | 3 `BelowHalfLIS` |
|---|---|---|---|
| Problem | ranges | whole array | ranges |
| Program | one for all | one for all | one for each `(a, c)`; they differ in three numbers |
| Bits of a word | `(1000 + 2 a) · bits` | `(1008 + 2 a + e) · bits` | `(12200 + 32 (a + c)) · bits` |
| Constants | `C(a, ε)`, not given | `C = 2 ^ 1000`, 47 logarithms | `C` above, 214 logarithms |
| Time of an assignment | each | each | amortised |
| Times and memory hold | always | with the probability only | for every string of random bits, also after a wrong answer |
| Number of operations | `n ^ a` | `n ^ a` | any (right answers: `n ^ a`) |
| Error | none | `n ^ (-e)` | `(64 (n + 2)) ^ (-(c + 1))` |
| Empty cells | yes | only at the start | no |

### About the statements

For every program of the machine with pairs:

| Theorem | File | What it says |
|---|---|---|
| `answer_isGreatest` | `Problem` | the answer to `(l, r)` is the largest number of filled positions in `l … r` at which the array increases strictly |
| `answer_query`, `lis_eq`, `update_all` | `Problem` | the problem is that of the step-counting theorems |
| `correct_iff` | `Problem` | `Correct`: each answer is that for the array after all operations up to this one |
| `Run.unique` | `RunFacts` | operations and answers are determined by the programs, the tape, the array and the policy |
| `step_local`, `steps_grow` | `Locality`, `Safe` | a step looks at most at three pairs, and makes at most three |
| `PlayTo.fine` | `Addresses` | all numbers that are ever stored are words, and all addresses exist |
| `addresses` | `Addresses` | with polynomial times and at most `n ^ a` operations, addresses are `O(1)` words |
| `steps_rename` | `Rename` | which addresses pairs have does not matter |
| `size_le` | `Reuse` | if no pair is dead, there are at most as many pairs as `Within` allows |
| `must_read`, `no_free_preprocessing` | `MustRead` | no programs answer without steps that read the array; a statement that promises this is false |
| `answer_full`, `update_double` | `Empty` | arrays with empty cells reduce to arrays without |

## What is only by reading

1. That the definitions in `Ram.lean`, `RamIO.lean`, `RamStatement.lean`, `RamStatementWhole.lean`, `RamStatementBelow.lean`, `Statement.lean`, `WholeLIS` in `CubeFinalStmt.lean`, and `BelowHalfLIS` in `BelowRoomClaim.lean`, mean what they should. The table above helps, but does not replace reading them.
2. That the machine of `Ram.lean` is a word RAM: 32 registers, one unit of time for each instruction, also for multiplication and division, no bit operations, and words of `(1000 + 2 a) · bits` bits (in the second theorem `(1008 + 2 a + e) · bits`; in the third `(12200 + 32 (a + c)) · bits`). That is
   `O(log (n + B))`, but with this constant it is not the word of a real computer, which would need hundreds or thousands of its words for each of ours. That the machine **with pairs** is close to a word RAM need not be read any
   more: `Ram.Rc.exists_ram` proves it, for the time and for the memory, and `Ram.intervalLIS`, `Ram.wholeLIS` and `Ram.belowHalfLIS` do not speak of pairs.
3. Memory is counted in cells of the RAM. The code of the program is not in this memory; it is a constant: 314,001 instructions for the first theorem, 736,701 for the second. The largest number in a `const` of the first is 65,269, the place of the reference count of the last pair in the table; of the second it is `2 ^ 301`, a budget in the program of the heap
   machine. Jump targets are numbers, too: in the first program they go up to 314,000. (`Checks/ProgramSize.lean` proves the two lengths and the two largest numbers.) The program of the third theorem, `Third.program a c` (`RamProgBelow.lean`), has 948,698 instructions for all `a`, `c`: its table has 39,603 pairs, and only four `const` instructions contain a
   number of the theorem: `limK a c`, `211`, `a` and `c`. For the machine with pairs, the statement does not count the pairs of `prog` while `init` runs; the RAM counts them.
4. Times in an event are upper bounds: a run may be given more steps than it needs, never fewer.
5. The period `⌈(n + 1)^α⌉` is an input of `init`; no program computes it.
6. The constant `C` of the first theorem. It exists, and the statement says nothing about its size. The one of the proof is astronomical. It is above `10 ^ 33` for every `ε`, because the constants of the certificates are generous
   (`opsK` in `TypeRec.lean` is `10 ^ 30`) and the programs are counted as trees (`prog` alone has 24,094,832 pairs). And it has to cover `Φ = 2 ^ (153 √(log n · log log n))` by `n ^ ε` for all `n`: for `ε = 1` it is
   already above `2 ^ 103937`, and it grows when `ε` gets smaller. So the bounds say nothing about real sizes. The numbers of `explicit_run` do not have this second part. Much of the first is made by the proof: it bounds the number of RAM instructions for one step by the length of the program, but in test runs it was never above 156, for programs of 2,297 to 159,315 instructions. The factor `bits` is about `log₂ (n + B)`, so
   the bounds are weak for very large values.
7. Small cases: for `n = 1` or `a = 0` the first statement covers at most one operation. The second leaves out `n = 1`, and says nothing for `e = 0`, because a probability of at least `0` is no claim.
8. The random words of the second theorem and the random bits of the third are uniform and independent, and the policy does not see them; it sees all answers. The bound for the probability is about the whole run at once.
9. The programs of the second theorem were run on the machine with pairs only, for `n` = 2, 3 and 6 (210 runs, 10,678 assignments, no wrong answer). At these sizes the answers do not depend on the random
   words, and about a third of the code does not run. `Ram.Second.program` was only started, see "Runs of the RAM programs".
10. For the third theorem the Lean functions were run together with the conditions of the programs, not the programs: 34 runs with `n ≤ 8` that begin with the real preprocessing, then assignments and queries, no false
   condition. At these sizes every part of the structure is of the smallest kind (a leaf). The other two kinds ran only with small parameters chosen by hand, for `n ≤ 5`. The programs themselves were run on the machine with pairs: 1,180 runs with 6,149 assignments and 32,440 queries, no wrong answer, most of them for `n ≤ 9` and the largest, two assignments and six queries, for `n = 260`.
   For `n < 65,536` the answers cannot depend on the random bits (by reading), and about 30 % of the code never ran, among it the layers that use the bits; these ran only with smaller constants. So the runs do not test the probability or the growth. The RAM program of this theorem was run only for `a = c = 1` and `n ≤ 3`; each run has at most one assignment, and only three runs have one, and it changes an answer: see "Runs of the RAM programs".
11. The third theorem has no empty cells. That the program reads the random bits only in preprocessing is part of the statement for the machine with pairs (the tape is empty afterwards), but not of the one for the RAM, where
   the bits stay in the memory.

The programs are made by a meta program (the translator). It need not be trusted: the theorems are about its output, and the kernel checks them.

## How it works

### Machine, certificates, translator

`Basic.lean` has the machine on trees (`V`): a value is an integer or a pair, a program is a value, and `Ev σ c x v t` says that the program `c` on `x` returns `v` within `t` steps. A **certificate**
`Cert σ n K ρ e c E k` says that the program `c` computes the Lean term `e`, in time proportional to the counted steps of `e`. The command `translate f` finds the program of a definition of the library
and proves its certificate; `encode T` says how a type is stored. The definitions of the library are not changed.

A counted step may cost `O(L)` steps of the machine, `L` the word length. This pays for what the cost model does not charge: arrays are balanced trees (`Arr.lean`), and `Nat.log 2` is a loop (`Log.lean`).
Deferred work is a stored state of the machine, run in parts by an interpreter (`Interp.lean`, `Later.lean`).

### The first theorem

A certificate has conditions `f.Safe`: every number that `f` makes fits into a word. The files `Safe*.lean` prove them for the three operations. The files `Heap*.lean` turn a run on trees into a run of
the machine of `Statement.lean`, with the same steps. `Final*.lean` put the parts together with `Headline.CorridorWorst`.

Memory: a step makes at most three pairs, so inside one operation the bound comes from the time. **Between** operations it needs a proof (`Space*.lean`): what the words of the state reach does not add up from
one period to the next, because a new snapshot is made only from the array and the list of assignments. A deferred job does not keep the old state, because it is ordered by a function of its own (`orderT`, see `SpaceAssign.lean`); `SpaceOrder.lean` has the general reason.

### The second theorem

1. **Counted steps.** The structure is `cubeSpace` (`RangeLIS/CubeSpace`, `CubeOuter`, `CubeBlock`). On a tape that supports the arrays of the run every answer is right, and every assignment costs `n^(1/3)` counted steps up to
   logarithms. This is a theorem of the library.
2. **Programs.** The translator makes programs from these definitions (`Blocks*.lean`, `CubeOrder.lean`, `CubeMachine.lean`), with certificates: a counted step takes at most `10 ^ 70 · L` steps of the machine, **if** all numbers fit into
   words and each job that is ordered costs at most `lim` counted steps, `lim` the largest number of steps that may be counted. These conditions are `StartSafe` and `StepSafe`. The parameters and the ranks are computed by the
   programs from `n`, `d` and the tape (`CubePrep.lean`).
3. **The conditions hold on a good tape**: `start_ok`, `step_ok` (`CubeFinalJoin.lean`). From below: the indices inside a block (`BlocksSafe*.lean`, `BlocksClaims.lean`), the layers and short windows, one block (`block_build`,
   `block_make`, `block_external`, `block_event`), the chain of blocks (`slowStart_safe`, `slowStep_of`, `assign_safe`), the outer structure (`spaceStart_upto`, `spaceStep_of`). The bounds on the numbers come from the size theorems
   of the library (`Size*.lean`) and hold on every tape; the bounds on the costs of the jobs (`CubeJobs.lean`) hold on good tapes only. Every number is compared with a polynomial in `n + B` and `d`, and the word size gives room for
   it (`Wide`, `CubeFinalGround.lean`).
4. **One good tape**: `one_run` (`CubeFinal.lean`), by induction over the assignments (`run_ok`). The space bounds the pairs that can be reached, at every step (`CubeRoom.cube_play`): the structure that answers is replaced after every
   `2 T²` assignments (`T` is about `n^(1/3)`) by one that was made from the array and the list of assignments alone.
5. **Most tapes are good**: `good_tapes` (`CubeFinalTape.lean`). This gives `wholeLIS_of`, and with `start_ok`, `step_ok` the theorem.
6. **On the RAM**: `Ram.Rc.ram_play`, as for the first theorem, with an explicit constant (`CubeRoomNumbers.lean`, `CubeFinalNumbers.lean`).

### The third theorem

1. **Counted steps.** The structure is `rangeLisS` (`RangeLIS/BelowHalf`): a file of the values, a sampled index with an epoch that is built anew from time to time, and limits after which an operation is stopped. The theorem of the library
   gives the times on every tape, the memory, and the probability that all answers are right.
2. **Programs.** The translator makes the three operations of an epoch (`BelowLayers.lean`); it shares the indices inside a block with the second theorem (`Blocks*.lean`). The loop over the phases of an assignment is written by hand
   (`HandLoop*.lean`, `HandPush.lean`), because the generated one would keep all earlier states on its stack. The frame around the epoch is in `BelowTop.lean`, and the three programs with their certificates in `BelowFinal.lean`.
3. **Stopped operations.** On a bad tape no bound for the cost of a job is known, and its numbers may be too large for a word. `stop_ev` (`BelowStop.lean`) runs a job inside of the machine for a limited time and says exactly when the
   Lean program stops it. For a job that is stopped nothing is assumed about its cost or its numbers.
4. **Memory.** `BelowRoom*.lean`: every operation keeps the bound at every moment, for any number of operations. `below_half` (`BelowRoom.lean`): the theorem follows from `SafeStmt`, the conditions that all numbers fit.
5. **The conditions hold on every tape**: `safe_stmt` (`BelowJoin.lean`). The only hypothesis on the machine is that it has room (`Wide`; for an epoch, `Place` in `BelowPlace.lean`); `Wide.place` (`BelowJoinWide.lean`) goes from one to the
   other. The parts: a query (`epoch_ask`, `BelowAskTop.lean`), one phase of an assignment (`ePush_safe`, `BelowEvent.lean`), a new epoch (`renew_safe`, `BelowSafeRenewEpoch.lean`), the file (`file_build`, `assign_wide`), the parameters
   (`start_numbers`, `BelowJoinStart.lean`), the frame (`loop_safe`, `BelowTurn.lean`). The bounds on the numbers in a state come from the size theorems of the library (`BelowHalf/Size*.lean`), for every tape.
6. **On the RAM**: `Ram.Rc.exists_ram`, as for the other two. There the words must also be long enough for the addresses, whose number contains `C`; `below_words` (`BelowRoomWords.lean`) shows that `C` grows only like `W`.

### Four conditions that were false at first

A condition can be false on every machine without anyone noticing, and then a theorem with this condition says nothing. It happened four times while the second theorem was proved. No program of the library was changed for it, only
what the translator asks for, or a hypothesis. The present conditions are proved; a proof that the first ones are false is kept, because the same mistake is easy to make again:

| What was asked at first | Why no machine satisfies it | Proof |
|---|---|---|
| the operations of a block are right for all lengths `n` and strips `(l, r]` | the width `r - l` has to fit into a word | `blocks_never` (`CubeNever`) |
| an entry of a tree in a short window is right at all rows of at most half a word | it asks the profile at the row before | `entry_never` (`CubeNever`) |
| the trees may be asked only at columns `j` for which `j - 1` is also at most half a word | the search asks at all columns of at most half a word; false as soon as a short window near the least column has a tree | `search_never` (`CubeSafeNever`) |
| `block_make` without the hypothesis `M ≤ lim` | a logarithm is computed with counted steps, and nothing bounds `M` by the limit | `make_never` (`CubeSafeMakeNever`; one machine, not all) |

`CubeVoid` shows the opposite mistake: a function that may be called nowhere, so that a certificate is about no input.

The third theorem has one more case, not in a condition that the translator makes but in a hypothesis of a lemma: a change of a maximum is safe only if the two rows that the change reports as its hull are small
(`claim_false` in `BelowSafeDualFalse.lean`). And its conditions are about something: `wide_exists` (`BelowRoomTest.lean`) proves that a real machine is `Wide` for all `n` and `B`, `file_real` and `views_real` (`BelowFileTest.lean`,
`BelowSpaceTest.lean`) use this for the file and for the small pieces of an epoch.
`safe_possible` (`BelowPossible.lean`) has the hypotheses of `SafeOk` together for states that the program reaches and in which every assignment works, but only for words that are long enough for the given input: the `W` there may depend on
the array and the assignments.

So that this cannot stay unseen in the second theorem: `start_ok`, `step_ok` prove the conditions for the runs of the theorem; `step_possible` (`CubeFinalStep.lean`) proves that the hypotheses of `StepOk` can hold together, for states that the program
reaches; there are examples on a machine with words of 1024 bits (`*Test*.lean`, `CubeSafeSpot.lean`).

### The word RAM

(`Rc*.lean`) A word of the machine with pairs is two words of the RAM, a tag and a number or address. A pair is five cells: its four words, and the number of references to it, from registers
and from other pairs. When this number becomes `0`, the pair is dead: its cells go on a list, and nothing else happens. A new pair takes the first five cells of this list, and only then the two references in
them are given up. So a step takes a constant number of instructions in the worst case. New cells are used only if no pair is dead; then every pair with cells can be reached (there are no cycles), so there are
at most as many as `Within` allows (`RcReuse.lean`). The program is one loop; a register says what a round does: a step, the start or the end of an operation, or a part of the input. First it writes the two
programs `init` and `prog`, then it turns the array into a list, in two passes, in the cells of the input.

As trees the two programs of the first theorem have 25 million pairs, but only 13,054 different ones. The RAM program writes each of these once (`First.tab`, `RamTable.lean`; `Second.tab`, `RamTableWhole.lean`; `Third.tab`, `RamTableBelow.lean`). A meta
program finds them (`RcMake.lean`); the kernel checks that the table stands for the two programs, one proof step for each pair. That a run does not change when equal parts are stored once, and needs no more pairs, is
`Play.share` (`HeapShare.lean`). `Rc.ram_play` (`RcMain.lean`) is the step between the two machines for any table, `Rc.exists_ram` for the two trees themselves.

## Files

| Purpose | Files, in the order of reading |
|---|---|
| **The statements on the word RAM** | `Ram` (the machine), `RamIO` (input, operations, answers), `RamStatement` (first theorem), `RamStatementWhole` (second), `RamStatementBelow` (third) |
| **The statements on the machine with pairs** | `Statement`, `WholeLIS` in `CubeFinalStmt`, and `BelowHalfLIS` in `BelowRoomClaim` |
| What the statement means | `Facts`, `Safe`, `RunFacts`, `Addresses`, `Rename`, `Reuse`, `Locality`, `Problem`, `MustRead`, `Empty` |
| The machine on trees, and certificates | `Basic`, `Attr`, `Cert`, `Rules`, `Arith`, `Switch` |
| The translator (meta code) | `TacBase`, `TacTypes`, `TacConst`, `TacTerm`, `Tactic`, `Args`, `CubeHalf` (functions as arguments), `Translate`, `Derive`, `Auto`; what several programs share: `Shared` |
| Arrays, passes, logarithm, deferred work | `Arr`, `ArrRules`, `Passes`, `PassSafe`, `Pairs`, `Log`, `Interp`, `Later` |
| Functions with a count written by hand | `HandPass`, `HandAnt`, `HandKer` |
| The structure: blocks, snapshot, the three operations | `Body`, `Rec`, `TypeRec`, `RecPut`, `RecSnap`, `RecWorst`, `RecFinal` |
| Numbers fit: preprocessing and assignments | `SafeKer`, `SafeKerBuild`, `SafeKerSw`, `SafeBuildNum`, `SafeKerSnap`, `SafeBuild`, `SafeAssign`, `SafeTop` |
| Numbers fit: queries | `SafeAskSel`, `SafeAskConv`, `SafeAskPaths`, `SafeAskTest`, `SafeAskScreen`, `SafeAskPoints`, `SafeAskProf`, `SafeAskLeaf`, `SafeAskSweep`, `SafeAskNode`, `SafeAskPut`, `SafeAsk`, `SafeAskTop` |
| From trees to the heap | `HeapDefs`, `HeapMatch`, `HeapStep`, `HeapInv`, `HeapSpace`, `HeapRun` |
| The run, and the theorem about time | `FinalProg` (the two programs), `FinalParts`, `FinalNum`, `FinalRun`, `FinalCore`, `FinalTime`, `FinalMainTime` |
| Memory between two operations | `SpaceReach`, `SpaceBox`, `SpaceLogic`, `SpaceAssign`, `SpaceTree`, `SpaceOp`, `SpaceKeep`, `SpaceNum`, `SpaceMain`, `SpaceOrder` |
| **The first theorem on the machine with pairs** | `FinalSpace`, `FinalMainSpace`, `SpaceFinal`; its numbers without `ε`: `FinalNumbers` |
| RAM programs with `if`, arithmetic, more memory | `RamCells`, `RamCode`, `RamProg`, `RamArith`, `RamPair` |
| Reference counts: cells, programs, one step | `RcCount`, `RcReuse`, `RcOwn`, `RcOps`, `RcSpec`, `RcNew`, `RcProg`, `RcPrim`, `RcStep` |
| A run, an operation, the input, every pair of programs | `RcRun`, `RcOp`, `RcTurn`, `RcBuild`, `RcBoot`, `RcInput`, `RcImage`, `RcTable`, `RcStart`, `RcPlay`, `RcSize`, `HeapShare`, `RcMain`, `RcFinal` |
| Two programs as a table that the kernel can check | `RcTab`, `RcFill` (the numbers of the third theorem are filled in), `RcMake` (meta code) |
| **The first theorem on the word RAM** | `RamTable`, `RamMain` |
| | **For the second theorem; the third shares the files up to `BlocksClaims`:** |
| A fact for the translator: the depth of a product is paid for | `StripBits` |
| More functions with a count written by hand | `HandSearch`, `HandTree`, `HandProd`, `HandBounds` |
| The indices inside a block, translated | `BlocksTree`, `BlocksStore`, `BlocksSel`, `BlocksStrip`, `BlocksSnap`, `BlocksWave`, `BlocksLegs`, `BlocksFace`, `Blocks`, `BlocksOps` |
| Their numbers fit | `BlocksRoom`, `BlocksSafe*`; all results together: `BlocksClaims` |
| The program | `CubeTree`, `CubeOrder`, `CubeTypes`, `CubePrep`, `CubePrepSafe`, `CubeTop`, `CubeMachine`; not used by it: `CubeWidth` |
| Its jobs are cheap on a good tape | `CubeJobs` |
| Numbers fit: one block | `CubeOwn`, `CubeSpot`, `CubeSafeNums`, `CubeSafeTree`, `CubeSafeRows`, `CubeSafeCut`, `CubeSafeLayer`, `CubeSafeLayerOps`, `CubeSafeLayerReal`, `CubeSafePart`, `CubeSafePartReal`, `CubeSafeTidy`, `CubeSafeTidyBlock`, `CubeSafeCalmTab`, `CubeSafeCalmGen`, `CubeSafeCalm`, `CubeSafeCalmFound`, `CubeSafeEventGen`, `CubeSafeEvent` |
| Numbers fit: the chain, the outer structure | `CubeSafeChain`, `CubeStartSafe`, `CubeSafeSlow`, `CubeSafeWalk`, `CubeSafeAssign`, `CubeFit`, `CubeSafeSpace` |
| Memory | `CubeRoomRules`, `CubeRoomShape`, `CubeRoomDefs`, `CubeRoomProg`, `CubeRoomStep`, `CubeRoomKeep`, `CubeRoom`, `CubeRoomPlay`, `CubeRoomRun`, `CubeRoomReal` |
| The run, the probability, the numbers | `CubeFinalStmt`, `CubeFinalInit`, `CubeFinalProg`, `CubeFinalTape`, `CubeFinalLim`, `CubeFinalReal`, `CubeFinalRun`, `CubeFinal`, `CubeFinalFar`, `CubeFinalGround`, `CubeFinalJoin` |
| **The second theorem on the machine with pairs** | `CubeFinalWhole`; its constant: `CubeFinalFacts`, `CubeRoomNumbers`, `CubeFinalNumbers` |
| **The second theorem on the word RAM** | `RamTableWhole`, `RamMainWhole` |
| Not used by it: its hypotheses can hold together, for states that the program reaches | `CubeFinalBig`, `CubeFinalEyes`, `CubeFinalKept`, `CubeFinalState`, `CubeFinalStep` |
| Not used by it: the conditions of the indices where every number fits | `FreeSafe`, `BlocksFree` |
| Examples | `BlocksTest`, `BlocksTest*`, `CubeSafeSpot`, `CubeSafeTest`, `CubeSafeCalmTest`, `CubeSafeEventTest` |
| Why a condition has its present form | `CubeNever`, `CubeSafeNever`, `CubeSafeMakeNever`, `CubeVoid` |
| | **Only for the third theorem:** |
| A loop over a list that keeps nothing on the stack | `HandWords`, `HandLoop`, `HandReach`, `HandUnder`, `HandFrame`, `HandLoopWords`, `HandLoopSpace`, `HandLoopMain` |
| The program for n^(4/9), translated: an epoch, and the loop over the phases of an assignment | `BelowLayers`, `BelowLoop`, `HandPush` |
| A job that is stopped, however expensive it is | `BelowAbove`, `BelowStep`, `BelowRun`, `BelowFree`, `BelowStop`, `BelowGuard`, `BelowSetting` |
| The frame around an epoch, how a state is stored, and the three operations | `BelowTypes`, `BelowUp`, `BelowJobs`, `BelowWith`, `BelowTop`, `BelowTape`, `BelowFinal` |
| Its memory, and the theorem from its conditions | `BelowRoomRules`, `BelowRoomTree`, `BelowRoomCost`, `BelowRoomNum`, `BelowRoomHead`, `BelowRoomInit`, `BelowRoomPush`, `BelowRoomTurn`, `BelowRoomLoop`, `BelowRoomFold`, `BelowRoomAssign`, `BelowRoomProg`, `BelowRoomStep`, `BelowRoomRun`, `BelowRoomPlay`, `BelowRoomClaim`, `BelowRoom`, `BelowConst`, `BelowRoomSizes`, `BelowRoomWords` |
| Its numbers fit: the place of an epoch, and its parts when they are new | `BelowPlace`, `BelowStartPlace`, `BelowStartOwn`, `BelowStartTree`, `BelowStartStores`, `BelowStartSel`, `BelowStartTwo`, `BelowStartLayers`, `BelowStartMake`, `BelowStartPiece`, `BelowStartPart`, `BelowStartLeaf` |
| Its numbers fit: what is read (indices, vectors, selectors) | `BelowAskSpace`, `BelowAskKit`, `BelowAskRoot`, `BelowAskSel`, `BelowAskSeed`, `BelowSafeSetup`, `BelowSpaceOf` |
| Its numbers fit: one maximum and its changes | `BelowSafeDualStore`, `BelowSafeDualRows`, `BelowSafeDualEdit`, `BelowSafeDual`, `BelowSafeDualEvent` |
| Its numbers fit: one name, a ticket, a wave, a query | `BelowSafeCell`, `BelowSafeTermCtx`, `BelowSafeTerm`, `BelowAskLeaf`, `BelowAskView`, `BelowAskName`, `BelowSafeTicketEyes`, `BelowSafeTicket`, `BelowAskTop` |
| Its numbers fit: one phase of an assignment, at every term | `BelowReady`, `BelowStartKit`, `BelowRoute`, `BelowRouteTop`, `BelowSafeLowOwn`, `BelowSafeLowMask`, `BelowSafeLow`, `BelowSafeLowKit`, `BelowSafeLowLeaf`, `BelowEvent` |
| Its numbers fit: a new epoch, the file, the frame | `BelowStartRoute`, `BelowStartHigh`, `BelowStartTerm`, `BelowSafeRenew`, `BelowSafeEpoch`, `BelowStartEpoch`, `BelowSafeRenewEpoch`, `BelowFileGap`, `BelowFileStep`, `BelowJoinWide`, `BelowFileWide`, `BelowFileBuild`, `BelowTurn` |
| **The third theorem on the machine with pairs** | `BelowJoinParts`, `BelowJoinStart`, `BelowJoin` |
| **The third theorem on the word RAM** | `RamStatementBelow`, `RamSame`, `RamMainBelow`, `RamBelowJoin`, `RamBelowNumbers`, `RamBelowPaper`; with its program: `RamTableBelow`, `RamProgBelow` |
| Not used by it: its hypotheses can hold together, for states that the program reaches | `BelowStoreBig`, `BelowStoreEyes`, `BelowStoreKept`, `BelowStoreTerm`, `BelowStoreState`, `BelowWork`, `BelowPossible` |
| Examples on real machines; why a lemma has its hypothesis | `BelowRoomTest`, `BelowFileTest`, `BelowSpaceTest`, `BelowSafeTicketTest`, `BelowSafeDualTest`, `BelowSafeDualFalse` |
| Imports all of these | `All` |

`Safe.lean` is about every run of the machine; the other `Safe*.lean` are about the conditions `f.Safe` of our programs. `SpaceTree.lean` uses `RangeLIS/Corridor/CellsMain.lean`, which is a part of the library.

## Build and check

In the root of the project:

```bash
lake build Machine     # all files; 9 minutes on 8 cores if the library is built; the largest process has 12 GB
scripts/check_machine.sh         # sources, build, trusted definitions, axioms
scripts/run_ram.sh 8             # a test, not a proof: runs the RAM programs on small arrays, see below; 11 minutes with 4 processes, 21 GB
```

### Runs of the RAM programs

The runs are a test, not a proof. `Checks/RamExport.lean` writes the programs to files, `scripts/ram_sim.cpp` is the machine of `Ram.lean` as an ordinary program, and `scripts/run_ram.sh` runs them and compares every answer with brute force.

*Are the files the programs of the theorems?* `Checks/ProgramSize.lean` proves the lengths of `First.program` and `Second.program`, and `Checks/ProgramPrint.lean` proves a fingerprint of each: all instructions as the digits of one number,
modulo the prime `2 ^ 127 - 1`. `run_ram.sh` computes both from the files, and stops if a number is not that of the theorem. So the files are the two programs, except for an accident that is very unlikely.

*Is the simulator the machine?* This is tested, not proved. On 100,000 random programs with words of 0 to 300 bits, many of which stop early, it makes the same steps and ends with the same registers and cells as another interpreter, which was written from `Ram.lean` alone and compared with `Ram.step` itself on 20,000.

*Are references counted right?* After preprocessing and after each operation the simulator counts all references again. In all runs of the first program and of the changed second program the count of every pair is the number of references to
it, and no pair is lost. (For `First.program` and `Second.program` this is proved, for all runs: `Counted.count`.)

**`First.program`**, with the word size of the theorem: 34 runs with 1 to 9 entries, 198 assignments and 198 queries, about 2 · 10¹² instructions. Every answer is right and no instruction stops the machine. At most 134,484 cells were in
use, 65,270 of them for the table; the numbers have at most 476 bits. Instructions for one operation, in single runs of up to 16 operations:

| `n` | period `E` | preprocessing | assignment | assignment that ends a period | query |
|---|---|---|---|---|---|
| 1 | 2 | 5.0 · 10⁷ | 2.4 · 10⁵ | 9.1 · 10⁹ | 8.8 · 10⁴ to 1.1 · 10⁸ |
| 2 | 2 | 1.7 · 10⁸ | 3.7 · 10⁵ | 3.0 · 10¹⁰ | 1.2 · 10⁵ to 2.0 · 10⁸ |
| 3 | 2 | 3.9 · 10⁸ | 3.2 to 4.9 · 10⁵ | 7.9 · 10¹⁰ | 3.8 to 5.9 · 10⁸ |
| 5 | 3 | 1.2 · 10⁹ | 5.7 to 6.2 · 10⁵ | 2.3 to 2.5 · 10¹¹ | 7.1 · 10⁹ to 1.2 · 10¹⁰ |
| 9 | 10 | 5.8 · 10⁹ | 4.0 to 7.5 · 10⁵ | more than 6 · 10¹¹ (stopped) | 1.7 · 10⁹ to 3.7 · 10¹⁰ |

*Never run:* 354 of the 1,980 instructions of the loop; 335 of these are also not run by the changed second program below. They are cases of general macros that did not occur, for example a dead pair while the input is read, a pointer that is dropped where the value is always a number, or the division of a
negative number.

*Planted errors:* 48 programs with one changed instruction were run on one array with `n = 2`; two errors were drawn twice, so 46 are different. 43 of the 48 (41 of the 46) are noticed: they give a wrong answer, stop, need more cells than the
right program, or fail when the references are counted again. Two of them only the recount finds:

* 312367 writes the count of a new pair at a wrong place. The count then keeps the old link of the list of dead pairs, a large number, and the pair is never free again. As long as a period lasts the right program keeps these pairs, too; when it ends, they
  are lost. The number of cells does not show this soon: after preprocessing with `n = 1`, 1,582 of the 16,608 places for pairs are free, so about a thousand pairs must be lost before it grows;
* 313531 makes the counts of parts of the two programs too large. Parts of `prog` are never free anyway. Parts of `init` can be: in the right program 159 places of the table are free again after preprocessing. No lost pair was found with this error,
  but the counts are wrong.

The other five are not noticed. The reasons are by reading the code:

* four change nothing in any run: a number on the empty stack, where only "no pointer" is asked (instruction 194); a register that gets the value that it has (312509); a test for a case that was handled before (313112); a test
  whether a reference is the last one, where the code always has a second one (313844);
* one returns `-1` in place of `1` for "less" (313140), and in these runs only "zero or not" is asked.

**`Second.program`** cannot be run to the end. On the machine with pairs, preprocessing alone takes more than 10¹⁵ steps for `n = 2`, because the budgets for the jobs contain numbers like `2 ^ 301`. So only its first 10¹¹ instructions were run,
for `n = 2`: nothing stops them. To test the way from the heap machine to the RAM, the same Lean functions make a program from the table with six smaller numbers (`RamExport.small`: five in the budgets, and the `32` in the number of
repetitions). **It is not `Second.program`, and no theorem is about it.** With words of
200 bits and `d` = 0 or 1 it ran on 7 arrays of 2 to 6 entries: 51 assignments, 1.4 · 10¹² instructions, every answer is right, and no instruction stops the machine. An assignment takes 10¹⁰ to 1.1 · 10¹¹ instructions there, and at most
4.3 million cells were in use. Only one of the 7 runs (3 assignments, `d = 1`) reads random words.

**`Third.program`** was run for `a = c = 1`, with the word size (12,264 · bits) and the 7,680 · bits² random bits of the theorem. Every answer is right, no instruction stops the machine, and the recounts of all references found no
error. Instructions for one operation:

| `n` | arrays | preprocessing | query with `l ≤ r` | right answers |
|---|---|---|---|---|
| 1 | `[1]` | 4.5 · 10¹¹ | 8.7 · 10⁸ | 0, 1 |
| 2 | `[1, 2]`, `[2, 1]` | 1.1 · 10¹² | 1.0 to 1.2 · 10⁹ | 0, 1, 2 |
| 3 | `[-1, 0, 1]`, `[1, 0, 2]` | 2.3 to 2.4 · 10¹² | 1.1 to 1.3 · 10⁹ | 0, 1, 2, 3 |

On each of these arrays every query (`l ≤ n`, `r < n`) is asked once: 38 queries, 19 of them with `l > r` and the answer 0. Assignments, each with queries before and after it:

| Array | Assignment | LIS of the array | Instructions | Run |
|---|---|---|---|---|
| `[-1, 1]` | position 0 := 1 | 2, then 1 | 8.3 · 10¹² | by a script that is not in this project |
| `[1, 1]` | position 1 := 2 | 1, then 2 | 8.4 · 10¹² | a separate run: 5 queries, 7 recounts, 49 minutes |
| `[2, 1, 3]` | position 0 := 0 | 2, then 3 | 2.8 · 10¹³ | a separate run: 5 queries (answers 2, then 3, 2, 2, 1), 7 recounts, 117 minutes |

The last two are not in the reference construction. The command, with the program and the simulator that the reference construction leaves in `.lake/ram_below`, and one line `n B 0 ; array ; operations` in `FILE`, for example `2 2 0 ; 1 1 ; q 0 1 a 1 2 q 0 1 q 0 0 q 1 1 q 1 0`:

    .lake/ram_below/ram_sim .lake/ram_below/ram_program_below.txt below=1 a=1 c=1 jit=1 trace=1 cover=2 seed=72 in=FILE

The times are far below the bound of the theorem, which has the factor `2 ^ 4122`. The reference construction compares the two on two short runs: same steps, same answers, and every instruction ran equally often.

*What these runs do not test:*

* more than one assignment to an array, so also nothing that builds up over many assignments. (The programs for the machine with pairs were run with more: 6,149 assignments in 1,180 runs, item 10 above.)
* the probability: for these `n` the answers cannot depend on the random bits (by reading);
* larger `n`, the growth, and the parts of the algorithm that only a larger `n` reaches. That most instructions of the loop ran says something about the machine for pair programs, not about the algorithm, which is in the table.

*Never run:* 314 of the 1,922 instructions of the loop. *Planted errors:* 40 programs with one changed instruction, drawn at random from those that run for `n = 1`, on `[1, 2]` with its six queries. For 35 of them the simulator reports a wrong answer, a stop of the machine or a wrong
recount (five times the recount). The others:

* 947812 changes a test that is false in both versions, so the program does the same;
* 947715 leaves out a copy into a register that has the value already, in every run (by reading: a part of a program is always a pair);
* 947856 returns `-1` in place of `1` for "less", as 313140 in the first program: this matters only where more than "zero or not" is asked;
* 947586 changes a test for a case that did not occur in these runs (no free pair at this place; the instructions for this case never ran). It is a real error that these runs cannot see;
* 947240 leaves out a store into a cell that has the value already (looked at for `n = 1`, where the cell was always used before). This is a real error, too.

`Checks/Machine.lean` prints every definition of `Statement.lean`, `Ram.lean`, `RamIO.lean`, `RamStatement.lean`, `RamStatementWhole.lean` and `RamStatementBelow.lean`, `CubeFinal.WholeLIS`, `BelowRoom.BelowHalfLIS`, `IntervalLISTime`, and the theorems with their axioms, and tests that the statements use no other definitions of the project; `scripts/check_machine.sh` compares this with `Checks/machine.ref`. A difference is a change of what a
reader must trust. The main library does not import this folder, because the translator is meta code. So `lake build` alone does not build these files.

The proofs about memory (`CubeRoomStep.lean`) and `CubeFinalInit.lean`
read the programs that the translator makes, so they depend on the order of the arguments of `stepS`, `nextS` and `stepCode`. A new file goes into `All.lean`, and `check_machine.sh` fails if it does not. `encode` and `auto` are called outside `namespace RangeLIS.Machine`.
