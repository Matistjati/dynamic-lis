# The cost model

This is about the theorems in `RangeLIS/Headline/`, `RangeLIS/Short/` and `RangeLIS/Curve/`. The theorems in `Challenge.lean` do not use it: they are about programs of a word RAM, and count its instructions and its memory cells.

The definitions are in `RangeLIS/CostModel.lean`. A counted program returns `Steps α`: a value and a number of steps. **One step pays for a constant
number of operations of constant time.**

| Costs steps | Free (a constant number per step) |
|---|---|
| every call of a recursive function: one (`tick`) | arithmetic, comparisons and tests on numbers and keys |
| every pass over a list: one per cell read, and one for the call (`lenL`, `mapL`, `filterL`, `appendL`, `takeL`, `dropL`, `replicateL`, `toArrayL`, `traverseL`) | pairs, options, case distinctions, adding a cell to the front of a list |
| every array cell written: one (`writeA`) | reading one array cell or the size of an array |
| work that is paid in parts (`Later.work k`): the steps done now, at most `k`, and one for resuming (`RangeLIS/Corridor/Later.lean`) | |
| a sort, a binary search, the kernel of a sequence, a product of kernels and the index for such products: what `msort`, `bsearch`, `sKernel`, `ant`, `KP.pBuild` and `KP.pQuery` return (`ofPair`) | |

The charges of the six functions in the last row are written by hand. For each of them `RangeLIS/Charges/Static.lean` proves that the same function written
with `tick`, where every call and every list cell pays, takes at most a constant factor more steps.

**What a step is not.** It is not a machine instruction. The number of steps bounds the time on a word RAM up to a constant if every number fits into
`O(1)` words, that is, if values and positions have `O(log n)` bits and the number of assignments is polynomial in `n`. This is an argument by reading, but for the numbers
that are stored between two operations there are theorems (`README.md`, "What is not proved, or only by reading"). By reading are also
two more things: an array that was written to is not used again in its old state, and giving back memory is free.

**Space.** The model has no pointers. Space is measured by the steps spent on what is stored, since one step creates at most a constant number of memory
cells. For ranges these are the steps since the last snapshot was made. If the next structure is built in the background (`RangeLIS.Headline.CubeSpace`), they are
the steps of preprocessing, of the present period and of the two before it; that this covers all that is stored is a part of the theorem. That
old structures are freed is not proved. For `RangeLIS.Headline.BelowHalf` the cells of the sorted file are counted, and for the index beside it the steps that
made its present epoch and the one before; there the bound holds also at every moment of an operation (`During` in `RangeLIS/BelowHalf/FrameReach.lean`).
The other bounds are for the memory between two operations.

**The check.** `Checks/Charges.lean` reads the compiled definitions that return counted computations, and all that they call. Library functions must be on a
list of constant-time ones; recursion must start every case with `tick`; no steps may be dropped or written by hand; states and results must be data. The
exceptions are printed with their reasons (`Checks/charges.ref`). It contains wrong programs that it must reject. It cannot see whether an old state of an array
is used again, whether numbers stay small, whether an input already holds the answer, or how large the constant behind one step is.

## Paper 2

The programs in `RangeLIS/Short/`, and those of the second proof in `RangeLIS/Curve/`, count in the same way and use the same definitions. A new entry at the end of a growing array costs one step, which on a machine is true only on average. When a program is an argument of
another one, it runs, and is paid, only where its result is used. The programs also store functions; a machine has to store the values that such a function uses, and that these are few was checked by reading. The space is a sum: the
cells of the arrays, the steps that made everything else that is still stored, and the steps of the running operation; a constant number of single words is left out.

No theorem says that a program counts all its work, and it matters: `cheat_curve_uniform` in `Tests/Short/UniCheat.lean` proves the bounds of the main theorem for a program that computes every answer by brute force and does not count this.

`scripts/check_short.sh charges` and `scripts/check_curve.sh charges` run the check for these programs. `Checks/Curve/curve_charges.md` has the rules that differ from those of `Checks/Charges.lean`; `short_known.txt` and `short_read.txt` in `Checks/Short/`,
`curve_known.txt` and `curve_read.txt` in `Checks/Curve/` have every complaint that is accepted, with its reason. A second program looks for arrays that are read after they were written in place. Both refuse planted programs with such errors. They find mistakes, but they are no protection against deception.
