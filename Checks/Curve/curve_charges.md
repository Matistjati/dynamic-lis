# What the programs of the full solution do without a step, and why it is allowed

`check_curve_charges.sh` runs the charge checker of the library (`Charges.lean`) on `RangeLIS/Curve/`, with the rules below (`curve_charges.py`). Every complaint must be in `curve_known.txt`, and every line of the lists `WRAPS`, `GROWS`, `PAIRS`, `CARRIES`, `GIVEN`, `NUMBER` in `curve_read.txt`, with a reason. A new line fails the check: read it, then add it with its reason.
**Rule.** A complaint goes away if the work is paid, or is constant, or if only statements use the definition. It does not count to move it into a record, a notation or a type.

## Rules that differ from Charges.lean
1. **Black boxes.** A program may take `Tools`, `Maker`, `Kit`s: records of programs. Of a field that is a variable only the type is known: `Steps` or not. A field without `Steps` (`stand`, `stay`, `leg`, `turned`, `kit`, `block`, `desk`, …) is allowed, because its body is read **where the record is made** (`logTool`, `smallTool`, `highTool`, `names`, `doorTool`, `composeMake`). All such fields: list `FIELDS`. So the filled form is checked as soon as the record of a tool is in the build, also before `compose` is applied to it.
2. **Functions in a state** are allowed in fields of records, for the same reason. What could go wrong is that a stored function is wrapped once more at each event: then a read costs one more operation for each event and counts none. Five lists show it:
   `WRAPS` (a function is put into a record and holds on to another function, with all that it holds), `GROWS` (it is made from a value that can itself contain such a record: the dangerous case), `PAIRS` (the same for a function in a pair or a list), `CARRIES` (a recursion that carries such records), `COPIES` (the function is only handed on; not compared).
   All lines were read by an AI system that did not write the programs: no stored function grows with the events. Views (`kit`, `leg`, `foundT`, …) are made anew for each command and are not stored.
   Stored for longer than one command: `Birth.pick`, `base` (searches), `FlatVer.r`, `Took` (captures), `Lay.fix`, `Cell.fin`. Each new version is made from trees and arrays, or copies the field of the last one; none contains the last one.
3. **Functions given as an argument** (list `GIVEN`): each value is read at the call.
   **Numbers** (list `NUMBER`): every product of two numbers that are not written out, every square and power, and every doubling in a recursion. All stay polynomial in `n`; the reason is in `curve_read.txt`.
4. **Specifications** (`SPECS`, `SPECPRE`, and everything that takes `Truth`, `Script`, `Meaning`, `Spec`, `Sense`, `Finset`, `Set`, `Real`) are not read; a program that calls one is a complaint. There is none.
5. More functions are constant: `FREE` in `curve_accepted.py` (one test, one case of an option or a sum, `headD`, `tail`, `natAbs`, `Nat.pair`). A decidability that is an argument (list `CLASS`) is read at the call.
6. Accepted in one definition only: `ACCEPTED` in the same file, with the reason next to it (powers of two by a shift, exponents that are written out, lists `0, 1, …` and `toList` that go to a pass that pays, the number of rounds of a halving).

## Roots
`curve_filled.lean`: exactly the programs of `curve_text`, `curve_third`, `curve_cells`, `curve_above` (proved there by `rfl`), with all tools filled in: for one array, for empty cells, for small `n`, for lists of bounded length and for growing lists, and the program `tradeText`, which is used for larger blocks. Besides, every definition in the folder that returns steps is read.
The numbers of the set-up (`Par`, `Caps`, `Stage`, one record for each size `n`) are given to the program, not computed by it; they depend on `n` and the exponents, not on the array or the bits.

## Found and repaired
All were powers of the logarithm; no bound was false.
| not counted | where | now |
|---|---|---|
| a search in a log, then a walk in a list | the readers and the tree of a high cell | counted search |
| `[γ]?`, `getD` on lists of layers | the kits of the high cells | arrays; in a large cell a walk that `lo` at the first pair pays |
| a logarithm | the field `d` of a layer | the stored number |
| one layer taken from the list of all layers | `marksT`, `firstLegT`, `secondLegT`, `Fast.nearT` | `wholeT` pays for the whole list; `nearT` reads the array |
| functions on `Bool` that call the ones before | `Cuts`, `Case`, `Pair`, `Duo` | a stored pair |
| an old array was read | `Logs.eventT` | read before the write |

The first version of this check did not see the fourth and fifth: four readers found them. Therefore:

## Lists that are made without a step
`curve_lists.lean` lists every place where a list is computed outside of `Steps` (`stand`, `toList`, `mapIdx`, …) and the function that takes it. Every pair must be in `curve_takers.txt`, which says that the taker goes to the end and pays; a planted program that takes one layer is refused.

## Arrays in an old state
`check_curve_old.sh` (`curve_old.lean`) refuses a program that names an array after it was written; reasons in `curve_old_known.txt`, limits in the header of `curve_old.lean`.

## What the checks cannot see
* That a reason is true: each is by reading.
* A function that comes out of a program that is an argument: only the place where it is used is listed.
* Numbers that grow by sums in a loop, or by `2 * x` from one event to the next; the constant behind one step (a push is one step, amortised; a power of two is a shift); memory; notations and meta code.
