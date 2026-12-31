# Functions that stay in a state: what they capture

Rule (`COST_MODEL.md`): an array that is written in place has one current state; nobody may read it in an old one.  A function that is stored must therefore not read such an array.  Result: **none does.**

## 1. How the list was found
* **All functions in a state.**  A program walked through the types of all fields of the group state, the capture and the frame, down to the numbers.  It lists every field that is a function and every array.  Section 3 has all of them.  The walk stops only at the states of the child groups, which are group states again.
* **All writes in place.**  A second program followed all definitions that the step, the service and the root structure use (3375).  18 of them write or push.  Section 2 has all of them.
* **What each function captures** was read in the definitions.  Where Lean can say it, there is a theorem in `CCaptures.lean` (section 4).

## 2. Arrays that are written in place

| array | written by |
|---|---|
| `GroupSt.cells` | `pushT`, `storeT`, `cellsT` |
| `GroupSt.gens` | `pushT`, `genEventT`, `genCloseT`, `changeT`, `startT` |
| `GroupSt.opens` | `pushT` |
| `LogSt.gens`, `ys`, `dates`, `trees` | `seeT`, `endT`, `pushT` |
| the searches: `St.a`, `Item.cs` | `itemsT`, `alongT` |
| the file (`own`, `keys`) and its mirror | `Mem.std`, `mirS` |

The other writers (`markT`, `patchT`, `putT`, `K4.pass`, `K8.fillS`) fill an array that the same call has made.  **Never written after they are made:** `High.arr`, `Lay.ps`, `Face.piv`, the arrays of `Snap`, `Leg.hi`, `lo`, `hi` of `Stage`, `Base.src`, `Tree.sw`, `slots`, `keys` of `Transfer`, `lo`, `hi` of `Ends`, `SmallHigh.fin`, `Item.Ks`, `src`, `ways` of `Flank`, `Trail.cuts`, `Ver.prof`, `back`, `front` of `Begin`, `Took.list`, `GenLog.terms`, `Seed.χ`.
`Table`, `Log`, `Vec`, `Sw`, `Stripe`, `Trie` are trees with path copying: an old version stays readable.

## 3. The functions

Classes: **n** number; **t** persistent tree or list; **a** array never written after it is made; **c** one cell `cells[C.name]`, see section 4.

| function | lies in, lives for | made by | captures | class |
|---|---|---|---|---|
| `Birth.pick`, `Birth.base` | `gens[g].names`, item of a high term; one generation or artificial period | `layerBirthT` → `clipBirthT` | slab and bounds | n |
| | | | trees of the two searches (`Tree`, with `sw`) | t, a |
| | | | weights `weightsT`, clips `clipsT`: what the parent lends (`Lent`) | see `Lent` |
| | | | legs `l.rA D`, `l.rC D` | c |
| | | | heights `heightT x C γ` | c |
| `FlatVer.pick` | the same, log of a flat term | `flatVerT` | slab, tree, weights and clips as above, entries `kit.kept C v` | n, t, a, c |
| `FlatVer.a` | the same | `beyondT ext r` | `ext`; `r = kit.kept C v` | n, c |
| `Low.Plain.a` | `Took.list` in `opens` and in the parent's `Begin`; an artificial period and later | `flatOf` | slope; the grab `T.mat G` | n, and as `Grab` |
| `Low.Layered.a`, `.c` | the same | `layerOf` | `T.leg G γ` | as `Grab` |
| `h` of `Low.Layered` | the same | `layerOf` | `heightT T C γ` | c |
| `Fixed.lo`, `.hi`, `.ask` | `Lay.fix`, `Cell.fin`, `SmallHigh.fin`; one generation | `fixedT` | numbers; the pivots `P`; two snapshots; one `Tree` | n, a, t |
| `Strip.p`, `Strip.q` | kernels of the small tool (`Whole.strip`, `Leg`) | `shortBuildS`, `buildS` | short: the numbers `X`, `Y`; leg: `cutS` of a stored `Cut` | n, a |
| `Nest.cut`, `.a`, `.id`, `.kid` | `Flank.net`; as long as the leg | `plantT`, `layerT` | numbers; one array made there by `tableT` | n, a |

**`Grab`** (captured direct data, `Low.Plain.a`, `a`, `c` of `Low.Layered`):

| cell | what the grab is | class |
|---|---|---|
| small, high | the site and an array of (layer, version) made for the grab | n, a, t |
| small, low | the site and one version `OrdVer` | n, t |
| large, high | for each leg the scores of the last adoption (`Flank.scoreT`) and a table of changes | t, a; holds the leg, see section 4 |
| large, low | the store `exit` of one opening (`Sweep`) | t |

**`Lent`** (what a parent lends for the date `π`):

| parent | reads | class |
|---|---|---|
| root | nothing (`noLent`) | n |
| `Flank.lend` | `src`, `base`, `ways`, `log`, the place `J` | a, t, n; holds the leg |
| `Cross.lent` | the table `opens`, with `back`, `front` of `Begin`; numbers | t, a, n; holds the crossing |

No stored function is made from an older stored one: a new version starts from fresh readers.  So the chains do not grow.

## 4. The two places that need an argument

**One cell, not the array.**  Before, the fields of `GroupSt.kit` and the two `heightT` looked the cell up when the function was called.  Now they look it up when the function is made (`let c := s.hi C; fun …`): the function holds one cell.  The value is the same by `rfl`; no proof changed.  Theorems: `kit_cell`, `height_cell`, `took_cell`: the programs depend on `cells[C.name]` only.

**A large cell holds groups, and their arrays are written later.**  A stored function may hold such a cell, leg or crossing.  It does not read the groups in it.  Theorems: put any other groups in their places and the function is the same.

| theorem | function |
|---|---|
| `Tall.lend_bare` | what a leg lends |
| `Tall.leg_bare` | `rA`, `rC` and the trees of a layer |
| `Tall.mark_bare` | the heights (value and cost) |
| `Tall.grab_bare` | a captured leg |
| `Low.lent_bare` | what a crossing lends |
| `Low.kept_bare` | the entries at the last opening |

The programs that do read the groups (`legScreen`, `desk`, `net₆`) run inside one command or query, on the current state, and are not stored.

**Not a theorem:** the classes in section 3 are by reading.  `Steps` has no notion of an old array, so the rule itself is not a statement in Lean.
