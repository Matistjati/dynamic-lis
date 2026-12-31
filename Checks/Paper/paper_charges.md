# What the programs of the paper do without a step, and why it is allowed

`check_paper_charges.sh` runs the charge checker of the library (`Charges.lean`) on `RangeLIS/PaperText/`. The checker knows a list of constant-time operations. It complains about everything that is not on this list. Each complaint was read in the source. This file says what it is.

**Classes.**
1. Constant work. It is only not on the list of the checker.
2. Not a computation of the program: a specification, a price, an account, the form in which the input is given, or a loop that the docstring of the theorem names as not counted.
3. Real work without a step.

**Rule.** A complaint goes away if the work is paid, or if the docstring of the theorem names it. It does not count to move it into a notation, a type or the statement of the theorem, where the checker does not look.

**State.** The check itself uses the rules of section 4. It reads 597 programs and prints 101 complaints: 71 of section 2d, about the programs that compute their numbers themselves (`Uniform*.lean`), seven of section 2e (`Sweep*.lean`, `Single*.lean`), and 23 (section 4, end): six older ones, four of section 2b, about the programs with all components of the text (`G*` to `N*`), and 13 of section 2c, about the program for a free number `S`, the lists and the lists of any length. Sections 1 and 2 explain the long list of the checker without these rules, for the files without `DBack*`: 224 programs, 251 complaints. 142 belong to programs that the two final theorems run. All 142 are in class 1 or 2. The other 109 are in the second table. Two places were in class 3; both are small, see the end of section 3. Section 2a explains the 17 complaints that the program for every single assignment adds.

## 1. The programs of the two final theorems

`thm_below_program` runs `textS`: **no complaint**.
`thm_cube_amortised_program` runs `cubePre` and `cubeRun`: 142 complaints, all in `Cube.*` if no other name is given.

| Complaint | Lines | Class | Reason |
|---|---|---|---|
| takes or returns a function: `b2` | in the 50 | 2 | The price of an event as a function of `D` and `r`. It stands in the type `Scores`. No program computes it. |
| the same: `χ`, `ω` | in the 50 | 1 | Arrays. `χ` is `rndOf`, one read of the stored numbers. `ω` is the tape of random bits, and `drawS` reads each bit once. `Coins.bit` also tests that the index is inside. |
| the same: `J` in `Switch.build`, `link`, `repair` | in the 50 | 1 | One array read (`J[i]!`, `T.J[i]!`). The array is filled by a counted pass. |
| the same: `κ` | in the 50 | 1 | The key of an entry: `id` or `Prod.snd`. |
| the same: `W`, `t` in `seek`, `near`, `one`, `modify1`, `change3` | in the 50 | 1 | The range of a window (`Win.W`), and one test that compares it with one or two numbers. |
| the same: `le` in `Charges.msortS`, `mergeS` | in the 50 | 1 | One comparison of two numbers. |
| the same: `f` in `numS` | in the 50 | 1 | One random bit, `ω.bit q`. |
| the same: `adv` in `cubeRun`, `textRun` | in the 50 | 2 | The adversary. The theorem names it as not counted. |
| `Inhabited`, `instInhabitedNat`, `…Option`, `…Prod` | 43 | 1 | The default of an array read `a[i]!`: `0`, `none`, a pair of these, or an empty window. |
| `Sum`, `Sum.inl`, `Sum.inr`, `Sum.casesOn` | 28 | 1 | A stored window is short or long: a tag and a value (`PWin`). The checker has no `Sum` in its list of data types. |
| `Option.bind`, `Option.elim`, `instDecidableEqFin` | 5 | 1 | One case split, one comparison of two numbers. |
| `List.toArray` in `findA`, `mkWin`, `event2` | 3 | 1 | Only for the empty array `#[]`. |
| `Par.M`: `instHPow`, `NPow.toPow`, `Nat.instMonoid` | 3 | 1 | A square. The exponent is the number 2. |
| `bits`: `Nat.clog` | 1 | 2 | The parameter `⌈log₂(1600M)⌉`. The theorem names it as given. |
| `drawS`: `List.range`; `numsL`: `List.finRange` | 2 | 1 | The numbers `0,…,Q-1`. The list goes to a pass that pays a step for each element. |
| `cubeBuilder`: `Nat.instLinearOrder` | 1 | 2 | The larger of two prices, in a type. |
| `build2`: Nat.log | 1 | 1 | It stood in an argument that `legOps` never reads. The argument is `0` now, and the line goes away with this version. |
| `textRun`: `++` (2), "recurses without a tick" | 3 | 2 | The loop of the adversary: it appends to the list of the reports. The theorem names this list as not counted. Each round calls `assignT`, which has steps. |
| `theScores`, `treeDict`: "the state stores a type that does not reduce" | 2 | 2 | The checker means the predicates `is1`, `is2`, `rep` of the contract. They are propositions. The states are `Short`, `Legs2` and `Ordnode ℤ`. |

These programs do not reach `Legs.gridOf`, `Legs.static`, `Classical.choose`, or one of the prices, if one leaves out proofs and types. This was computed (`#computes`, section 4). All programs in them are named definitions.

## 2. All other complaints

| Where | Lines | Class | Reason |
|---|---|---|---|
| `Cube.idealScores`, and only through it `len`, `allBands`, `box`, `flip`, `ch`, `instDecidablePred…IsCh` | 40 | 2 | A witness that the contract `Scores` can hold. It takes all values from the definitions. No theorem on times uses it as a program. |
| `Cube.scoreCost`, `planPrice`, `buildPrice`, `dictCost`, `lgY`, `LL`, `CubeOuter.lg` | 16 | 2 | Prices. They stand in bounds and in types. None of the programs computes one. |
| `Corridor.Wrap.book`, `booked`, `Corridor.Worst.memory`, `run`, `served`, `stepsOf` | 16 | 2 | Accounts: the steps that made what is stored. They are the field `space` of a structure. The docstrings of `thm_main`, `thm_worst` and `cor_line` say what `space` is. |
| `Charges.*` without `msortS`, `mergeS` | 13 | 1 | Library routines that are written with `tick` only. What is left is a test, a comparison, or one array cell for each step. |
| `B.Struct.assign`, `build`, `query`, `B.amortised`, `B.worstCase`: takes or returns a function | 5 | 2 | The array of the text is a function from positions to contents. This is the input. |
| `B.cells`, `B.shift` | 3 | 2 | The input in the form of the library: the array as a list, positions from 0 and not from 1. `build` pays for reading its list. Paid once more it is `n+1` steps for `cells` and `e` for `shift`, and the bounds stay true with a larger `c`. |
| `B.lvlAt` | 1 | 1 | It chooses which counted procedures are called. This is the reason that the checker accepts for `rootPair`. |
| `Legs.gridOf`, `Legs.static` | 9 | 2 | The points as a list, sorted by position, and the vertices as a list. The docstrings of `F1_steps`, `lem_strip_steps`, `lem_layer_steps` and `lem_static_scores` say it. Paid it is `O(m log m)` steps, one more power of the logarithm. |
| `Switch.visit`: takes a function; a case that does not start with `tick` | 2 | 1 | `J` as above. The body starts with an `if`, and each branch starts with `tick`. |
| `freeRuns`: drops the steps | 1 | 2 | The steps of `mkJob`. `lem_gain_runs` says "when the request selectors are known". |
| `upEv`: steps made by hand; drops the steps | 2 | 1 | The count is right: the steps of `ev` and one more. It can be written with `tick`. |
| `Below.exOn` | 1 | 1 | An example. One comparison of two pairs. |

## 2a. The program for every single assignment (`DBack*.lean`)

`thm_cube_program` runs `cubePreW`, `cubeAssignW` and `cubeRunW`. With the rules of section 4 for the older files there are 17 new complaints. None is in class 3.

| Complaint | Lines | Class | Reason |
|---|---|---|---|
| `cubePreW`: calls `bits` | 1 | 2 | As in `cubePre`: the parameter `⌈log₂(1600M)⌉`. |
| `cubeRowBuilder`: `Nat.instLinearOrder` | 1 | 2 | As in `cubeBuilder`: the larger of two prices, in a type. |
| `extPrice`, `locPrice`: Nat.log, `instHPow`, `NPow.toPow`, `Nat.instMonoid` | 8 | 2 | Only inside of `cubeBudget`, the budget of a round. It is a number that the program reads. The theorem names it as not counted. It depends on `c` and `Q` only, never on stored data. |
| `rowH`: Nat.log; `orderL`: `instHPow`, `NPow.toPow`, `Nat.instMonoid` | 4 | 2 | The height `h = rowH c` of the tree of the cells and the number `2^h` of its leaves. Only preprocessing reads them. The theorem names both. |
| `runW`: `++` (2), "recurses without a tick" | 3 | 2 | The loop of the adversary, as in `textRun`. The bound of the theorem is for `cubeAssignW`, so nothing else may happen between two assignments. `cubeRunW_succ` says this (by `rfl`): a round is one `cubeAssignW` and the list of the reports. |

## 2b. The programs with all components of the text (`G*` to `N*`)

`thm_below_text` runs `textT`; `thm_cube_amortised_text` runs `Whole.cubePre partsT` and `Whole.cubeRun partsT`; `thm_cube_text` runs `Whole.cubePreW partsT`, `Whole.cubeAssignW partsT`, `Whole.cubeRunW partsT`. They bring 113 programs more. With the older rules alone there were
83 new complaints. None is in class 3.

**Programs for any parts.** `Cube.Whole.X` has a parameter `P : Parts`, the programs for the scores. The checker cannot read a program that is a variable, and said so in most of these lines. So the check makes `Cube.Filled.X` (command `#fill`): the body of `Whole.X` with
`partsT` for `P`, and reads this. The kernel checks for each of the 14 definitions that it is `Whole.X partsT`, by `rfl`. `Whole.X` itself is no root any more; a program that calls it is refused (control `anyParts`).

| Complaint | Lines | Class | Reason |
|---|---|---|---|
| `highA`, `lowA`, `leafT`: "the state stores a type that is an argument" | 3 | 1 | **These stay.** They are written for any small piece. With `smallT` for it the checker accepts the states of all three and of `textT` (`#accepted Whole.high …` at the end of the check), and refuses a control with a function in the state. |
| `textAll`: takes a function that is not counted | 1 | 1 | **Stays.** The file is a parameter. In `textT` it is `serviceT`, which is a root itself. |
| `BelowHalf.Frame.Ctx.env`, `Ctx.pts`, `Env.std`, `Phase.act`, `Scale.side`, `after`, `band`, `pointsFrom` | 13 | 2 | A specification of an epoch. Only `leafSetT` reaches it, a setting for the proofs. `leafSetT` is on the list of rule 2 now, so `#computes` has to say that no program computes it. |
| `Layer.bindI`, `layerI`, `stagesI`, `restI` (and `buildI`) | 5 | 2 | The build of the legs with a proof for each read (`MInside.lean`). They are equal to the programs that are run, with the same steps, and stand in this theorem only. Rule 2. |
| `Cube.Static.buildT` | 4 | 2 | The points and pivots as sorted lists, as for `Legs.static`. Rule 2. |
| `partsT`, `libraryParts`, `Parts.build`, `Parts.scores` | 5 | 2 | The record of the parts, and its fields. `scoresT` and `scoreBuildT` are roots. |
| `partsT_k`, `partsT_e`: `Exists.choose` | 2 | 2 | The two numbers of the price. They come from an existence theorem. Rule 2: `#computes` says that only the budget reads them. |
| `unitCost`, `extPrice`, `locPrice` | 11 | 2 | Prices; the last two only inside of the budget. Rule 2. |
| `cubeBuilder`, `cubeRowBuilder`: the larger of two prices, `k (lg (M+Y))^e` | 8 | 2 | In a type, as in section 1. Rule 5. |
| `cubePre`, `cubePreW`: `bits` | 2 | 2 | As in section 1. Rule 5. |
| all other lines about `Cube.Whole.*` | 29 | - | "takes a function", "a type that does not reduce": the variable `P`. They go away with `#fill`. |

`f` in `lowestT` is the search for the least maximum in one row, a counted function (`gapAt m g s`). It has the same name as the random bit in section 1.

## 2c. The program for a free number `S`, and the lists (`H*`, `P*`, `Q*`, `T*`, `U*`, `V*`, `X*`, `Y*`)

`trade_all` runs `tradeText`; `list_trade` runs `listTrade`, `cor_indel` runs `listWorst`, `list_line` runs `listLine`; `grow_trade` and `grow_ranges` run `growV`. For the whole array: `Gap.preW`, `Gap.assignW` (`thm_cube_empty`), `Gap.pre`, `Gap.assign`, `Gap.opW`, `GapList.preW`,
`GapList.editS` (`thm_cube_list`), `GapSpace.*` (`thm_space_*`), `GrowList.growS` (`thm_cube_grow`, `thm_space_grow`). With the rules of sections 1 to 2b alone there were 183 new complaints before `YGrow*` came; 13 are left with these. None is in class 3. Every new rule names the definitions for which it is made. Another AI system found two that did not: `GrowList.Bits` was allowed in any state, so a program could keep a set of numbers in it and solve subset sum with one step for each number; and any program could call `leafDays` and `oneDays` as loops without steps. No program did so. Both are narrow now, and the planted programs are controls (`Mut.union`, `Mut.subsetSum`, `Mut.freeLoop`).

**What stays.**

| Complaint | Lines | Class | Reason |
|---|---|---|---|
| `leafQ`, `lowU`, `highV`: "the state stores a type that is an argument" | 3 | 1 | As `leafT`, `lowA`, `highA` in section 2b: written for any small piece and any selector. The states of `leafText`, `lowText`, `highText` and `tradeText` are accepted (`#accepted WholeQ.leaf …`), a control with a function in the state is refused. |
| `textQ`: takes a function | 1 | 1 | The file is a parameter, as in `textAll`. With `serviceT`, and with the file of the library, it is accepted (`WholeQ.fileT`, `WholeQ.fileL`). |
| `buildV`, `growV`, `innerV`, `growTrade`, `growWorst`: take a function | 5 | 2 | Lists of any length for ranges: one structure for each `ℓ`, and with it the number `S` or the period, **given for each `ℓ`**. The family has the parameter name `W`, so its values are in the list `GIVEN` beside the range of a window (rule 7). The docstrings of `grow_trade` and `grow_ranges` say it. The structures themselves are read (`listTrade`, `listWorst`), and the state is accepted (`WholeQ.grow`). |
| `buildS`, `turnS`, `growS`, `runG`: take a function | 4 | 2 | The same for the whole array: `F : Fam` is a record with the programs for each length. |

**Rules that take away the others.** The numbers are without `YGrow*`.

| Rule | Complaints | Class | Reason |
|---|---|---|---|
| Programs for any parts: `#fill` also makes `Filled.cubeAssign`, `Filled.Gap.X` for the nine programs `X` of `YGapDefs`, `YGapOps`, and `Filled.GapList.preW` | 95 | - | As in section 2b: the parts of the text in the place of the variable `P`, equal by `rfl` (checked by the kernel). New is only that `P` need not be the first argument, and that the body of a recursion is filled in, too. |
| Not opened: `leafSetQ`, `oneSet` | 21 | 2 | Settings for the proofs, as `leafSetT`. `#computes`: no program computes them. |
| Not opened: `Gap.pushI` | 2 | 2 | `pushS` with a proof for each read, in one theorem, as `Layer.buildI`. |
| Not opened, may be read: `cubePar`, `RangeLIS.Gap.slotN` | 24 | 2 | Numbers made from `n` and `U` only: the sizes of thm:cube (`⌈n^(1/3)⌉` among them, a given number in `cubePre`, too), and the number of cells for a list of `n` places. `#computes` says who reads them (only the programs `Filled.Gap.*`), and refuses a "number" that depends on more than numbers. The layout computes `slotN`, too, and pays (`slotNums`). |
| No roots, but refused if a program calls them: `pickAfter`, `pickRunAt` | 6 | 2 | The frame of the statement of lem:pick: it runs `pickT` on given events with given legs. `pickT` is read. The control `WholeQ.frame` is refused. |
| The same: the records `cubeFam`, `spaceFam`, `spE` | - | 2 | One program for each length, as `partsT`. Their fields are `GapList.preW`, `Whole.cubeAssignW`, `GapSpace.preL`, `GapSpace.stepB`, which are read, and `readBits`, one step for each random bit. `start` and `step` also contain numbers that depend on the length only and are given, as paper 1 says: `side`, `repetitions`, `width`, the budget and the sizes of thm:cube. |
| A loop without a step of its own: `Gap.run`, `runW`, `runL`, `runO`, `GapList.runS`, `GapSpace.runE`, `GrowList.runG`; `oneDays`, `leafDays` | 22 | 2 | The loop of the adversary with the list of its reports, as `textRun` and `runW`; and the loop over the given events in the statement of lem:one-level. The bounds of the theorems are for the programs inside. The rest of these definitions is read. |
| `readBits`: a case without a step | 1 | 1 | The end of the loop, once. `readBits_cost`: `k` steps for `k` bits. |
| `Array.push` in `Gap.pushS` | 1 | 1 | The next cell of an array whose last size, `n+2`, is known before; one step for each. |
| `List.toArray` for a list that is written out | 1 | 1 | `#[none, some ⊥]` in `Gap.frontS`. Before, only the empty list was allowed. A list with a variable at its end is refused (`Mut.tail`). |
| One comparison of two pairs of numbers in `seenT`, `walkT` | 2 | 1 | Is this piece the one that is looked for? |
| The field `rest` of `GrowSt` may be a `GrowList.Bits` | - | 1 | The stream of the random bits that are not read yet. On a machine nothing is stored: the bits are drawn when a build reads them, with one step for each. A program that does work when it moves on in the stream is refused (`Mut.skip`). |
| Not opened: `GrowList.rows`, `wordsOf`, `spO` | - | 1 | The random bits of a build as an array of numbers. `drawS` and `readBits` pay one step for each bit. By reading: that a number of `b` bits is put together in `b` steps. |

## 2d. The programs that compute their numbers themselves (`Uniform*.lean`)

71 complaints. The answers are by the AI system that wrote the programs; another AI system compared those of the first version with the source. The second version counts `ranks`, `slotN`, `fuelOf` and `need`, too (`UniformSpaceRun.lean`); its new lines were answered by the author and read by the worker who moved the files.

| Program | Complaint | Class | Answer |
|---|---|---|---|
| `preU`, `preA`, `assignU`, `assignA`, `startU`, `stepU`, `spaceFamU` | `cast` | 2 | A change of type along a proved equation. It is the identity at run time. What is cast is a program of its own (`preWG`, `preTG`, `assignWG`, `assignTG`, `startAt`, `stepAt`, `startK`, `stepK`), and the checker reads these as roots |
| `proved` | steps by hand, drops the steps | 1 | It returns the same value and the same number of steps, with a proof attached |
| `famU`, `spaceFamU` | drops the steps | 2 | `need`: how far a build moves in the stream of random bits. The stream is a source that is read in order; `start` computes the same numbers and pays |
| `famU`, `spaceFamU`, `worstPer` | returns a function, type of the state | 2 | Records of programs, as `cubeFam`, `spaceFam`, which the checker has on a list; the fields are read as roots |
| `spaceFamU`, `startK` | `Bind.bind`, `Prod.mk`, … used for a function | 1 | The random words are a table `Fin R → Fin (2^w)`, as in `spaceFam` |
| `preU`, `preA`, `preWG`, `preTG`, `drawU`, `startU`, `startAt`, `startK` | takes a function | 2 | The stream of random bits; `drawU` and `readBits` pay one step for each bit |
| `stream` | `Fin.instOfNat` | 1 | The bit 0 behind the end of the row |
| `drawU` | `List.range` | 1 | As in `drawS`: the numbers `0..Q-1`, for a pass that pays for each |
| `runU`, `runA` | `++` (2), no tick | 2 | The loop of the adversary with the list of the reports, as `runW`, `textRun` |
| `numsT`, `spaceN`, `spaceK`, `budT`, `budF`, `stepK`, `startK` | a power (3 lines each) | 1 | Squares: the exponent is the number 2. All other powers are computed by `powT`, one step for each product |
| `wordsK` | `finFunctionFinEquiv` | 2 | The random bits as an array of numbers, as `wordsOf`. `readBits` pays a step for each bit |

What that system adds:
* **`ranks`** (first version) computed `2^⌈log₂(800 T 2^k)⌉` at each read, as the quoted `thm_space` still does. Now the program reads it in a stored table with one power for each scale.
* **`wordsK`.** The random words are a function in Lean. Read it as an array that is filled while `readBits` pays for the bits.
* **`famU`, `spaceFamU`.** `start` gets its bits through `stream u`, which compares each place with `need N`, a number that is not stored. All places that are read are below it, so a program leaves this test out (`drawU` did the same with `bits M`).
* **`slotN N`**, the number of cells of a list, is computed by `slotT` with counted steps, once, and stored.

## 2e. Every single insertion (`Sweep*.lean`, `Single*.lean`)

With the rules above 268 complaints about 39 programs; with the rules of this section one is left, and six about `Single*.lean`. None is in class 3.

| Rule or complaint | Without it | Class | Why it is right |
|---|---|---|---|
| `Sweep.T` on the list `families` | 252 | 1 | The type of the trees is defined by recursion on the height, so it does not reduce for a variable height. The checker is not told that it is data: it looks at `T 0` (a list of integers) and at `T (i+1)` (a record with numbers, two truth values and a list of `T i`) and goes on by induction, as for `Alg.Body`. A planted tree with a function in each node stands on the same list and is refused (`Mut.keepF`). |
| `#fill` also makes `Filled.Sweep.Whole.preR` | 5 | - | As in section 2c: the parts of the text in the place of the variable `P`, equal by `rfl`. |
| `Sweep.Whole.runR`: `++` (2), no tick | 3 | 2 | The loop of the adversary with the list of the reports, as `GapList.runS`. |
| `Sweep.sub`: `o.toList ++ b` | 3 | 1 | `o` is the new content of a place, or nothing: no cell or one cell in front of a list. |
| Not opened, may be read: `Sweep.sizeW` | 4 | 2 | The number `N` of positions. In `preR` and `thm_cube_single` it is an expression where the size of the old structure is an argument, as `slotN` in `thm_cube_list`. The programs of `SingleThe.lean` compute it once with counted steps (`sizeT`: `parS`, `szS`) and store it; `editT` computes it for every operation (`szS`), `O(log N)` steps. The planted programs show that a number that depends on more than numbers is refused. |
| `Sweep.cellsS`: "a case that does not start with tick" | stays | 1 | The case is a page. It calls `lenL`, `replicateL`, `mapL` and `appendL`, and each of them pays at least one step. |
| `Sweep.Uniform.layAt`, `startR`: take a function | stays (2) | 2 | The stream of random bits, as in `startU`. |
| `Sweep.Uniform.startR`, `stepR`: `cast` | stays (4) | 2 | A change of type along `s = sizeW N`, where `s` is the stored number of positions, computed by `sizeT`. What is cast is `layAt` and `stepAt`, which are read. |
| Numbers (11 lines, `paper_read.txt`) | - | 1 | `k^i` and `(k+2)^i` by one product in each step, with `i ≤ h`; at most `N`. Two searches that stop above `n`. In `Tr.flat` (`onceS`) a distance is doubled once at each level of a tree of height `d`: at most `2^d ≤ 2N`. |

## 3. What the checker does not see

It reads definitions, not notations and not the statements of the theorems. These places were read by hand.

* **`kitT`, `birthT`, `startReal`** (notations, `FTimeReal`, `FTimeMain`, `FTimeLowMain`). Class 2. They write the input as lists: the random numbers `χ`, and the sources with their numbers. `lem_route_time` and `lem_replay_time` say so in their differences. `textS` does not use them. It draws its list with `drawS` and numbers its sources with `numT`, and pays for both.
* **`(S.map …)` in `lem_switch_up_repair`.** The list of the seams in the reversed order. Class 3, `|S|+1` steps. With them the constant 88 becomes 89 and the last 1 becomes 2.
* **`as.map (withSel …)` in `lem_recursion_b`.** Class 2: "whose request selectors are known".
* **`ms.reverse.map (laneStart n)` in `lem_back_calls`.** Class 2: the statement is about the sweep, which gets the list of its lanes.
* **`pivList` in `lem_general_b_time`, `List.ofFn p` in `lem_strip_selector_steps`.** Class 2: the pivots as a list.

* **`kitO`, `birthO`** (notations, `LRow`, `HRouteSum`). Class 2. The same as `kitT`, `birthT`, for any small piece. They stand in the statements of the route and of the replay with times (`RouteTime` and its users). `textT` does not use them: it draws its list with `drawS` and numbers its sources with `numT`, and pays for both.

The files of section 2c have no notation of their own.

A new notation in these files has to be read like a new complaint.

**Work that is paid in parts (`Later`).** A program may use `defer`, `work` and `take?`, and nothing else of `Later`. It may not read `result` or `unpaid`, take a `Later` apart, or make one by hand. The work inside of `defer` is read like all other work. Not seen are two things: that nobody writes to what such work reads, and that a `Later` is not used again in its old state. So the check prints who calls `defer` and `work` (under `LATER`), and a new name there has to be read. In the folder these are `orderW` and `roundW`, and the default value of a job (`instInhabitedJobW`), which defers an empty computation. The header of `DBackDefs.lean` says what the two read. The other names are in the library.

**Class 3, all of it:** the numbering of the sources in `lem_route_time` (`2r+2` steps with `r ≤ S`; the docstring names it now, and `sideT` pays for it), and the list in `lem_switch_up_repair`. No bound was false.

## 4. The short list

With the rules below, 6 of the 251 lines are left (`build2` and `upEv` are repaired).

1. **Roots** are the definitions of `RangeLIS/PaperText/` only, without the files of examples. What they call in the library is read as before.
2. **No roots, and not opened:** the prices, the accounts, the forms of the input (`B.cells`, `B.shift`, `Legs.gridOf`, `Legs.static`) and the witness `idealScores`. A program that computes a price would then pass. So a second command, `#computes`, follows each program through the arguments that are really used, and says which of these names it computes. For `cubePre`, `cubeRun`, `textS`, `cubePreW`, and for `textT` and `Filled.cubePre`, `Filled.cubeRun`, `Filled.cubePreW`, and for `tradeText`, `listTrade`, `listWorst`, `listLine`, `growTrade`, `growWorst`, `bitsT`, `GapList.layS`, `GapList.editS`, the answer has to be: none. For all programs: only `cells`, `shift`, the accounts, the budget and the two numbers of section 2c.
   **The budget `cubeBudget`** is not opened either. It is the only name that a final program may read: for `cubeAssignW` and `cubeRunW` the answer has to be exactly `[cubeBudget]`, and for `Filled.cubeAssignW` and `Filled.cubeRunW` exactly `[Filled.cubeBudget]`. `#computes` refuses a budget whose arguments are more than numbers and records of numbers. The arguments in a call are read as always.
3. **Constants for the list of free ones:** the three `Inhabited` instances (small fixed values), `Option.bind`, `Option.elim`, `Bool.or`, `bne`, `instBEqOfDecidableEq`, `instDecidableEqFin` (one case split or one comparison). `Sum` as a type of data.
4. **`List.toArray` only for a list that is written out**, `#[]` or `#[a, b]`. Not for a "bounded" list: the checker cannot see a bound.
5. **Only in one definition:** the square in `Par.M`, `Nat.clog` in `bits`, `List.range` in `drawS`, `List.finRange` in `numsL`, the list and the loop in `textRun` and `runW`, the maximum in `cubeBuilder` and `cubeRowBuilder`, Nat.log in `rowH` (only `orderL` may call it), the power in `orderL`, `ops` in `B.lvlAt`. Nat.log and `^` do not go on a list for all programs. The check prints every power that a program in the folder computes (under `POWERS`), so another exponent changes the output.
6. **Given tables:** a function from `Fin a` (and `Fin b`) to data is an array.
7. **Given functions:** `b2`, `κ`, `W`, `t`, `le`, `J`, `f`, `adv`. They are accepted by the name of the parameter, and the check prints every value that they get. A new value changes the output. Its body is read as well, so a test that walks through a list is a complaint.
8. **Two repairs of the checker:** a field that is a proposition is no state, and a case split by `if` starts with `tick` if both branches do.

What stays: `B.Struct.*`, `B.amortised`, `B.worstCase` (the input array is a function), `freeRuns`, the four lines `highA`, `lowA`, `leafT`, `textAll` of section 2b, and the 13 lines of section 2c.

## 5. Numbers, and the stream of random bits: `paper_read.txt`

A step is an operation on numbers of `O(log n)` bits. A number that is multiplied by itself in every round soon has more, and the rules above do not see it. So the checker makes a line for every product of two numbers that are not written out, every power, and every doubling in a recursion. A second kind of line is what is put into `GrowSt.rest`, the only function that a state may hold: a stream that is changed at each event gets a layer at each event, and reading a bit would walk through all of them (`Mut.sumsRest` passed the check in an earlier version of the check). Each line has a reason in `Checks/Paper/paper_read.txt`; `paper_charges.py read` calls every other line NEW, and the check fails.

**All lines were read; no number is too large, and no stream is changed at an event.** Other functions in a state are refused by the rules above, so the paper needs no lists of wrapped functions as the finished proof has them (`curve_read.txt`).

**Not seen:** a number that grows by sums, or by one doubling between two events; and an array that is read again after it was written in place.
