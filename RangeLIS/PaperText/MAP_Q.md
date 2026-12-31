# The whole program for a free number `S`: from the text to Lean (`Q*.lean`)

Namespace `RangeLIS.PaperText.Below.Trade`. **`TradeText`** (`QSpec.lean`) is `thm:below` for every `S`, **`TradePowers`** is `cor:powers`. **The theorem has no hypothesis: `trade_all` (`QWhole.lean`)**, for the program `tradeText K e a c S := textQ serviceT leafText lowText highText K e a c S`. Leaves: `MAP_T.md`, `MAP_P.md`; low rectangles: `MAP_U.md`; high
rectangles: `MAP_V.md`. (`trade_open` in `QLow` is the same theorem with two hypotheses, leaf and high; `trade_high` with one.) **The program is given the number `S`**; it does not compute it from `n` and `a`. So there is one program for each pair `n`, `S`, with constants that depend on neither.

| Text | Lean | Difference |
|---|---|---|
| `S = ⌈n^a⌉`, `R = ⌈n/S²⌉`, `E = ⌈n/S⌉`, `H = S R²`, saves every `Θ(R³)` events | `sizeR`, `sizeE`, `sizeH`, `sizeG` (`QSizes`) | `S` is **given** to the program; it does not compute `n^a`. `G = min(⌊S/2⌋, R³)` (the text has `D`) |
| all conditions between the sizes, also for small `n` | `Sized`, `sized : Fit n S → Sized n S` | true is `R³ ≤ 8S`, not `R³ ≤ S`; constants are explicit |
| `3/7 ≤ a ≤ 1` | `Fit n S`: `2 ≤ S ≤ n`, `n³ ≤ S⁷` | none for `n ≥ 2` (`Fit.of`, `power_fit`) |
| "Independently draw `Q` uniform integers once" | `drawS` of the library in `startQ` | none |
| `√(n/S)` in the limit of a query | `rootS`, `rootS_spec` | the integer root, by bisection, paid |
| "a separate copy of the slot contents in which the events are carried out one at a time" | `mirror` in `Frame`, `pushF` of the library | none |
| "cap setup, every query and every prefix of events of an epoch at the proved bounds" | `startQ`, `pushF`, `askF`; `Enough`, `limits_enough` | what an event does not use is kept as credit until the epoch ends |
| "There are `Õ(1 + n/S)` terms", an epoch costs `Õ(n)` | `extra_le`, `open_sum`, `epoch_good` | a leaf may cost `S` besides its points, a rectangle `S²` |
| an event: all terms that see it, `Õ(S)` | `push_sum`, `editAll_ok` | none |
| on good random numbers no limit is reached, all answers are right | `push_fine`, `start_fine`, `ask_fine`, `indexQ_right` | none |
| every bound holds for every outcome | `indexQ_cheap`, `startQ_le`, `costsQ`, `textFileQ` | none |
| `Õ(n)` words at every moment | `RemembersQ`, `DuringQ`, `remembersQ_ok`; `StoresTQ` | counted are arrays by cells and all else by the steps that made it, as in the library |
| **the theorem for every `S`** | **`TradeText`**, `thm_trade` | query `(n/S²)⁴ + √(n/S)` in place of `R⁴ + √(n/S)`: at most a constant factor (`size_real`) |
| **assignments `Õ(n^a)`, queries `Õ(n^b)`, `b = max{4-8a, (1-a)/2}`** | **`TradePowers`** | `D`, `C` do not depend on `a`; `S = ⌈n^a⌉` is given |
| `a = 1/2`: exponents `(1/2, 1/4)` | `trade_half` | the program is given `S = ⌈n^(1/2)⌉` |
| the file of the text | `textFileQ`, with the lemmas of `GFile*.lean` | factor 5 against the library's file |

The whole program: `tradeText`. The assembly: `KindGood`, `trade_kinds` (`QParts`), `trade_open` (`QLow`), `trade_high`, `trade_all`, `trade_half` (`QWhole`).

**Sizes of the stored numbers: `trade_sized`** (`QWholeSize.lean`): there is one number `b` such that on every tape, after any number of legal operations, and between two events of one assignment, every number that `tradeText` stores is at most `(n+2)^b`. The limits and what is left of them
have the bound `2^9 K lg^e n · n`; `tradeText_small` puts both together. Leaf: `leafText_sized` (`QLeafText.lean`; generic: `leaf_sized` in `QLeafSize.lean`, `QNestSize.lean`), high: `highText_sized` (`PSize*.lean`), low and the frame: `lowText_sized`, `goalSized` (`MAP_U.md`).
Not in it: the values of the array (they are inputs), lengths of lists and arrays, and numbers that exist only while something is computed.

**The conditions of `Sized`** were tested for all `n < 3000` with all `S` that fit, and some large `n`: 4,437,045 pairs. This is a test of the statement; `sized` is the proof.
