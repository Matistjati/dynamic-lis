import RangeLIS.Curve.KAboveMain
import RangeLIS.Curve.LTextCost

/-!
# Short proof, contract 1: the outermost program

**Paper:** `lem:structure-time`, `lem:units` (d), `lem:query`, `sec:epochs`.

| words of the text | here |
|---|---|
| "the outermost group", with "all slots and the heights `[0,n]`" | `Outer`: its programs; `rootPlace` (`Curve/IRoot.lean`): the slab `(0,X]`, the heights `0 … n` |
| "After every `E` events the outermost group is built again from the present points" | the epoch `k` has the events `k E + 1 … (k+1) E`; `E = S R`, `R = ⌈n/S²⌉` |
| the structure after `i` events of the epoch `k` | `Outer.run`; the cost of the next event, with a save if one is due: `Outer.price` |
| "the outermost group in `≤ K n` time" | `Outer.Good.birth` |
| "for every `k` the first `k` events of an epoch, with all saves, cost `≤ K k S` time" | `Outer.Good.events` |
| "A query takes `≤ K (√(n/S) + g⁴ R)`" and is right | `Outer.Good.ask`; `askN` |

**Difference.** The text has epochs of `⌈n/S⌉` events; here `S ⌈n/S²⌉`, as in `aboveCaps`.  This is between `n/S` and `2 n/S` for `S² ≤ n`.
`Truth` (`Curve/ITruth.lean`) is one true history of the file; `Truth.Ok` contains that the sample is dense at all dates.  So nothing here is about probability.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Truth Place Seed rootPlace)
open RangeLIS.Curve.Above (aboveR aboveQ)

/-- **The programs of the outermost group.**  `birth`: from the points in the order of their slots; `event s D v`: the event `v`, which is the event `D` of the file, and the save if a period ends; `ask s x z`: the score `T(x,z)` of all slots, in private memory. -/
structure Outer where
  State : Type
  birth : Seed → Place → List PaperText.Below.Pt → Steps State
  event : State → ℕ → Ev → Steps State
  ask : State → ℤ → ℤ → Steps ℤ

/-- The points of a place at a date, in the order of their slots. -/
noncomputable def ptsOf (W : Truth) (I : Place) (D : ℕ) : List PaperText.Below.Pt := (I.pop W D).toList.mergeSort fun c c' => decide (c.1 ≤ c'.1)

namespace Outer

variable (A : Outer) (W : Truth) (E k : ℕ)

/-- The state after `i` events of the epoch `k`. -/
noncomputable def run : ℕ → A.State
  | 0 => (A.birth W.seed (rootPlace W (k * E)) (ptsOf W (rootPlace W (k * E)) (k * E))).val
  | i + 1 => match W.es[k * E + i]? with
    | some v => (A.event (run i) (k * E + i + 1) v).val
    | none => run i

/-- The cost of the event `i + 1` of the epoch `k`. -/
noncomputable def price (i : ℕ) : ℕ := match W.es[k * E + i]? with
  | some v => (A.event (A.run W E k i) (k * E + i + 1) v).cost
  | none => 0

/-- **The contract of the outermost program** for the numbers `n`, `S`: `T` is a factor `K`, `Q` bounds one query. -/
structure Good (b n S T Q : ℕ) : Prop where
  birth : ∀ W : Truth, W.Ok b → W.n = n → ∀ k, (k + 1) * (S * aboveR n S) ≤ W.es.length →
    (A.birth W.seed (rootPlace W (k * (S * aboveR n S))) (ptsOf W (rootPlace W (k * (S * aboveR n S))) (k * (S * aboveR n S)))).cost ≤ T * n
  events : ∀ W : Truth, W.Ok b → W.n = n → ∀ k, (k + 1) * (S * aboveR n S) ≤ W.es.length → ∀ N ≤ S * aboveR n S,
    ∑ i ∈ Finset.range N, A.price W (S * aboveR n S) k i ≤ T * (N * S)
  ask : ∀ W : Truth, W.Ok b → W.n = n → ∀ k, (k + 1) * (S * aboveR n S) ≤ W.es.length → ∀ i < S * aboveR n S, ∀ x z : ℤ, 0 ≤ x → x ≤ z → z ≤ n →
    let r := A.ask (A.run W (S * aboveR n S) k i) x z
    r.val = (rootPlace W 0).score W (k * (S * aboveR n S) + i) x z ∧ r.cost ≤ Q

end Outer

/-- `⌈√(n/S)⌉ + g⁴ R`. -/
noncomputable def askN (g n S : ℕ) : ℕ := aboveQ n S + g ^ 4 * aboveR n S

/-- **The sizes** eq:sizes: `16 ≤ g`, `M g² ≤ S`, `S² ≤ n`, with a number `h` of levels such that `(g/2)^h ≥ n`.  `M` is the number of bins of the sample. -/
structure Sizes (g h n S : ℕ) : Prop where
  g16 : 16 ≤ g
  bins : Curve.Sample.bins n * g ^ 2 ≤ S
  root : S ^ 2 ≤ n
  deep : n * 2 ^ h ≤ g ^ h

/-- The numbers that every program gets, besides the seed (size of the grid, random integers).  No program gets `κ`, `K` or `R`-dependent constants of the analysis. -/
structure Nums where
  S : ℕ
  g : ℕ
  h : ℕ

/-- **lem:structure-time, lem:units (d) for the outermost group, and lem:query**, in one sentence about a program: one number `κ` for each exponent `b` of the sample, for all sizes; `K = L(n)^(κ (h+1))`. -/
def OuterClaims (O : Nums → Outer) : Prop := ∀ b : ℕ, ∃ κ : ℕ, ∀ n S g h : ℕ, 2 ≤ n → Sizes g h n S →
  (O ⟨S, g, h⟩).Good b n S (Curve.Text.L n ^ (κ * (h + 1))) (Curve.Text.L n ^ (κ * (h + 1)) * askN g n S)

end RangeLIS.Short
