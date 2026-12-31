import RangeLIS.PaperText.XGapDefs
import RangeLIS.PaperText.QWhole
import RangeLIS.PaperText.BMain

/-!
# Insertions, deletions and empty places for range queries: what is proved

* `BotStep`: **empty cells are free**: with a number `b` below all values, a structure for `2N` integers gives one for `N` cells that may be emptied; an update is **one** assignment, so this also holds for a worst-case bound.
* `GapStep`: **insertions and deletions**: a structure for `slotN n ≤ 12 n` cells gives one for lists of at most `n` places; an update costs `O(log² n)` assignments, amortised, a query `O(log n)` steps more.
* `Couple`: a structure that is right on fixed requests is right against an adversary that sees the answers.
* **`Lists`**: the three together, for any structure for integers.
* **`ListTradeText`**, `ListTradePowers`: the instance `tradeText` (paper 2, any `S`): the words of `TradeText`, `TradePowers` (`QSpec.lean`), for lists.
* **`CorIndel`**: the instance of paper 1 (cor:indel a), from **thm:worst** (`RangeLIS.Headline.CorridorWorst`, as in cor:line): every single query, every single assignment and emptying; insertions and deletions amortised.  Only the second step is needed, since the structure has empty cells itself: no `b`, all integers are allowed.
* **`ListLine`**: the same from **thm:main** (`RangeLIS.Headline.Corridor`), with one amortised bound for all updates.  It needs less to be trusted: no work that is paid in parts (`Later`).

**A number below all values.**  The array of `tradeText` has integers without a bound, and `b < v` is asked of all values that occur: a program for words has such a number.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Gap Steps
open RangeLIS.PivotAlg (lg)
open RangeLIS.BelowHalf (Service Policy)
open RangeLIS.BelowHalf.Odds (tapes numBits)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.Below.Trade (Fit Stored StoredQ tradeText TradeStores)

/-! ### The general theorems -/

def Couple : Prop := ∀ {τ α ε : Type} (V : Dyn τ α ε) (W : World α ε) (Init : α → Prop) (Ok : Op ε → Prop) (tapes : Finset τ) (T : ℕ) (δ P U Q : ℝ), 0 ≤ U →
  Fixed V W Init Ok tapes T δ P U Q → Against V W Init Ok tapes T δ P U Q

def BotStep : Prop := ∀ {τ : Type} (V : Dyn τ (List ℤ) (ℕ × ℤ)) (b : ℤ) (N : ℕ) (tapes : Finset τ) (T : ℕ) (δ P U Q : ℝ),
  Fixed V intsW (fun A => A.length = 2 * N) (IntsOk (2 * N)) tapes T δ P U Q →
    Fixed (botV V b) cellsW (fun a => a.length = N ∧ Vals (b < ·) a) (CellsOk (b < ·) N) tapes T δ (P + N + 2) (U + 1) (Q + 1)

/-- `T` requests to the list are at most `T (5 lg² n + 1)` requests to the array. -/
def GapStep : Prop := ∀ {τ : Type} (V : Dyn τ Arr (ℕ × Option ℤ)) (ok : ℤ → Prop) (n : ℕ) (tapes : Finset τ) (T : ℕ) (δ P U Q : ℝ), 1 ≤ n → 0 ≤ U → 0 ≤ Q →
  Fixed V cellsW (fun a => a.length = slotN n ∧ Vals ok a) (CellsOk ok (slotN n)) tapes (T * (5 * lg n ^ 2 + 1)) δ P U Q →
    Fixed (gapV V n) (listW n) (fun xs => xs.length ≤ n ∧ Vals ok xs) (ListOk ok) tapes T δ (P + 200 * n) (5 * lg n ^ 2 * (U + 20)) (Q + 2 * lg n + 4)

/-- **From assignments and range queries to insert, delete, assign, empty and range queries**: `Õ(U)` amortised in every prefix, `Q + O(log n)`, the same probability, against an adversary that sees the answers. -/
def Lists : Prop := ∀ {τ : Type} (S : Service τ) (b : ℤ) (n : ℕ) (tapes : Finset τ) (T : ℕ) (δ P U Q : ℝ), 1 ≤ n → 0 ≤ U → 0 ≤ Q →
  Fixed (ofService S) intsW (fun A => A.length = 2 * slotN n) (IntsOk (2 * slotN n)) tapes (T * (5 * lg n ^ 2 + 1)) δ P U Q →
    Against (gapV (botV (ofService S) b) n) (listW n) (fun xs => xs.length ≤ n ∧ Vals (b < ·) xs) (ListOk (b < ·)) tapes T δ (P + 300 * n) (5 * lg n ^ 2 * (U + 21)) (Q + 2 * lg n + 5)

/-! ### Memory -/

/-- `mem ω a qs M`: started with `a` and the random bits `ω`, the structure has at most `M` words after the requests `qs`, and while it serves the next one. -/
abbrev Mem (τ α ε : Type) := τ → α → List (Op ε) → ℕ → Prop

/-- The memory of `gapV V n`: that of the array structure, also after every single assignment of the next update `e`, the layout (`Lay.cells`: at most 4 words for a node and 3 for a leaf besides its elements), its four numbers, and what the layout writes for `e` (its steps). -/
def memG {τ : Type} (ok : ℤ → Prop) (mem : Mem τ Arr (ℕ × Option ℤ)) (n : ℕ) : Mem τ Arr Edit := fun ω xs qs M =>
  let G₀ := (startG n xs).val
  let G := layG G₀ qs
  ∀ e : Edit, ListOk ok (.edit e) → ∀ ms, ms <+: (editG G e).val.2 →
    ∃ M₀, mem ω (cellsG G₀).val (downs G₀ qs ++ sends ms) M₀ ∧ M₀ + (G.lay.cells + 4) + (editG G e).cost ≤ M

/-- The memory of `botV V b`: that of `V`. -/
def memB {τ : Type} (b : ℤ) (mem : Mem τ (List ℤ) (ℕ × ℤ)) : Mem τ Arr (ℕ × Option ℤ) := fun ω a qs M =>
  mem ω (twice b a) (qs.map (downB b)) M

/-- A request in the words of paper 2: positions from 1. -/
def toE : Op (ℕ × ℤ) → E.Op
  | .edit e => .assign (e.1 + 1) e.2
  | .ask l r => .report (l + 1) (r + 1)

/-- The adversary that makes the requests `qs`, whatever it sees. -/
def advOf (qs : List (Op (ℕ × ℤ))) : E.Adversary := fun seen => toE (qs.getD seen.length (.ask 0 0))

/-- The memory of a program of paper 2, as in `TradeText`. -/
def memS (St : Stored) : Mem (List Bool) (List ℤ) (ℕ × ℤ) := fun w A qs M => St w A (E.policy (advOf qs)) qs.length M

/-! ### The structure of paper 2 -/

/-- **The program for lists of at most `n` places**, for a given `S` and a number `b` below all values.  The array has `2 slotN n ≤ 24 n` positions, and `4 S` is its number `S`.  The list lies in the library's array with gaps (`RangeLIS/GapDefs.lean`), not in the program for lem:file; tree and sizes are the same. -/
def listTrade (K e a c S n : ℕ) (b : ℤ) : Dyn (List Bool) Arr Edit := gapV (botV (ofService (tradeText K e a c (4 * S))) b) n

def ListStores (K e a c S n : ℕ) (b : ℤ) : Mem (List Bool) Arr Edit := memG (b < ·) (memB b (memS (TradeStores K e a c (4 * S)))) n

/-- `Bounds` of `QSpec.lean` for lists: `U` bounds an update (insert, delete, assign, empty) and `Q` a query, without constant and logarithms.  The list begins with at most `n` places; an adversary may choose any places, and values above `b`. -/
def ListBounds (V : Dyn (List Bool) Arr Edit) (mem : Mem (List Bool) Arr Edit) (b : ℤ) (B D : ℝ) (C bits n : ℕ) (U Q : ℝ) : Prop :=
  ∀ xs : Arr, xs.length ≤ n → Vals (b < ·) xs → ∀ adv : Adv Edit, (∀ seen, ListOk (b < ·) (adv seen)) →
    let run := fun w t => play V (listW n) adv t (V.start w xs).val xs []
    (∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B → 1 - (n : ℝ) ^ (-B) ≤ prob (tapes bits) fun w => AllRight (listW n) (run w t)) ∧
    ∀ w ∈ tapes bits, ((V.start w xs).cost : ℝ) ≤ D * n * Real.logb 2 n ^ C ∧
      ∀ t : ℕ, (∃ M : ℕ, (M : ℝ) ≤ D * n * Real.logb 2 n ^ C ∧ mem w xs ((run w t).map Done.op) M) ∧
        (∀ x ∈ run w t, ∀ l r, x.op = .ask l r → (x.steps : ℝ) ≤ D * Q * Real.logb 2 n ^ C) ∧
        ∀ k : ℕ, (((editTimes (run w t)).take k).sum : ℝ) ≤ k * (D * U * Real.logb 2 n ^ C)

/-- **Paper 2 with insertions, deletions and empty places, for every given `S`** with `n^(3/7) ≤ S ≤ n`: against every adversary that sees the answers, the first `n^B` requests are all right with probability at least `1 - n^(-B)`; for every outcome of the random bits preprocessing takes `Õ(n)` time, `Õ(n)` words
are stored, each query takes `Õ((n/S²)⁴ + √(n/S))` time, and in every prefix the updates take `Õ(S)` time on average.  `D`, `C` do not depend on `n`, `S`, `b`.

Differences from the text (cor:indel-below): (1) `b` is a **given integer** below all values that occur; that `⊥` can also be an extra symbol, because the structure only compares and copies values, is not in Lean.  (2) The program for the array is that for `a = ⌈B⌉ + 3`; the text uses `B + 1` in place of `B`.  Only the constants differ.
(3) The array with gaps is the library's (see `listTrade`).  (4) How many bits the stored numbers have is not said here, but in `list_sized` (`XGapSize.lean`). -/
def ListTradeText (B : ℝ) : Prop :=
  ∃ (K e C : ℕ) (D : ℝ), let a := ⌈B⌉₊ + 3
    ∀ n S : ℕ, Fit n S → (numBits a a (2 * slotN n) : ℝ) ≤ D * Real.logb 2 n ^ 2 ∧
      ∀ b : ℤ, ListBounds (listTrade K e a a S n b) (ListStores K e a a S n b) b B D C (numBits a a (2 * slotN n)) n S (((n : ℝ) / (S : ℝ) ^ 2) ^ 4 + √((n : ℝ) / S))

/-- For powers of `n`: with `S = ⌈n^α⌉`, `3/7 ≤ α ≤ 1`: updates `Õ(n^α)`, queries `Õ(n^β)`, `β = max (4 - 8α) ((1 - α)/2)`. -/
def ListTradePowers (B : ℝ) : Prop :=
  ∃ (K e C : ℕ) (D : ℝ), let a := ⌈B⌉₊ + 3
    ∀ α : ℝ, 3 / 7 ≤ α → α ≤ 1 → ∀ n : ℕ, 2 ≤ n → let S := ⌈(n : ℝ) ^ α⌉₊
      (numBits a a (2 * slotN n) : ℝ) ≤ D * Real.logb 2 n ^ 2 ∧ ∀ b : ℤ, ListBounds (listTrade K e a a S n b) (ListStores K e a a S n b) b B D C (numBits a a (2 * slotN n)) n ((n : ℝ) ^ α) ((n : ℝ) ^ max (4 - 8 * α) ((1 - α) / 2))

/-! ### The structure of paper 1 -/

/-- The updates in a list of requests. -/
def editsOf {ε : Type} (qs : List (Op ε)) : List ε := qs.filterMap fun
  | .edit e => some e
  | .ask _ _ => none

section corridor
open RangeLIS.Corridor

/-- The structure of thm:main with the period `E`, for arrays of cells. -/
def corV (E : ℕ) : Dyn Unit Arr (ℕ × Option ℤ) := ⟨Wrap.State corridor, fun _ a => Wrap.build corridor (Wrap.fixed E) a, fun σ e => Wrap.assign corridor σ e.1 e.2, Wrap.query corridor⟩

/-- The structure of thm:worst with the period `E`. -/
def worV (E : ℕ) : Dyn Unit Arr (ℕ × Option ℤ) := ⟨Worst.State corridor, fun _ a => Worst.build corridor (Wrap.fixed E) (Worst.phiS 149) a, fun σ e => Worst.assign corridor σ e.1 e.2, Worst.query corridor⟩

/-- Their memory: the steps spent on what is stored (`Wrap.memory`, `Worst.memory` of the library). -/
def memC (E : ℕ) : Mem Unit Arr (ℕ × Option ℤ) := fun _ a qs M => Wrap.memory corridor (Wrap.fixed E) a (editsOf qs) ≤ M
def memW (E : ℕ) : Mem Unit Arr (ℕ × Option ℤ) := fun _ a qs M => Worst.memory corridor (Wrap.fixed E) (Worst.phiS 149) a (editsOf qs) ≤ M

end corridor

/-- **The deterministic programs for lists of at most `n` places**, for a given period `E`. -/
def listLine (E n : ℕ) : Dyn Unit Arr Edit := gapV (corV E) n
def listWorst (E n : ℕ) : Dyn Unit Arr Edit := gapV (worV E) n

/-- What `ListLine` and `CorIndel` have in common: **every** answer is right, a query takes at most `K (n+1)^(a+ε)`, preprocessing and memory `K (n+1)^(1+ε)`. -/
def LineBounds (V : Dyn Unit Arr Edit) (mem : Mem Unit Arr Edit) (K ε a : ℝ) (n : ℕ) (xs : Arr) (run : List (Done Arr Edit)) : Prop :=
  AllRight (listW n) run ∧ ((V.start () xs).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε) ∧ (∃ M : ℕ, (M : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε) ∧ mem () xs (run.map Done.op) M) ∧
    ∀ x ∈ run, ∀ l r, x.op = .ask l r → (x.steps : ℝ) ≤ K * ((n : ℝ) + 1) ^ (a + ε)

/-- **Paper 1 with insertions, deletions and empty places, from thm:main**: for every `ε > 0` there is a `K` such that for all `0 ≤ a ≤ 1` and `n ≥ 1`: `LineBounds`, and in every prefix the updates (insert, delete, assign, empty) take at most `K (n+1)^(1-a+ε)` on average.  Deterministic; any integers; any places.
The period is that of cor:line for the array, which has `slotN n` positions. -/
def ListLine : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (a : ℝ) (n : ℕ), 0 ≤ a → a ≤ 1 → 1 ≤ n → let E := ⌈((slotN n : ℝ) + 1) ^ a⌉₊; let V := listLine E n
    ∀ xs : Arr, xs.length ≤ n → ∀ (adv : Adv Edit) (t : ℕ), let run := play V (listW n) adv t (V.start () xs).val xs []
      LineBounds V (memG (fun _ => True) (memC E) n) K ε a n xs run ∧ ∀ k : ℕ, (((editTimes run).take k).sum : ℝ) ≤ k * (K * ((n : ℝ) + 1) ^ (1 - a + ε))

/-- **cor:indel (a), from thm:worst**: "cor:line holds with places instead of positions.  *Every single* query takes `O((n+1)^(a+ε))` time, and *every single* operation that assigns to a place or empties it `O((n+1)^(1-a+ε))`.  For every `k` the first `k` insertions and deletions take `k O((n+1)^(1-a+ε))` time together."

The period is that of cor:line for the array of the proof, which has `N = slotN n ≤ 12 n` positions: `E = ⌈(N+1)^a⌉`, not `⌈(n+1)^a⌉`.  As in cor:line the structure is given `E`, and computing it is not counted.  An operation at a place that does not exist and an insertion into a full list are allowed and change nothing.
How many bits the stored numbers have is not said here. -/
def CorIndel : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (a : ℝ) (n : ℕ), 0 ≤ a → a ≤ 1 → 1 ≤ n → let E := ⌈((slotN n : ℝ) + 1) ^ a⌉₊; let V := listWorst E n
    ∀ xs : Arr, xs.length ≤ n → ∀ (adv : Adv Edit) (t : ℕ), let run := play V (listW n) adv t (V.start () xs).val xs []
      LineBounds V (memG (fun _ => True) (memW E) n) K ε a n xs run ∧
      (∀ x ∈ run, ∀ i c, x.op = .edit (.set i c) → (x.steps : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 - a + ε)) ∧
      ∀ k : ℕ, (((moveTimes run).take k).sum : ℝ) ≤ k * (K * ((n : ℝ) + 1) ^ (1 - a + ε))

end RangeLIS.PaperText.XGap
