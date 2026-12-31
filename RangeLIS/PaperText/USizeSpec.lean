import RangeLIS.PaperText.QSpec
import RangeLIS.BelowHalf.SizeEpoch

/-!
# The sizes of the stored numbers, for free `S` (contract of one kind of terms)

"All other stored numbers are slots, heights, scores, differences of scores, and sums of polynomially many numbers `±1`.  So each of them fits into `O(1)` words" ("Space" of a section of an earlier version of the text).  This is about **every tape**, so nothing is asked of the random numbers except their size, and no answer has to be right.

**`TermSized O num kd b`**: the contract of the terms of kind `kd` (leaf, low, high).  `num B s` is the list of all numbers in the state `s`: "each is between `-B` and `B`".  Each kind has its own list, one type after another, with a name for each field (as in `LSmallWords.lean`), and one exponent `b`: all numbers are at most `(n+2)^b`.
A constant is not lost: `n + 2 ≥ 4`, so `2^64 (n+2)^5 ≤ (n+2)^37`.

What the frame gives for it (`SizeInv`), at a birth and at each event in the span:
* `Birth`: the term is one of the partition of some points of the grid (`TermOk`: span, divider, its points, the scores of a low and of a high term).  `Birth.seated`: the library's condition `Seated`, `Birth.tidy`: its points are `Tidy`.
* `Tidy`: the present points of the span: by slots, in the grid, slots and heights even, different heights, at most `n`.
* `Moves`: the event is a real one: a point that goes was there, a point that comes was not.  At most `E` events.

`T e Z k s` is a condition on a state `s` of the term `e` with the present points `Z` after exactly `k` events in its span; it may ignore `e` and `Z`.  Nothing is asked for events outside of the span: they do not reach the term.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf
open WaveLIS (Point Sorted)
open RangeLIS.BelowHalf.Frame (Env TermOps OnGrid Seated)

/-- **What a term is told**, as sizes: a number `S` with `Fit n S`, at most `12n` slots, and random numbers below `128 (n+2)` (any tape). -/
structure Given (n S m : ℕ) (ws : List ℕ) : Prop where
  fit : Fit n S
  slots : m ≤ 12 * n
  words : ∀ w ∈ ws, w < 128 * (n + 2)

/-- **Points of the grid at some date**, or those of a span. -/
structure Tidy (env : Env) (Z : List Point) : Prop where
  sorted : Sorted Z
  grid : ∀ z ∈ Z, OnGrid env z
  even : ∀ z ∈ Z, 2 ∣ z.1 ∧ 2 ∣ z.2
  heights : (Z.map Prod.snd).Nodup
  few : Z.length ≤ env.n

/-- **A term of the outer partition**, for some points of the grid. -/
def Birth (env : Env) (e : Entry) : Prop := ∃ Z : List Point, Tidy env Z ∧ TermOk (strip Z 0 env.X) env.B env.S env.P 0 (2 * env.n) Z e

/-- **An event**: `Z` before, `Z'` after. -/
def Moves (up : Bool) (z : Point) (Z Z' : List Point) : Prop := if up then z ∈ Z' ∧ Z = Z'.erase z else z ∈ Z ∧ Z' = Z.erase z

/-- The condition `T` holds at a birth and stays true in an event. -/
structure SizeInv (O : TermOps) (env : Env) (kd : Kind) (T : Entry → List Point → ℕ → O.State → Prop) : Prop where
  new : ∀ e : Entry, Birth env e → e.term.kind = kd → T e e.pts 0 (O.build env e).val
  push : ∀ (e : Entry) (Z Z' : List Point) (k : ℕ) (s : O.State) (z : Point) (up : Bool), Birth env e → e.term.kind = kd → k + 1 ≤ env.E → OnGrid env z → 2 ∣ z.1 → 2 ∣ z.2 → e.term.Sees z.2 →
    Tidy env Z → Tidy env Z' → (∀ p ∈ Z, e.term.Sees p.2) → (∀ p ∈ Z', e.term.Sees p.2) → Moves up z Z Z' → T e Z k s → T e Z' (k + 1) (O.edit env s z up).val

/-- **The contract for the sizes of one kind of terms**, with the list `num` and the exponent `b`. -/
def TermSized (O : TermOps) (num : ℤ → O.State → Prop) (kd : Kind) (b : ℕ) : Prop :=
  ∀ {n S m : ℕ} {ws : List ℕ}, Given n S m ws → let env := envQ n S (2 * m) ws
    ∃ T : Entry → List Point → ℕ → O.State → Prop, SizeInv O env kd T ∧ ∀ (e : Entry) (Z : List Point) (k : ℕ) (s : O.State), k ≤ env.E → T e Z k s → ∀ B : ℤ, ((n : ℤ) + 2) ^ b ≤ B → num B s

/-! ### What follows at once -/

variable {env : Env} {e : Entry}

theorem Tidy.band {Z : List Point} (h : Tidy env Z) (l w : ℤ) : Tidy env (band Z l w) where
  sorted := h.sorted.sublist List.filter_sublist
  grid z hz := h.grid z (List.mem_filter.1 hz).1
  even z hz := h.even z (List.mem_filter.1 hz).1
  heights := h.heights.sublist (List.filter_sublist.map Prod.snd)
  few := (List.length_filter_le _ _).trans h.few

theorem Birth.seated (h : Birth env e) : Seated env e := by obtain ⟨Z, t, ok⟩ := h; exact Frame.seated_of t.sorted t.grid t.few ok

theorem Birth.tidy (h : Birth env e) : Tidy env e.pts := by obtain ⟨Z, t, ok⟩ := h; rw [ok.pts]; exact t.band _ _

theorem Birth.sees (h : Birth env e) : ∀ p ∈ e.pts, e.term.Sees p.2 := by obtain ⟨Z, t, ok⟩ := h; rw [ok.pts]; exact fun p hp => (mem_band.1 hp).2

end RangeLIS.PaperText.Below.Trade
