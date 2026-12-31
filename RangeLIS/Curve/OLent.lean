import RangeLIS.Curve.ORep
import RangeLIS.Curve.OFile

/-!
# What a low crossing lends to its groups

**Paper:** `lem:low-step`.

`Book x c O`: the state `x` keeps the openings `O`, by increasing dates.  `atT_spec`: the last one until a date.  `profile_spec`: the reader of a cut for the opening `π`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.BelowHalf.Store (Table)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock (K3.last)

variable {A : Ind.Maker} {x : Cross A} {c n j : ℕ} {O : List Begin}

/-- **The openings of the state**, at most `c + 1` of them. -/
structure Book (x : Cross A) (c : ℕ) (O : List Begin) : Prop where
  rep : Rep x.opens c O
  num : x.m = O.length
  dates : (O.map Begin.date).Pairwise (· < ·)

/-- The price of a search for a date. -/
noncomputable def ap (n : ℕ) : ℕ := lg n * (tp n + 1) + 1

theorem Book.lt (h : Book x c O) {i j : ℕ} (hi : i < O.length) (hj : j < O.length) (hij : i < j) : O[i].date < O[j].date := by
  have := List.pairwise_iff_getElem.1 h.dates i j (by simpa using hi) (by simpa using hj) hij
  simpa using this

/-- **The last opening until `t`.** -/
theorem atT_spec (h : Book x c O) (hc : c ≤ n) {t : ℕ} (hj : j < O.length) (h1 : O[j].date ≤ t) (h2 : ∀ i (hi : i < O.length), j < i → t < O[i].date) : (x.atT t).val = j ∧ (x.atT t).cost ≤ ap n := by
  have ln := h.rep.len
  have hm := h.num
  set p : ℤ → Steps Bool := fun k => do
    let o ← x.opens.get k
    return match o with
      | none => false
      | some o => decide (o.date ≤ t) with hp
  have ev : ∀ (i : ℤ), 0 ≤ i → i ≤ (x.m : ℤ) - 1 → (∃ hi : i.toNat < O.length, (p i).val = decide (O[i.toNat].date ≤ t)) ∧ (p i).cost ≤ tp n := fun i i1 i2 => by
    obtain ⟨a, b⟩ := h.rep.get hc (k := i.toNat) (by omega)
    have hi : i.toNat < O.length := by omega
    rw [Int.toNat_of_nonneg i1, List.getElem?_eq_getElem hi] at a
    rw [Int.toNat_of_nonneg i1] at b
    exact ⟨⟨hi, by simp only [hp, val_bind, val_pure, a]⟩, by simpa only [hp, cost_bind, cost_pure, add_zero] using b⟩
  have e : (K3.last 0 ((x.m : ℤ) - 1) p).val = j := by
    refine DynLIS.CubeBlock.K3.last_eq (by omega) (by omega) (fun i i1 i2 => ?_) fun i i1 i2 => ?_
    · obtain ⟨hi, e⟩ := (ev i i1 (by omega)).1
      rw [e, decide_eq_true_eq]
      rcases Nat.lt_or_ge i.toNat j with l | l
      · exact (h.lt hi hj l).le.trans h1
      · have : i.toNat = j := by omega
        simp only [this]; exact h1
    · obtain ⟨hi, e⟩ := (ev i (by omega) i2).1
      rw [e, decide_eq_false_iff_not, not_le]
      exact h2 _ hi (by omega)
  have cs := DynLIS.CubeBlock.K3.last_cost_le (N := n) (κ := tp n) (p := p) (lo := 0) (hi := (x.m : ℤ) - 1) (by omega) fun i i1 i2 => (ev i i1 i2).2
  have d1 : (x.atT t).val = (K3.last 0 ((x.m : ℤ) - 1) p).val.toNat := rfl
  have d2 : (x.atT t).cost = (K3.last 0 ((x.m : ℤ) - 1) p).cost + 0 := rfl
  rw [d1, d2, e]
  exact ⟨by simp, by unfold ap; omega⟩

/-- An opening is found by its own date. -/
theorem atT_own (h : Book x c O) (hc : c ≤ n) (hj : j < O.length) : (x.atT O[j].date).val = j ∧ (x.atT O[j].date).cost ≤ ap n :=
  atT_spec h hc hj le_rfl fun _ hi l => h.lt hj hi l

/-- **The reader of the cut `k` of a row, for the opening `j`.** -/
theorem profile_spec (h : Book x c O) (hc : c ≤ n) (hj : j < O.length) {back : Bool} {k κ : ℕ} {B : Sweep} (hk : (if back then O[j].back else O[j].front)[k]? = some B) {S S' : BelowHalf.Meet.Shape} {F F' : BelowHalf.Meet.Mat} (hB : (famReadT B).Reads S F κ)
    (hS : ∀ i v, S'.Feas i v → S.Feas i (if back then v - x.δ else v)) (hF : ∀ i v, S'.Feas i v → F' i v = F i (if back then v - x.δ else v)) :
    (x.profileT back k O[j].date).Reads S' F' (ap n + tp n + κ) := fun i v f => by
  obtain ⟨a, b⟩ := atT_own h hc hj
  have ln := h.rep.len
  obtain ⟨a', b'⟩ := h.rep.get hc (k := j) (by omega)
  rw [List.getElem?_eq_getElem hj] at a'
  obtain ⟨r1, r2⟩ := hB i _ (hS i v f)
  have s1 : (x.storeT back k O[j].date).val = some B := by
    simp only [Cross.storeT, val_bind, val_pure, a, a']; exact hk
  have s2 : (x.storeT back k O[j].date).cost ≤ ap n + tp n := by
    simp only [Cross.storeT, cost_bind, cost_pure, a, add_zero]; exact Nat.add_le_add b b'
  constructor
  · simp only [Cross.profileT, val_bind, s1]; rw [r1, hF i v f]
  · simp only [Cross.profileT, cost_bind, s1]; exact Nat.add_le_add s2 r2

end RangeLIS.Curve.Low
