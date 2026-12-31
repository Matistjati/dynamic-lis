import RangeLIS.Curve.TAcross
import RangeLIS.Curve.TLegReads
import RangeLIS.BelowHalf.SelRead

/-!
# T2: what is stored at an adoption for a fixed end, `edgeTreeGood`

**Paper:** `lem:adoptions`, `lem:edges`.

"at an adoption `v` store a tree on `p` for the maximum of `A_v(x_*,p)+C_v(p,j)` … With additional cost `≲ 1+r` at every adoption of a layer with `r` pivots": the library's `selGood` with the free coordinates as names, the pivots as sites and one argument.
With one argument no row of the matrix oscillates, so that only the runs are paid, one for each pivot.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape Rising)
open RangeLIS.BelowHalf.Sel (Frame Tree Family Osc selGood IsAnswer within)
open RangeLIS.BelowHalf.Ord (PMat offer)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

/-- The names are the free coordinates, the sites the pivots. -/
def treeF (r₀ r₁ c₀ c₁ : ℤ) (M : Mat) : PMat := ⟨fun j p => (c₀ ≤ j ∧ j ≤ c₁) ∧ (r₀ ≤ p ∧ p ≤ r₁) ∧ r₀ ≤ p, fun j p => M p j⟩

/-- The weights, with one argument. -/
def treeM (r₀ r₁ : ℤ) (b : ℤ → ℤ) : PMat := ⟨fun p x => (r₀ ≤ p ∧ p ≤ r₁) ∧ 0 ≤ x ∧ x ≤ 0, fun p _ => b p⟩

/-- **The tree of one layer at one adoption.** -/
def edgeTreeGood : {P // EdgeTreeGood P} := by
  obtain ⟨P₁, h₁⟩ := selGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => 2 * P₁.unit n κ + 2 := by cheap
  refine ⟨P, fun n κ r₀ r₁ c₀ c₁ w m b M hr hr' hc hc' hM hw hm => ?_⟩
  have hP := hP n κ
  beta_reduce at hP
  obtain ⟨e1, e2, e3, e4⟩ := countT_spec (r₁ - r₀).toNat (r₀ + 1)
  have fam : Family ⟨c₀, c₁, r₀, r₁, 0⟩ (treeF r₀ r₁ c₀ c₁ M) (treeM r₀ r₁ b) (fun _ => r₀) fun _ => 0 := {
    okF := fun _ _ => Iff.rfl
    okM := fun _ _ => Iff.rfl
    lo_mono := fun _ _ _ _ _ => le_rfl
    ad_mono := fun _ _ _ _ _ => le_rfl
    incF := fun i t j k hit hjk h1 h2 => ⟨⟨⟨h1.1, h2.2⟩, h2.1, h1.2⟩, by
      have a1 := h1.1; have a2 := h1.2.1; have b1 := h2.1; have b2 := h2.2.1
      have := rising_full.1 hM j k i t b2.1 hjk a2.2 a1.1 hit b1.2
      show M k i + M j t ≤ M j i + M k t; omega⟩
    incM := fun i t j k hit hjk h1 h2 => ⟨⟨⟨h1.1, h2.2⟩, h2.1, h1.2⟩, by show b i + b t ≤ b i + b t; exact le_rfl⟩ }
  have fits : RangeLIS.BelowHalf.Sel.Fits ⟨c₀, c₁, r₀, r₁, 0⟩ (fun _ => 0) n := ⟨hc', hr, hr', by show (0 : ℤ) - 0 ≤ n; omega⟩
  have reads : (edgeSrc r₀ w m).Reads κ ⟨c₀, c₁, r₀, r₁, 0⟩ (treeF r₀ r₁ c₀ c₁ M) (treeM r₀ r₁ b) (fun _ => r₀) fun _ => 0 :=
    ⟨fun j p h => hm p j (feas_full.2 ⟨h.2.1, h.1⟩), fun p x h => hw p h.1.1 h.1.2, fun _ _ _ => ⟨rfl, Nat.zero_le _⟩, fun _ _ _ => ⟨rfl, Nat.zero_le _⟩⟩
  have runs' : RangeLIS.BelowHalf.Sel.Runs ⟨c₀, c₁, r₀, r₁, 0⟩ (treeF r₀ r₁ c₀ c₁ M) (treeM r₀ r₁ b) (countT (r₁ - r₀).toNat (r₀ + 1)).val := ⟨e1, fun x hx => by have := (e2 x).1 hx; show r₀ < x ∧ x ≤ r₁; omega,
    fun p x n1 h h' => by have a := h.1; have a' := h'.1; exact absurd ((e2 (p + 1)).2 ⟨by omega, by omega⟩) n1,
    fun j p n1 h h' => by have a := h.2.1; have a' := h'.2.1; exact absurd ((e2 (p + 1)).2 ⟨by omega, by omega⟩) n1⟩
  have osc : Osc (treeM r₀ r₁ b) fun _ => 0 := fun p x y _ _ _ _ => by simp [treeM]
  obtain ⟨q1, q2⟩ := h₁ n κ ⟨c₀, c₁, r₀, r₁, 0⟩ (edgeSrc r₀ w m) _ _ _ _ _ _ fam fits reads runs' osc
  rw [e3, Finset.sum_const_zero] at q1
  refine ⟨fun i d i' j s t ⟨_, a2, a3, a4, a5⟩ => ?_, ?_⟩
  · dsimp only at a2 a3 a5
    obtain ⟨⟨w1, w2⟩, -⟩ := q2 j 0 s t a2.1 a2.2 le_rfl
    have ok : ∀ p, s ≤ p → p ≤ t → (within (offer (treeF r₀ r₁ c₀ c₁ M) (treeM r₀ r₁ b) j) s t).ok 0 p := fun p h1 h2 =>
      ⟨⟨trivial, h1, h2⟩, ⟨a2, ⟨by omega, by omega⟩, by omega⟩, ⟨by omega, by omega⟩, le_rfl, le_rfl⟩
    have val : ∀ p, (within (offer (treeF r₀ r₁ c₀ c₁ M) (treeM r₀ r₁ b) j) s t).val 0 p = b p + M p j := fun p => add_comm _ _
    have wins : ∀ p, RangeLIS.BelowHalf.Ord.Win (within (offer (treeF r₀ r₁ c₀ c₁ M) (treeM r₀ r₁ b) j) s t) 0 p ↔ p ∈ Winners s t fun x => b x + M x j := fun p =>
      ⟨fun h => ⟨h.1.1.2, fun y h1 h2 => by have := h.2 y (ok y h1 h2); rwa [val, val] at this⟩, fun h => ⟨ok p h.1.1 h.1.2, fun y hy => by rw [val, val]; exact h.2 y hy.1.2.1 hy.1.2.2⟩⟩
    have ev : (edgeTreeT r₀ r₁ c₀ c₁ w m).val = (Tree.build (edgeSrc r₀ w m) ⟨c₀, c₁, r₀, r₁, 0⟩ (countT (r₁ - r₀).toNat (r₀ + 1)).val).val := rfl
    simp only [edgePick, val_bind, cost_bind, ev]
    generalize (Tree.build (edgeSrc r₀ w m) ⟨c₀, c₁, r₀, r₁, 0⟩ (countT (r₁ - r₀).toNat (r₀ + 1)).val).val.read (edgeSrc r₀ w m) ⟨c₀, c₁, r₀, r₁, 0⟩ j 0 s t = o at w1 w2 ⊢
    match hv : o.val with
    | none => rw [hv] at w1; exact absurd (ok s le_rfl a4) (w1 s)
    | some (v, l, g) =>
      rw [hv] at w1
      obtain ⟨-, ⟨y1, y2⟩, z1, z2⟩ := w1
      refine ⟨⟨(wins l).1 y1, fun p hp => y2 p ((wins p).2 hp)⟩, ⟨(wins g).1 z1, fun p hp => z2 p ((wins p).2 hp)⟩, ?_⟩
      simp only [cost_pure]; omega
  · have ec : (edgeTreeT r₀ r₁ c₀ c₁ w m).cost = (countT (r₁ - r₀).toNat (r₀ + 1)).cost + (Tree.build (edgeSrc r₀ w m) ⟨c₀, c₁, r₀, r₁, 0⟩ (countT (r₁ - r₀).toNat (r₀ + 1)).val).cost := rfl
    rw [ec, e4]
    have k : (2 * P₁.unit n κ + 2) * ((r₁ - r₀).toNat + 1) ≤ P.unit n κ * ((r₁ - r₀).toNat + 1) := Nat.mul_le_mul_right _ hP
    have k' : (2 * P₁.unit n κ + 2) * ((r₁ - r₀).toNat + 1) = 2 * (P₁.unit n κ * (1 + (r₁ - r₀).toNat + 0)) + 2 * ((r₁ - r₀).toNat + 1) := by ring
    omega

end RangeLIS.Curve
