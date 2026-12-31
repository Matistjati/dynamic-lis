import RangeLIS.Short.ClaimsParts
import RangeLIS.Short.PlanCurve

/-!
# Short proof, composition 5: the induction over the levels, and the theorem from the parts

**Paper:** `lem:units` (a), `lem:prices`, `lem:structure-time`, `thm:below`.

`tower_ok`: the groups of all capacities keep their claims with `K = L^(κ (H+1))`; **`outer_claims`**: so the outermost program keeps its contract; **`plan_below`**, **`plan_curve`**: thm:below and the whole curve from `Programs.Ok`.
Nothing is `sorry` here: these theorems have the contracts of the parts as hypotheses.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Curve.Text (L one_le_pow pow_mono)

variable {P : Programs}

/-- **The induction.** -/
theorem tower_ok (H : P.Ok) (b : ℕ) : ∃ a κ, ∀ n T h K, 2 ≤ n → h ≤ T → L n ^ (κ * (T + 1) + κ * (h + 1)) ≤ K → GroupClaims ⟨b, n, T⟩ (L n ^ a) K h (P.tower h) := by
  obtain ⟨a₁, k₁, leaf⟩ := H.leaf b
  obtain ⟨a₄, k₄, bottom⟩ := H.bottom b
  obtain ⟨a₅, k₅, fixed⟩ := H.fixed b
  -- the exponents of the direct reads: first legs and low, then crossings, then groups
  obtain ⟨a₃, leg⟩ := H.leg b
  obtain ⟨a₆, low⟩ := H.low b
  obtain ⟨a₂, kc, cross⟩ := H.cross b a₃ a₆
  obtain ⟨a, kg, group⟩ := H.group b a₁ a₂ a₃ a₄ a₅
  obtain ⟨kl, leg⟩ := leg a
  obtain ⟨kw, low⟩ := low a a₃
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = k₁ + k₄ + k₅ + kc + kg + kl + kw := ⟨_, rfl⟩
  refine ⟨a, κ, fun n T h => ?_⟩
  induction h with
  | zero =>
    intro K hn hT hK
    obtain ⟨e, he⟩ : ∃ e, κ * (T + 1) = e := ⟨_, rfl⟩
    have big : κ ≤ e := by rw [← he]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have b5 : k₅ * (T + 1) ≤ e := by rw [← he]; exact Nat.mul_le_mul_right _ (by omega)
    refine group n T 0 (L n ^ e) K hn (one_le_pow _ _) ?_ _ _ _ _ _ _ (leaf n T _ hn (pow_mono n (by omega))) (fun h' h => by omega) (bottom n T _ hn (pow_mono n (by omega))) (fixed n T _ hn (pow_mono n b5))
    rw [he] at hK
    rw [← pow_add]; exact (pow_mono n (by omega)).trans hK
  | succ h ih =>
    intro K hn hT hK
    obtain ⟨e, he⟩ : ∃ e, κ * (T + 1) + κ * (h + 1) = e := ⟨_, rfl⟩
    have e1 : κ * (T + 1) + κ * (h + 1 + 1) = e + κ := by rw [← he]; ring
    rw [e1] at hK
    have big : κ ≤ e := by rw [← he]; exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos T)).trans (Nat.le_add_right _ _)
    have b5 : k₅ * (T + 1) ≤ e := by rw [← he]; exact (Nat.mul_le_mul_right _ (by omega : k₅ ≤ κ)).trans (Nat.le_add_right _ _)
    have up : ∀ {i j k : ℕ}, i + j ≤ k → L n ^ i * L n ^ j ≤ L n ^ k := fun h => by rw [← pow_add]; exact pow_mono n h
    have G := ih (L n ^ e) hn (by omega) (by rw [he])
    have G₁ := leg n T h _ (L n ^ (e + kl)) hn (one_le_pow _ _) (up le_rfl) _ G
    -- the low calculation takes its divider with the same constant as the groups: a larger constant for both
    have G' := ih (L n ^ (e + kl)) hn (by omega) (by rw [he]; exact pow_mono n (by omega))
    have W := low n T h _ (L n ^ (e + kl + kw)) hn (one_le_pow _ _) (up le_rfl) _ _ G' G₁
    have G₂ := leg n T h _ (L n ^ (e + kl + kw)) hn (one_le_pow _ _) (up (by omega)) _ G
    have X := cross n T h _ (L n ^ (e + kl + kw + kc)) hn (one_le_pow _ _) (up le_rfl) _ _ G₂ W
    have G₃ := leg n T h _ (L n ^ (e + kl + kw + kc)) hn (one_le_pow _ _) (up (by omega)) _ G
    refine group n T (h + 1) (L n ^ (e + kl + kw + kc)) K hn (one_le_pow _ _) ((up (k := e + κ) (by omega)).trans hK) _ _ _ _ _ _ (leaf n T _ hn (pow_mono n (by omega))) (fun h' hh => ?_) (bottom n T _ hn (pow_mono n (by omega))) (fixed n T _ hn (pow_mono n (by omega)))
    obtain rfl : h' = h := by omega
    exact ⟨X, G₃⟩

/-- **The contract of the outermost program, from the parts.** -/
theorem outer_claims (H : P.Ok) : OuterClaims P.outer := by
  intro b
  obtain ⟨a, κ, tower⟩ := tower_ok H b
  obtain ⟨κ', root⟩ := H.root b a
  refine ⟨4 * κ + κ', fun n S g h hn z => ?_⟩
  refine root n h _ _ hn (one_le_pow _ (κ * (h + 1) + κ * (h + 1))) ?_ _ (tower n h h _ hn le_rfl le_rfl) S g z
  rw [← pow_add, ← pow_add]
  refine pow_mono n ?_
  have : κ' ≤ κ' * (h + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  calc _ ≤ κ * (h + 1) + κ * (h + 1) + (κ * (h + 1) + κ * (h + 1)) + κ' * (h + 1) := Nat.add_le_add_left this _
    _ = _ := by ring

/-- **thm:below from the parts.** -/
theorem plan_below (H : P.Ok) : BelowText P.outer := below_of (outer_claims H)

/-- **The theorem for the whole curve from the parts.** -/
theorem plan_curve (H : P.Ok) : CurveShort P.outer := curve_short_of (outer_claims H)

end RangeLIS.Short
