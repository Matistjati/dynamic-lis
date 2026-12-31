import RangeLIS.Curve.RSumsGood

/-!
# The sum of a list of comparisons is a screen: `sumGood`; with `rectGood`: `comparisonGood`

**Paper:** `lem:signed`, `lem:history`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.BelowHalf.Store (Vec Table VecGood TableGood vecGood tableGood)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {r₀ r₁ c₀ c₁ : ℤ}

/-- What a certified constant says. -/
theorem verdict_some {S : Shape} {Ds : List (Mat × ℕ)} {b : Box} (hb : b.In S) {c : ℤ} (h : c ∈ verdict Ds b) {p j : ℤ} (hp : b.Has p j) : matSum Ds p j = c := by
  classical
  unfold verdict at h
  by_cases a : ∀ D ∈ Ds, Flat D.1 b
  · rw [if_pos a] at h
    rw [← Option.some.inj h]
    refine congrArg List.sum (List.map_congr_left fun D hD => ?_)
    obtain ⟨c, hc⟩ := a D hD
    exact (hc p j hp).trans (hc _ _ ⟨⟨le_rfl, hb.1.1⟩, le_rfl, hb.1.2⟩).symm
  · rw [if_neg a] at h; exact absurd h (by simp)

/-- **"Flagging `≲ k` boxes"**: at most `2 k`. -/
theorem verdict_flags {S : Shape} : ∀ (Ds : List (Mat × ℕ)), (∀ D ∈ Ds, Masks S D.2 D.1) → ∀ {L : List Box}, Ordered L → (∀ b ∈ L, b.In S) →
    (L.map (verdict Ds)).countP Option.isNone ≤ 2 * countSum Ds
  | [], _, L, _, _ => by simp [verdict, List.countP_map, countSum]
  | D :: Ds, h, L, hL, hin => by
    classical
    have h1 := verdict_flags Ds (fun E hE => h E (List.mem_cons_of_mem _ hE)) hL hin
    have h2 := (h D List.mem_cons_self).nonflat hL hin
    have h3 : ∀ L : List Box, (L.map (verdict (D :: Ds))).countP Option.isNone ≤ L.countP (fun b => decide (¬ Flat D.1 b)) + (L.map (verdict Ds)).countP Option.isNone := by
      intro L
      induction L with
      | nil => simp
      | cons b L ih =>
        simp only [List.map_cons, List.countP_cons]
        have : (if (verdict (D :: Ds) b).isNone = true then 1 else 0) ≤ (if decide (¬ Flat D.1 b) = true then 1 else 0) + if (verdict Ds b).isNone = true then 1 else 0 := by
          by_cases a : Flat D.1 b
          · by_cases a' : ∀ E ∈ Ds, Flat E.1 b
            · have : ∀ E ∈ D :: Ds, Flat E.1 b := List.forall_mem_cons.2 ⟨a, a'⟩
              simp only [verdict, if_pos this]; simp
            · simp only [verdict, if_neg a']; split_ifs <;> simp_all
          · simp only [a]; split_ifs <;> simp_all
        omega
    have ec : countSum (D :: Ds) = D.2 + countSum Ds := by simp only [countSum, List.map_cons, List.sum_cons]
    have := h3 L
    omega

/-- **R1, a sequence of comparisons.** -/
def sumGood : {P // SumGood P} := by
  obtain ⟨P₁, h₁⟩ := vecGood
  obtain ⟨P₂, h₂⟩ := tableGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => (2 + 2 * P₂.unit (4 * n) 0 + κ + P₁.unit (4 * n) 0) * (4 * lg (4 * n) + 10) + 2 * P₂.unit (4 * n) 0 + 4 * P₁.unit (4 * n) 0 + lg (4 * n) + 12 + 2 := by cheap
  refine ⟨P, fun n κ r₀ r₁ c₀ c₁ ts Ds hr hn hc hn' hts => ⟨fun L hin hL => ?_, fun L hin hL => ?_⟩⟩
  · set f : ℤ × ℤ → Box := fun x => ⟨x.1, x.1, x.2, x.2⟩
    have hb : ∀ b ∈ L.map f, b.In (full r₀ r₁ c₀ c₁) := fun b hb => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
      exact ⟨⟨le_rfl, le_rfl⟩, fun p j ⟨⟨q1, q2⟩, q3, q4⟩ => by
        simp only [f] at q1 q2 q3 q4
        obtain rfl : p = x.1 := by omega
        obtain rfl : j = x.2 := by omega
        exact hin x hx⟩
    have ho : Ordered (L.map f) := by unfold Ordered; rw [List.pairwise_map]; exact hL
    obtain ⟨g1, g2⟩ := sumT_spec h₁ h₂ hn hn' hts ho hb
    have h := hP n κ
    beta_reduce at h
    have g3 : (sumT ts (L.map f)).val = L.map fun x => some (matSum Ds x.1 x.2) := by
      rw [g1, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      simp only [Function.comp, verdict]
      refine if_pos fun D _ => ⟨D.1 x.1 x.2, fun p j ⟨⟨q1, q2⟩, q3, q4⟩ => ?_⟩
      simp only [f] at q1 q2 q3 q4
      obtain rfl : p = x.1 := by omega
      obtain rfl : j = x.2 := by omega
      rfl
    have ev : ((sumScreen ts).points L).val = L.map fun x => matSum Ds x.1 x.2 := by
      simp only [sumScreen, val_bind, val_mapL]
      rw [show (fun x : ℤ × ℤ => (⟨x.1, x.1, x.2, x.2⟩ : Box)) = f from rfl, g3, List.map_map]
      exact List.map_congr_left fun x _ => rfl
    have ec : ((sumScreen ts).points L).cost = L.length + 1 + ((sumT ts (L.map f)).cost + (L.length + 1)) := by
      simp only [sumScreen, cost_bind, val_bind, val_mapL, cost_mapL]
      rw [show (fun x : ℤ × ℤ => (⟨x.1, x.1, x.2, x.2⟩ : Box)) = f from rfl, g3, List.length_map]
    refine ⟨ev, ?_⟩
    rw [ec]
    rw [List.length_map] at g2
    have k1 : (sumC P₁ P₂ n κ + 2) * (L.length + 1) ≤ P.unit n κ * (L.length + 1) := Nat.mul_le_mul_right _ (by unfold sumC; omega)
    have k2 : sumC P₁ P₂ n κ * countSum Ds ≤ P.unit n κ * countSum Ds := Nat.mul_le_mul_right _ (by unfold sumC; omega)
    rw [Nat.add_mul] at k1
    omega
  · obtain ⟨g1, g2⟩ := sumT_spec h₁ h₂ hn hn' hts hL hin
    have h := hP n κ
    beta_reduce at h
    have hm : ∀ D ∈ Ds, Masks (full r₀ r₁ c₀ c₁) D.2 D.1 := fun D hD => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hD
      exact ((List.forall₂_iff_get.1 hts).2 i (by have := hts.length_eq; omega) hi).2.1
    refine ⟨?_, ?_, ?_⟩
    · show List.Forall₂ _ L (sumT ts L).val
      rw [g1, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun b hb c hc p j hp => verdict_some (hin b hb) hc hp
    · show (sumT ts L).val.countP _ ≤ _
      rw [g1]; exact verdict_flags Ds hm hL hin
    · show (sumT ts L).cost ≤ _
      have k1 : sumC P₁ P₂ n κ * (L.length + 1) ≤ P.unit n κ * (L.length + 1) := Nat.mul_le_mul_right _ (by unfold sumC; omega)
      have k2 : sumC P₁ P₂ n κ * countSum Ds ≤ P.unit n κ * countSum Ds := Nat.mul_le_mul_right _ (by unfold sumC; omega)
      omega

/-- **R1 as R3 and R4 use it.** -/
def comparisonGood : {P // ComparisonGood P} := by
  obtain ⟨P₁, h₁⟩ := rectGood
  obtain ⟨P₂, h₂⟩ := sumGood
  obtain ⟨P, hP⟩ : Cheap fun n _ => P₂.unit n (P₁.unit n 0) := by cheap
  refine ⟨P, fun n u r₀ r₁ c₀ c₁ Cs hr hn hc hn' hCs => ?_⟩
  have h := h₂ n (P₁.unit (n + u) 0) r₀ r₁ c₀ c₁ (Cs.map fun C => (rectsT r₀ r₁ c₀ c₁ C.1).val.testT) (Cs.map fun C => (rectSum C.1, C.2)) hr hn hc hn' (by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun C hC => ?_
    obtain ⟨a1, a2, a3, a4⟩ := hCs C hC
    refine ⟨fun b hb => ⟨((h₁ n r₀ r₁ c₀ c₁ C.1 hr hn hc hn' a2).2.2 b hb).1, ((h₁ n r₀ r₁ c₀ c₁ C.1 hr hn hc hn' a2).2.2 b hb).2.trans (unit_grow P₁ (by omega))⟩, a3, a4⟩)
  have le : P₂.unit n (P₁.unit (n + u) 0) ≤ P.unit (n + u) 0 := by
    refine le_trans ?_ (hP (n + u) 0)
    unfold Price.unit
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (DynLIS.CubeBlock.K3.lg_mono (by omega)) _))
  have h' := h.mono le le_rfl
  exact ⟨fun L hL ho => ⟨(h'.points L hL ho).1, (h'.points L hL ho).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)⟩,
    fun L hL ho => ⟨(h'.test L hL ho).1, (h'.test L hL ho).2.1, (h'.test L hL ho).2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)⟩⟩

end RangeLIS.Curve
