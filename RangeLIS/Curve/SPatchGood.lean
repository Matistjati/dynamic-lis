import RangeLIS.Curve.SPatch

/-!
# S4, first paragraph: the screen of `k` known masks

**Paper:** `lem:flags`, `lem:term-tests`.  `maskScreen_good` belongs to `lem:patch-list`.

"A known mask … can be applied on an ordered list in `≲ 1` time beyond the list itself."  `masksT_spec`: `k` masks on `b` boxes cost `b + k log b`, and at most `2 k` boxes are flagged.  `maskScreen_good`: this is a `Screen`.
"Arbitrary known stripes use the same test.  A known added or removed *rectangle* also works": `patchOf_good`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat Edit)
open Steps

instance (p : Patch) (b : Box) : Decidable (p.inn b) := by unfold Patch.inn; infer_instance

variable {ps : List Patch} {r₀ r₁ c₀ c₁ : ℤ} {a : ℕ}

/-- All masks, one after the other. -/
theorem patchesT_spec {L : List Box} (hL : ∀ b ∈ L, b.In (full r₀ r₁ c₀ c₁)) (o : Ordered L) : ∀ (ps : List Patch), (∀ p ∈ ps, p.Good c₀ c₁ a) → ∀ (X : Array ℤ) (Z : Array Bool), X.size = L.length + 1 → Z.size = L.length + 1 →
    let r := patchesT L.toArray ps X Z
    (∀ (i : ℕ) (hi : i < L.length), ∑ u ∈ Finset.range (i + 1), r.val.1.getD u 0 = (∑ u ∈ Finset.range (i + 1), X.getD u 0) + (ps.map fun p => if p.inn L[i] then BelowHalf.Dual.sign p.up else 0).sum ∧
        (r.val.2.getD i false = true ↔ Z.getD i false = true ∨ ∃ p ∈ ps, p.bad L[i])) ∧
      (flagsOf r.val.2 L.length).card ≤ (flagsOf Z L.length).card + 2 * ps.length ∧ r.cost ≤ ps.length * (4 * ((Nat.log 2 (L.length + 1) + 2) * (a + 2)) + 5) + 1
  | [], _, X, Z, _, _ => by simp [patchesT]
  | p :: ps, h, X, Z, hX, hZ => by
    have A := patchT_spec (h p List.mem_cons_self) hL o hX hZ
    simp only [patchesT, val_bind, cost_bind, cost_tick]
    generalize patchT L.toArray p X Z = r at A ⊢
    obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := A
    have B := patchesT_spec hL o ps (fun q hq => h q (List.mem_cons_of_mem _ hq)) r.val.1 r.val.2 a1 a2
    generalize patchesT L.toArray ps r.val.1 r.val.2 = r' at B ⊢
    obtain ⟨b1, b2, b3⟩ := B
    refine ⟨fun i hi => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [(b1 i hi).1, List.map_cons, List.sum_cons]
      by_cases g : p.inn L[i]
      · rw [(a3 i hi).1 g, if_pos g]; ring
      · rw [(a3 i hi).2.1 g, if_neg g]; ring
    · rw [(b1 i hi).2, (a3 i hi).2.2, or_assoc]; simp
    · rw [List.length_cons]; omega
    · rw [List.length_cons, add_mul, one_mul]; omega

theorem sumsT_spec (X : Array ℤ) (Z : Array Bool) : ∀ (m i : ℕ) (s : ℤ), (sumsT X Z i m s).val = (List.range' i m).map (fun t => if Z.getD t false = true then none else some (s + ∑ u ∈ Finset.Ico i (t + 1), X.getD u 0)) ∧ (sumsT X Z i m s).cost = m + 1
  | 0, i, s => by simp [sumsT]
  | m + 1, i, s => by
    obtain ⟨a1, a2⟩ := sumsT_spec X Z m (i + 1) (s + X.getD i 0)
    simp only [sumsT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a1, a2, List.range'_succ, List.map_cons]
    refine ⟨?_, by omega⟩
    congr 1
    · simp
    · refine List.map_congr_left fun t ht => ?_
      have := (List.mem_range'_1.1 ht).1
      rw [Finset.sum_eq_sum_Ico_succ_bot (show i < t + 1 by omega), add_assoc]

/-- The answers, place by place. -/
theorem masksT_val (h : ∀ p ∈ ps, p.Good c₀ c₁ a) {L : List Box} (hL : ∀ b ∈ L, b.In (full r₀ r₁ c₀ c₁)) (o : Ordered L) :
    ((masksT ps L).val.length = L.length ∧ ∀ (i : ℕ) (hi : i < L.length), ((∃ p ∈ ps, p.bad L[i]) → (masksT ps L).val[i]? = some none) ∧
        ((¬ ∃ p ∈ ps, p.bad L[i]) → (masksT ps L).val[i]? = some (some (ps.map fun p => if p.inn L[i] then BelowHalf.Dual.sign p.up else 0).sum))) ∧
      (masksT ps L).val.countP Option.isNone ≤ 2 * ps.length ∧ (masksT ps L).cost ≤ 6 * (L.length + 2) + 8 * (a + 2) * (ps.length * (Nat.log 2 (L.length + 1) + 2)) := by
  have A := patchesT_spec hL o ps h (List.replicate (L.length + 1) (0 : ℤ)).toArray (List.replicate (L.length + 1) false).toArray (by simp) (by simp)
  have x0 : ∀ u, (List.replicate (L.length + 1) (0 : ℤ)).toArray.getD u 0 = 0 := fun u => by
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_replicate]; split_ifs <;> rfl
  have z0 : ∀ u, (List.replicate (L.length + 1) false).toArray.getD u false = false := fun u => by
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_replicate]; split_ifs <;> rfl
  have f0 : flagsOf (List.replicate (L.length + 1) false).toArray L.length = ∅ := by simp only [flagsOf, z0]; simp
  rw [f0] at A
  simp only [x0, z0, Finset.sum_const_zero, zero_add, Bool.false_eq_true, false_or, Finset.card_empty] at A
  simp only [masksT, val_bind, val_toArrayL, val_replicateL, cost_bind, cost_toArrayL, cost_replicateL, List.size_toArray, List.length_replicate]
  generalize patchesT L.toArray ps (List.replicate (L.length + 1) (0 : ℤ)).toArray (List.replicate (L.length + 1) false).toArray = r at A ⊢
  obtain ⟨a1, a2, a3⟩ := A
  obtain ⟨s1, s2⟩ := sumsT_spec r.val.1 r.val.2 L.length 0 0
  rw [s1, s2]
  refine ⟨⟨by simp, fun i hi => ?_⟩, ?_, ?_⟩
  · rw [List.getElem?_map, List.getElem?_range' hi, ← (a1 i hi).2, ← (a1 i hi).1, Option.map_some]
    simp only [Nat.zero_add, Nat.one_mul, zero_add]
    exact ⟨fun g => by rw [if_pos g], fun g => by rw [if_neg g, ← Finset.range_eq_Ico]⟩
  · refine le_trans (le_of_eq ?_) a2
    have e : (Option.isNone ∘ fun t => if r.val.2.getD t false = true then none else some (0 + ∑ u ∈ Finset.Ico 0 (t + 1), r.val.1.getD u 0)) = fun t => decide (r.val.2.getD t false = true) := funext fun t => by
      by_cases g : r.val.2.getD t false = true
      · rw [Function.comp, if_pos g, decide_eq_true g]; rfl
      · rw [Function.comp, if_neg g, decide_eq_false g]; rfl
    rw [List.countP_map, e, ← List.range_eq_range', flagsOf]
    exact Nat.count_eq_card_filter_range (fun t => r.val.2.getD t false = true) L.length
  · obtain ⟨Q, hQ⟩ : ∃ Q, Q = (Nat.log 2 (L.length + 1) + 2) * (a + 2) := ⟨_, rfl⟩
    have q4 : 4 ≤ Q := hQ ▸ Nat.mul_le_mul (show 2 ≤ _ by omega) (show 2 ≤ a + 2 by omega)
    rw [← hQ] at a3
    have e1 : 8 * (a + 2) * (ps.length * (Nat.log 2 (L.length + 1) + 2)) = ps.length * (8 * Q) := by rw [hQ]; ring
    have e2 : ps.length * (4 * Q + 5) ≤ ps.length * (8 * Q) := Nat.mul_le_mul_left _ (by omega)
    omega

/-- **`k` known masks on `b` ordered boxes** cost `b + k log b`, with at most `2 k` flags. -/
theorem masksT_spec (h : ∀ p ∈ ps, p.Good c₀ c₁ a) {L : List Box} (hL : ∀ b ∈ L, b.In (full r₀ r₁ c₀ c₁)) (o : Ordered L) :
    List.Forall₂ (fun b o => ∀ c ∈ o, ∀ x j, b.Has x j → sumOf ps x j = c) L (masksT ps L).val ∧ (masksT ps L).val.countP Option.isNone ≤ 2 * ps.length ∧
      (masksT ps L).cost ≤ 6 * (L.length + 2) + 8 * (a + 2) * (ps.length * (Nat.log 2 (L.length + 1) + 2)) := by
  obtain ⟨⟨v1, v2⟩, v3, v4⟩ := masksT_val h hL o
  refine ⟨List.forall₂_iff_get.2 ⟨v1.symm, fun i hi hi' c hc x j hx => ?_⟩, v3, v4⟩
  simp only [List.get_eq_getElem] at hc hx
  have q0 := List.getElem?_eq_getElem hi'
  by_cases g : ∃ p ∈ ps, p.bad L[i]
  · rw [(v2 i hi).1 g, Option.some_inj] at q0; rw [← q0] at hc; exact absurd hc (by simp)
  · rw [(v2 i hi).2 g, Option.some_inj] at q0; rw [← q0, Option.mem_some_iff] at hc
    rw [← hc]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    have := lab_flat (h p hp) (hL _ (List.getElem_mem hi)) (fun g' => g ⟨p, hp, g'⟩) hx
    by_cases q : p.inn L[i]
    · rw [if_pos q, if_pos (this.2 q)]
    · rw [if_neg q, if_neg fun g' => q (this.1 g')]

theorem self_le_pow (x : ℕ) : x ≤ 2 ^ x := (Nat.lt_two_pow_self).le

/-- `k log b ≤ k g + b` for `k ≤ 2 ^ g`. -/
theorem mul_log_le {k g b : ℕ} (h : k ≤ 2 ^ g) (hb : b ≠ 0) : k * Nat.log 2 b ≤ k * g + b := by
  rcases le_total (Nat.log 2 b) g with h1 | h1
  · exact (Nat.mul_le_mul_left _ h1).trans (Nat.le_add_right _ _)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
    have h2 : 2 ^ (g + d) ≤ b := hd ▸ Nat.pow_log_le_self 2 hb
    have h3 : k * d ≤ 2 ^ (g + d) := by rw [pow_add]; exact Nat.mul_le_mul h (self_le_pow d)
    rw [hd, Nat.mul_add]
    omega

/-- **The screen of `k` known masks**, for lists of any length. -/
theorem maskScreen_good {g : ℕ} (h : ∀ p ∈ ps, p.Good c₀ c₁ a) (hg : ps.length ≤ 2 ^ g) :
    (maskScreen ps).Good (full r₀ r₁ c₀ c₁) (sumOf ps) (8 * (a + 2) + 8) (2 * ps.length) (8 * (a + 2) * (ps.length * (g + 3))) := by
  have price : ∀ b : ℕ, 6 * (b + 2) + 8 * (a + 2) * (ps.length * (Nat.log 2 (b + 1) + 2)) + 2 * (b + 1) ≤ (8 * (a + 2) + 8) * (b + 1) + 8 * (a + 2) * (ps.length * (g + 3)) := fun b => by
    have m := mul_log_le hg (Nat.succ_ne_zero b)
    rw [Nat.succ_eq_add_one] at m
    have e1 : ps.length * (Nat.log 2 (b + 1) + 2) + (ps.length + (b + 1)) ≤ ps.length * (g + 3) + 2 * (b + 1) := by nlinarith
    obtain ⟨M, hM⟩ : ∃ M, M = ps.length * (Nat.log 2 (b + 1) + 2) := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R, R = ps.length * (g + 3) := ⟨_, rfl⟩
    have e2 : M + ps.length ≤ R + (b + 1) := by rw [hM, hR]; nlinarith
    rw [← hM, ← hR]
    by_cases z : ps.length = 0
    · rw [z, zero_mul] at hM; subst hM; nlinarith [Nat.zero_le (a * b), Nat.zero_le (a * R)]
    · have := Nat.mul_le_mul_left (8 * (a + 2)) e2
      have e3 : 8 * (a + 2) * (M + ps.length) = 8 * (a + 2) * M + 8 * (a + 2) * ps.length := by ring
      have e4 : 8 * (a + 2) * (R + (b + 1)) = 8 * (a + 2) * R + 8 * (a + 2) * (b + 1) := by ring
      have e5 : 16 * 1 ≤ 8 * (a + 2) * ps.length := Nat.mul_le_mul (by omega) (Nat.pos_of_ne_zero z)
      rw [add_mul]
      omega
  refine ⟨fun L hL o => ?_, fun L hL o => ?_⟩
  · have hB : ∀ b ∈ L.map (fun x : ℤ × ℤ => (⟨x.1, x.1, x.2, x.2⟩ : Box)), b.In (full r₀ r₁ c₀ c₁) := fun b hb => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
      refine ⟨⟨le_rfl, le_rfl⟩, fun p j hp => ?_⟩
      have e1 : p = x.1 := le_antisymm hp.1.2 hp.1.1
      have e2 : j = x.2 := le_antisymm hp.2.2 hp.2.1
      rw [e1, e2]; exact hL x hx
    have hO : Ordered (L.map fun x : ℤ × ℤ => (⟨x.1, x.1, x.2, x.2⟩ : Box)) := List.pairwise_map.2 o
    obtain ⟨⟨v1, v2⟩, -, v4⟩ := masksT_val h hB hO
    have s := (masksT_spec h hB hO).1
    have ll : (L.map fun x : ℤ × ℤ => (⟨x.1, x.1, x.2, x.2⟩ : Box)).length = L.length := List.length_map _
    rw [ll] at v1 v4
    simp only [maskScreen, val_bind, val_mapL, cost_bind, cost_mapL]
    refine ⟨List.ext_getElem (by rw [List.length_map, List.length_map, v1]) fun i h1 h2 => ?_, ?_⟩
    · have hi : i < L.length := by rwa [List.length_map] at h2
      have hi' : i < (L.map fun x : ℤ × ℤ => (⟨x.1, x.1, x.2, x.2⟩ : Box)).length := ll.symm ▸ hi
      have h1' : i < (masksT ps (L.map fun x : ℤ × ℤ => (⟨x.1, x.1, x.2, x.2⟩ : Box))).val.length := v1.symm ▸ hi
      have nb : ¬ ∃ p ∈ ps, p.bad (L.map fun x : ℤ × ℤ => (⟨x.1, x.1, x.2, x.2⟩ : Box))[i] := fun ⟨p, _, hp⟩ => hp (by simp)
      have w := (v2 i hi').2 nb
      rw [List.getElem?_eq_getElem h1', Option.some_inj] at w
      have := (List.forall₂_iff_get.1 s).2 i hi' h1' _ (by rw [List.get_eq_getElem, w]; rfl) L[i].1 L[i].2 (by simp [Box.Has])
      rw [List.getElem_map, List.getElem_map, w, this]; rfl
    · have := price L.length; omega
  · obtain ⟨s1, s2, s3⟩ := masksT_spec h hL o
    refine ⟨s1, s2, ?_⟩
    have := price L.length
    simp only [maskScreen]
    omega

/-- The sum of `k` known masks is a sum of `k` signed masks. -/
theorem sumOf_masks : ∀ {ps : List Patch}, (∀ p ∈ ps, p.Good c₀ c₁ a) → Masks (full r₀ r₁ c₀ c₁) ps.length (sumOf ps)
  | [], _ => Masks.zero fun _ _ _ => rfl
  | p :: ps, h => by
    have hp := h p List.mem_cons_self
    refine Masks.step (sumOf_masks fun q hq => h q (List.mem_cons_of_mem _ hq)) ⟨fun x j => (full r₀ r₁ c₀ c₁).Feas x j ∧ p.Mask x j, ?_⟩
    have box : BelowHalf.Meet.Boxed fun x j => (full r₀ r₁ c₀ c₁).Feas x j ∧ p.Mask x j := by
      rintro x x' j j' y k ⟨f1, m1⟩ ⟨f2, m2⟩ h1 h2 h3 h4
      have f : (full r₀ r₁ c₀ c₁).Feas y k := ⟨⟨f1.1.1.trans h1, lt_of_le_of_lt h2 f2.1.2⟩, le_trans f1.2.1 h3, lt_of_le_of_lt h4 f2.2.2⟩
      have g1 : c₀ ≤ j := f1.2.1
      have g2 : j' ≤ c₁ := by have := f2.2.2; simp only [full] at this; omega
      exact ⟨f, ((hp.lo j k g1 h3 (h4.trans g2)).trans m1.1).trans h1, (h2.trans m2.2).trans (hp.hi k j' (g1.trans h3) h4 g2)⟩
    have e : ∀ x j, sumOf (p :: ps) x j = (if (p.lo j).val ≤ x ∧ x ≤ (p.hi j).val then BelowHalf.Dual.sign p.up else 0) + sumOf ps x j := fun x j => by simp only [sumOf, List.map_cons, List.sum_cons]
    have e1 : ∀ x j, p.Mask x j → sumOf (p :: ps) x j = BelowHalf.Dual.sign p.up + sumOf ps x j := fun x j g => (e x j).trans (by rw [if_pos (show (p.lo j).val ≤ x ∧ x ≤ (p.hi j).val from g)])
    have e0 : ∀ x j, ¬ p.Mask x j → sumOf (p :: ps) x j = sumOf ps x j := fun x j g => (e x j).trans (by rw [if_neg (show ¬ ((p.lo j).val ≤ x ∧ x ≤ (p.hi j).val) from g), zero_add])
    cases hu : p.up
    · refine Or.inr ⟨fun x j g => g.1, box, fun x j g => ?_, fun x j f g => (e0 x j fun g' => g ⟨f, g'⟩).symm⟩
      rw [e1 x j g.2, hu]; simp [BelowHalf.Dual.sign]
    · refine Or.inl ⟨fun x j g => g.1, box, fun x j g => ?_, fun x j f g => e0 x j fun g' => g ⟨f, g'⟩⟩
      rw [e1 x j g.2, hu, add_comm]; simp [BelowHalf.Dual.sign]

/-- "A known added or removed rectangle", and a stripe. -/
theorem patchOf_good (up : Bool) {u v c d : ℤ} (huv : u ≤ v + 1) (hcd : c ≤ d + 1) (c₀ c₁ : ℤ) : (patchOf up u v c d).Good c₀ c₁ 1 ∧ ∀ x j, (patchOf up u v c d).Mask x j ↔ (u ≤ x ∧ x ≤ v) ∧ c ≤ j ∧ j ≤ d := by
  refine ⟨⟨fun j k _ h _ => ?_, fun j k _ h _ => ?_, fun j _ _ => ?_, fun j _ _ => ⟨le_rfl, le_rfl⟩⟩, fun x j => ?_⟩ <;> simp only [patchOf, Patch.Mask] <;> split_ifs <;> omega

end RangeLIS.Curve
