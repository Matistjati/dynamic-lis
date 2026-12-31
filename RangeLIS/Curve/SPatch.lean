import RangeLIS.Curve.SPatchDefs
import RangeLIS.Curve.SBis

/-!
# S4, first paragraph: known masks

**Paper:** `lem:flags`, `lem:term-tests`.

"These three labels are nondecreasing along ordered points and certify constancy if both diagonal labels agree."  `Patch.lab`: the label of a point; `lab_mono`, `lab_flat`.
"By bisection mark at most two boxes with unequal labels and apply the signed unit on the sublist with both labels inside."  `patchT_spec`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)
open Steps

/-- Below (`0`), in (`1`) or above (`2`) the sites of the column. -/
def Patch.lab (p : Patch) (x j : ℤ) : ℕ := if x < (p.lo j).val then 0 else if x ≤ (p.hi j).val then 1 else 2

/-- The labels of the two corners. -/
def Patch.bad (p : Patch) (b : Box) : Prop := p.lab b.r₁ b.c₁ ≠ p.lab b.r₂ b.c₂

def Patch.inn (p : Patch) (b : Box) : Prop := p.lab b.r₁ b.c₁ = 1 ∧ p.lab b.r₂ b.c₂ = 1

variable {p : Patch} {r₀ r₁ c₀ c₁ : ℤ} {a : ℕ}

theorem lab_one {x j : ℤ} : p.lab x j = 1 ↔ (p.lo j).val ≤ x ∧ x ≤ (p.hi j).val := by
  unfold Patch.lab; split_ifs <;> simp <;> omega

theorem lab_pos {x j : ℤ} : 1 ≤ p.lab x j ↔ (p.lo j).val ≤ x := by
  unfold Patch.lab; split_ifs <;> simp <;> omega

theorem lab_two (h : p.Good c₀ c₁ a) {x j : ℤ} (h0 : c₀ ≤ j) (h1 : j ≤ c₁) : 2 ≤ p.lab x j ↔ (p.hi j).val < x := by
  have := h.near j h0 h1
  unfold Patch.lab; split_ifs <;> simp <;> omega

theorem lab_le {x j : ℤ} : p.lab x j ≤ 2 := by unfold Patch.lab; split_ifs <;> omega

/-- "These three labels are nondecreasing along ordered points." -/
theorem lab_mono (h : p.Good c₀ c₁ a) {x y j k : ℤ} (h0 : c₀ ≤ j) (h1 : k ≤ c₁) (hx : x ≤ y) (hj : j ≤ k) : p.lab x j ≤ p.lab y k := by
  have a1 := h.lo j k h0 hj h1
  have a2 := h.hi j k h0 hj h1
  have a3 := h.near k (h0.trans hj) h1
  unfold Patch.lab; split_ifs <;> omega

theorem corners_in {b : Box} (hb : b.In (full r₀ r₁ c₀ c₁)) : c₀ ≤ b.c₁ ∧ b.c₂ ≤ c₁ := by
  have h1 := hb.2 b.r₁ b.c₁ ⟨⟨le_rfl, hb.1.1⟩, le_rfl, hb.1.2⟩
  have h2 := hb.2 b.r₁ b.c₂ ⟨⟨le_rfl, hb.1.1⟩, hb.1.2, le_rfl⟩
  exact ⟨h1.2.1, by have := h2.2.2; simp only [full] at this; omega⟩

/-- "… certify constancy if both diagonal labels agree." -/
theorem lab_flat (h : p.Good c₀ c₁ a) {b : Box} (hb : b.In (full r₀ r₁ c₀ c₁)) (e : ¬ p.bad b) {x j : ℤ} (hx : b.Has x j) : ((p.lo j).val ≤ x ∧ x ≤ (p.hi j).val) ↔ p.inn b := by
  obtain ⟨h0, h1⟩ := corners_in hb
  have m1 := lab_mono h h0 (hx.2.2.trans h1) hx.1.1 hx.2.1
  have m2 := lab_mono h (h0.trans hx.2.1) h1 hx.1.2 hx.2.2
  rw [← lab_one]
  unfold Patch.bad at e
  unfold Patch.inn
  omega

/-! ### The four places -/

theorem getD_set {β : Type} (X : Array β) (i t : ℕ) (v d : β) (hi : i < X.size) : (X.setIfInBounds i v).getD t d = if t = i then v else X.getD t d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : t = i
  · subst h; simp [hi]
  · rw [if_neg (Ne.symm h), if_neg h]

/-- "Accumulate constants … lazily": one write changes all sums from its place on. -/
theorem sum_set (X : Array ℤ) (i t : ℕ) (e : ℤ) (hi : i < X.size) : ∑ u ∈ Finset.range (t + 1), (X.setIfInBounds i (X.getD i 0 + e)).getD u 0 = (∑ u ∈ Finset.range (t + 1), X.getD u 0) + if i ≤ t then e else 0 := by
  have : ∀ u, (X.setIfInBounds i (X.getD i 0 + e)).getD u 0 = X.getD u 0 + if u = i then e else 0 := fun u => by
    rw [getD_set _ _ _ _ _ hi]; by_cases h : u = i <;> simp [h]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]

/-- The flags of an array. -/
def flagsOf (Z : Array Bool) (n : ℕ) : Finset ℕ := (Finset.range n).filter fun i => Z.getD i false = true

theorem flags_set (Z : Array Bool) (i n : ℕ) (hi : i < Z.size) : (flagsOf (Z.setIfInBounds i true) n).card ≤ (flagsOf Z n).card + 1 := by
  refine (Finset.card_le_card (t := insert i (flagsOf Z n)) fun t ht => ?_).trans (Finset.card_insert_le _ _)
  simp only [flagsOf, Finset.mem_filter, Finset.mem_range, getD_set _ _ _ _ _ hi, Finset.mem_insert] at ht ⊢
  by_cases h : t = i
  · exact Or.inl h
  · rw [if_neg h] at ht; exact Or.inr ht

/-- One bisection for a corner. -/
theorem label_bis (h : p.Good c₀ c₁ a) {L : List Box} (hL : ∀ b ∈ L, b.In (full r₀ r₁ c₀ c₁)) (o : Ordered L) (top : Bool) (corner : Box → ℤ × ℤ) (hc : corner = (fun b => (b.r₁, b.c₁)) ∨ corner = fun b => (b.r₂, b.c₂)) :
    let i := bisT (labelT p top corner L.toArray) (L.length + 1) 0 L.length
    i.val ≤ L.length ∧ (∀ (k : ℕ) (hk : k < L.length), (cond top 2 1 ≤ p.lab (corner L[k]).1 (corner L[k]).2 ↔ i.val ≤ k)) ∧ i.cost ≤ (Nat.log 2 (L.length + 1) + 2) * (a + 2) := by
  have inn : ∀ (k : ℕ) (hk : k < L.length), c₀ ≤ (corner L[k]).2 ∧ (corner L[k]).2 ≤ c₁ := fun k hk => by
    have h1 := corners_in (hL _ (List.getElem_mem hk)); have h2 := (hL _ (List.getElem_mem hk)).1
    rcases hc with rfl | rfl
    · exact ⟨h1.1, h2.2.trans h1.2⟩
    · exact ⟨h1.1.trans h2.2, h1.2⟩
  have val : ∀ (k : ℕ) (hk : k < L.length), ((labelT p top corner L.toArray k).val = true ↔ cond top 2 1 ≤ p.lab (corner L[k]).1 (corner L[k]).2) ∧ (labelT p top corner L.toArray k).cost ≤ a + 1 := fun k hk => by
    have g : L.toArray[k]? = some L[k] := by rw [List.getElem?_toArray, List.getElem?_eq_getElem hk]
    obtain ⟨i1, i2⟩ := inn k hk
    have hcost := h.cost _ i1 i2
    simp only [labelT, val_bind, cost_bind, cost_tick, g]
    cases top
    · simp only [Bool.false_eq_true, if_false, val_bind, val_pure, cost_bind, cost_pure, decide_eq_true_eq, cond_false, lab_pos]
      exact ⟨trivial, by omega⟩
    · simp only [if_true, val_bind, val_pure, cost_bind, cost_pure, decide_eq_true_eq, cond_true, lab_two h i1 i2]
      exact ⟨trivial, by omega⟩
  obtain ⟨b1, b2, b3⟩ := bis_all (p := labelT p top corner L.toArray) (c := a + 1) (n := L.length) (fun i j hij hj hi => by
    rw [(val i (by omega)).1] at hi
    rw [(val j hj).1]
    rcases hij.eq_or_lt with rfl | hij
    · exact hi
    · have o' := List.pairwise_iff_getElem.1 o i j (by omega) hj hij
      have n1 := (hL _ (List.getElem_mem (show i < L.length by omega))).1
      have n2 := (hL _ (List.getElem_mem hj)).1
      refine hi.trans (lab_mono h (inn i (by omega)).1 (inn j hj).2 ?_ ?_)
      · rcases hc with rfl | rfl <;> dsimp only <;> omega
      · rcases hc with rfl | rfl <;> dsimp only <;> omega) fun i hi => (val i hi).2
  exact ⟨b1, fun k hk => by rw [← (val k hk).1]; exact b2 k hk, b3⟩

/-- **One mask**: two writes for the sums and at most two flags. -/
theorem patchT_spec (h : p.Good c₀ c₁ a) {L : List Box} (hL : ∀ b ∈ L, b.In (full r₀ r₁ c₀ c₁)) (o : Ordered L) {X : Array ℤ} {Z : Array Bool} (hX : X.size = L.length + 1) (hZ : Z.size = L.length + 1) :
    let r := patchT L.toArray p X Z
    (r.val.1.size = L.length + 1 ∧ r.val.2.size = L.length + 1) ∧
      (∀ (i : ℕ) (hi : i < L.length), (p.inn L[i] → ∑ u ∈ Finset.range (i + 1), r.val.1.getD u 0 = (∑ u ∈ Finset.range (i + 1), X.getD u 0) + BelowHalf.Dual.sign p.up) ∧
        (¬ p.inn L[i] → ∑ u ∈ Finset.range (i + 1), r.val.1.getD u 0 = ∑ u ∈ Finset.range (i + 1), X.getD u 0) ∧ (r.val.2.getD i false = true ↔ Z.getD i false = true ∨ p.bad L[i])) ∧
      (flagsOf r.val.2 L.length).card ≤ (flagsOf Z L.length).card + 2 ∧ r.cost ≤ 4 * ((Nat.log 2 (L.length + 1) + 2) * (a + 2)) + 4 := by
  have A := label_bis h hL o false (fun b => (b.r₁, b.c₁)) (Or.inl rfl)
  have B := label_bis h hL o false (fun b => (b.r₂, b.c₂)) (Or.inr rfl)
  have C := label_bis h hL o true (fun b => (b.r₁, b.c₁)) (Or.inl rfl)
  have D := label_bis h hL o true (fun b => (b.r₂, b.c₂)) (Or.inr rfl)
  simp only [patchT, List.size_toArray, val_bind, cost_bind]
  generalize bisT (labelT p false (fun b => (b.r₁, b.c₁)) L.toArray) (L.length + 1) 0 L.length = i₁ at A ⊢
  generalize bisT (labelT p false (fun b => (b.r₂, b.c₂)) L.toArray) (L.length + 1) 0 L.length = j₁ at B ⊢
  generalize bisT (labelT p true (fun b => (b.r₁, b.c₁)) L.toArray) (L.length + 1) 0 L.length = i₂ at C ⊢
  generalize bisT (labelT p true (fun b => (b.r₂, b.c₂)) L.toArray) (L.length + 1) 0 L.length = j₂ at D ⊢
  obtain ⟨i₁, u₁⟩ := i₁; obtain ⟨j₁, w₁⟩ := j₁; obtain ⟨i₂, u₂⟩ := i₂; obtain ⟨j₂, w₂⟩ := j₂
  simp only [cond_false, cond_true] at A B C D ⊢
  obtain ⟨a1, a2, a3⟩ := A; obtain ⟨b1, b2, b3⟩ := B; obtain ⟨c1, c2, c3⟩ := C; obtain ⟨d1, d2, d3⟩ := D
  -- the labels of one box, and of two boxes
  have own : ∀ (k : ℕ) (hk : k < L.length), p.lab L[k].r₁ L[k].c₁ ≤ p.lab L[k].r₂ L[k].c₂ ∧ p.lab L[k].r₂ L[k].c₂ ≤ 2 := fun k hk => by
    have hb := hL _ (List.getElem_mem hk)
    exact ⟨lab_mono h (corners_in hb).1 (corners_in hb).2 hb.1.1 hb.1.2, lab_le⟩
  have two : ∀ (k : ℕ) (hk : k + 1 < L.length), p.lab L[k].r₂ L[k].c₂ ≤ p.lab L[k + 1].r₁ L[k + 1].c₁ := fun k hk => by
    have o' := List.pairwise_iff_getElem.1 o k (k + 1) (by omega) hk (by omega)
    have h1 := hL _ (List.getElem_mem (show k < L.length by omega)); have h2 := hL _ (List.getElem_mem hk)
    exact lab_mono h ((corners_in h1).1.trans h1.1.2) (h2.1.2.trans (corners_in h2).2) o'.1 o'.2
  have s1 : i₁ ≤ j₁ + 1 := by
    by_contra hh
    have g1 := (b2 j₁ (by omega)).2 le_rfl
    have g2 := two j₁ (by omega)
    have := (a2 (j₁ + 1) (by omega)).1 (g1.trans g2)
    omega
  have s2 : i₂ ≤ j₂ + 1 := by
    by_contra hh
    have g1 := (d2 j₂ (by omega)).2 le_rfl
    have g2 := two j₂ (by omega)
    have := (c2 (j₂ + 1) (by omega)).1 (g1.trans g2)
    omega
  have inn : ∀ (k : ℕ) (hk : k < L.length), p.inn L[k] ↔ i₁ ≤ k ∧ k < j₂ := fun k hk => by
    have := own k hk; have := a2 k hk; have := d2 k hk
    unfold Patch.inn; omega
  have bad : ∀ (k : ℕ) (hk : k < L.length), p.bad L[k] ↔ (j₁ < i₁ ∧ k = j₁) ∨ (j₂ < i₂ ∧ k = j₂) := fun k hk => by
    have := own k hk; have := a2 k hk; have := b2 k hk; have := c2 k hk; have := d2 k hk
    unfold Patch.bad; omega
  clear a2 b2 c2 d2 own two
  have hcost : ∀ {β : Type} (P : Prop) [Decidable P] (X : Array β) (i : ℕ) (v : β), (if P then writeA X i v else pure X).cost ≤ 1 ∧ (if P then writeA X i v else pure X).val = if P then X.setIfInBounds i v else X := fun P _ X i v => by by_cases h : P <;> simp [h]
  have ec : ∀ x : ℕ, 4 * (x * (a + 2)) = x * (a + 2) + x * (a + 2) + x * (a + 2) + x * (a + 2) := fun x => by ring
  have hx1 := hcost (i₁ < j₂) X i₁ (X.getD i₁ 0 + BelowHalf.Dual.sign p.up)
  rw [hx1.2]
  generalize (if i₁ < j₂ then writeA X i₁ (X.getD i₁ 0 + BelowHalf.Dual.sign p.up) else pure X).cost = k1 at hx1 ⊢
  obtain ⟨X₁, hX₁⟩ : ∃ X₁, X₁ = if i₁ < j₂ then X.setIfInBounds i₁ (X.getD i₁ 0 + BelowHalf.Dual.sign p.up) else X := ⟨_, rfl⟩
  rw [← hX₁]
  have hx2 := hcost (i₁ < j₂) X₁ j₂ (X₁.getD j₂ 0 - BelowHalf.Dual.sign p.up)
  have hz1 := hcost (j₁ < i₁) Z j₁ true
  rw [hx2.2, hz1.2]
  obtain ⟨Z₁, hZ₁⟩ : ∃ Z₁, Z₁ = if j₁ < i₁ then Z.setIfInBounds j₁ true else Z := ⟨_, rfl⟩
  rw [← hZ₁]
  have hz2 := hcost (j₂ < i₂) Z₁ j₂ true
  rw [hz2.2]
  have sX : X₁.size = L.length + 1 := by rw [hX₁]; split_ifs <;> simp [hX]
  have sZ : Z₁.size = L.length + 1 := by rw [hZ₁]; split_ifs <;> simp [hZ]
  refine ⟨⟨by dsimp only [val_pure]; split_ifs <;> simp [sX], by dsimp only [val_pure]; split_ifs <;> simp [sZ]⟩, fun i hi => ?_, ?_, ?_⟩
  · dsimp only [val_pure]
    have q : ∑ u ∈ Finset.range (i + 1), (if i₁ < j₂ then X₁.setIfInBounds j₂ (X₁.getD j₂ 0 - BelowHalf.Dual.sign p.up) else X₁).getD u 0 = (∑ u ∈ Finset.range (i + 1), X.getD u 0) + if i₁ ≤ i ∧ i < j₂ then BelowHalf.Dual.sign p.up else 0 := by
      by_cases g : i₁ < j₂
      · rw [if_pos g, sub_eq_add_neg, sum_set _ _ _ _ (by omega), hX₁, if_pos g, sum_set _ _ _ _ (by omega)]
        split_ifs <;> omega
      · rw [if_neg g, hX₁, if_neg g, if_neg (by omega), add_zero]
    rw [q, inn i hi, bad i hi]
    refine ⟨fun g => by rw [if_pos g], fun g => by rw [if_neg g, add_zero], ?_⟩
    have z : ∀ (Z : Array Bool) (j k : ℕ), Z.size = L.length + 1 → j ≤ L.length → ((if j < k then Z.setIfInBounds j true else Z).getD i false = true ↔ Z.getD i false = true ∨ (j < k ∧ i = j)) := fun Z j k hs hj => by
      by_cases g : j < k
      · rw [if_pos g, getD_set _ _ _ _ _ (by omega)]; by_cases e : i = j <;> simp [e, g]
      · simp [g]
    rw [z Z₁ j₂ i₂ sZ d1, hZ₁, z Z j₁ i₁ hZ b1, or_assoc]
  · dsimp only [val_pure]
    have z : ∀ (Z : Array Bool) (j k : ℕ), Z.size = L.length + 1 → j ≤ L.length → (flagsOf (if j < k then Z.setIfInBounds j true else Z) L.length).card ≤ (flagsOf Z L.length).card + 1 := fun Z j k hs hj => by
      by_cases g : j < k
      · rw [if_pos g]; exact flags_set _ _ _ (by omega)
      · rw [if_neg g]; omega
    have z1 := z Z₁ j₂ i₂ sZ d1
    have z2 := z Z j₁ i₁ hZ b1
    rw [← hZ₁] at z2
    omega
  · rw [ec]
    have := hx1.1; have := hx2.1; have := hz1.1; have := hz2.1
    simp only [cost_pure]
    omega

end RangeLIS.Curve
