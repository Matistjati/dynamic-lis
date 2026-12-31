import RangeLIS.Curve.KBirthList

/-!
# D4, the birth of a high cell: the division D3 of one flank

**Paper:** `lem:high-step`, `lem:division`.

"partition its slots at birth into consecutive ranges with at most `⌊S² max(1, y/A)/4⌋` initial points … extending over gaps".

* `cuts_spec`: the ends of the ranges are strictly increasing cuts from the first range to the end of the slab, also if the last range is full; at most `1 + 8 A` of them and at most one more than there are points.
* `names_spec`: `a k`, the first source at or before the cut `k`, by bisection; a cut before all sources gets `n₁ + 1`.  Together: the hypotheses of `Pass.layerGood`.
* `Split.part`: the points between two cuts are at most `cap`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point)
open RangeLIS.Curve.Pass (top west tableT)
open RangeLIS.Curve.Rates (Range Row divideT cap)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (first)
open DynLIS.CubeBlock.K5 (first_does)

theorem tableT_val {α : Type} (x : α) (L : List α) (k : ℕ) : (tableT x L).val k = L.getD k x := by
  simp [tableT, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem tableT_cost {α : Type} (x : α) (L : List α) : (tableT x L).cost = L.length + 1 := by simp [tableT]

/-! ### The ranges -/

/-- No range behind the first one is empty. -/
theorem cutT_full (c : ℕ) (b : ℤ) : ∀ (k : ℕ) (L : List Point), ∀ g ∈ (Rates.cutT c b k L).val.2.2, g.pts ≠ []
  | _, [] => by simp [Rates.cutT]
  | _, [q] => by simp [Rates.cutT]
  | k, q :: q' :: L => by
    have h1 := cutT_full c b (k + 1) (q' :: L)
    have h2 := cutT_full c b 0 (q' :: L)
    have h3 := Rates.cutT_spec.cutT_nonempty c b 0 q' L
    intro g hg
    rw [Rates.cutT] at hg
    by_cases h : k + 1 < c
    · simp only [h, ite_true, val_bind, val_pure] at hg; exact h1 g hg
    · simp only [h, ite_false, val_bind, val_pure, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact h3
      · exact h2 g hg

theorem row_get {a b : ℤ} {R : List Range} (h : Row a b R) : 0 < R.length ∧ ∀ (k : ℕ) (hk : k < R.length), R[k].a = west a (fun k => (R.map Range.b).getD k b) k ∧ R[k].b = (R.map Range.b).getD k b ∧ (k + 1 = R.length → R[k].b = b) := by
  induction h with
  | one l h => exact ⟨Nat.one_pos, fun k hk => by obtain rfl : k = 0 := Nat.lt_one_iff.1 hk; exact ⟨rfl, rfl, fun _ => rfl⟩⟩
  | @cons a c b l R h _ ih =>
    refine ⟨Nat.succ_pos _, fun k hk => ?_⟩
    cases k with
    | zero => exact ⟨rfl, rfl, fun e => by have := ih.1; simp only [List.length_cons] at e; omega⟩
    | succ k =>
      obtain ⟨i1, i2, i3⟩ := ih.2 k (by simpa using hk)
      refine ⟨?_, by simpa using i2, fun e => by simpa using i3 (by simpa using e)⟩
      simp only [List.getElem_cons_succ, i1]
      cases k <;> simp [west]

/-- **The cuts of D3**: the ends of `g + 1` ranges. -/
structure Split (Z : List Point) (a b : ℤ) (M A : ℕ) (g : ℕ) (cut : ℕ → ℤ) : Prop where
  first : a ≤ cut 0
  last : cut g = b
  strict : ∀ k < g, cut k < cut (k + 1)
  few : g ≤ 8 * A ∧ g ≤ Z.length
  part : ∀ k ≤ g, (Z.filter fun c => decide (west a cut k < c.1 ∧ c.1 ≤ cut k)).length ≤ M

theorem cuts_spec {S A p : ℕ} {a b : ℤ} {Z : List Point} (hA : 1 ≤ A) (hS : 2 ≤ S) (hab : a ≤ b) (hZ : Rates.Sorted a b Z) (hp : Z.length ≤ p) : let R := (divideT S A p a b Z).val
    0 < R.length ∧ Split Z a b (cap S A p) A (R.length - 1) fun k => (R.map Range.b).getD k b := by
  intro R
  have h0 := Rates.divide_spec (p := p) hA hS hab hZ
  have n1 := (Rates.divide_number (p := p) hA hS hab hZ hp).2
  have hc := Rates.one_le_cap (p := p) hA hS
  have full : ∀ (k : ℕ) (hk : k + 1 < R.length), R[k + 1].pts ≠ [] := fun k hk =>
    cutT_full (cap S A p) b 0 Z _ (List.getElem_mem (l := (Rates.cutT (cap S A p) b 0 Z).val.2.2) (by simpa [R, divideT] using hk))
  change Row a b R ∧ R.flatMap Range.pts = Z ∧ (∀ g ∈ R, g.pts.length ≤ cap S A p ∧ Rates.Sorted g.a g.b g.pts) ∧ (R.length - 1) * cap S A p ≤ Z.length at h0
  change R.length ≤ 1 + 8 * A at n1
  clear_value R
  obtain ⟨h1, h2, h3, h4⟩ := h0
  obtain ⟨r0, rg⟩ := row_get h1
  have pts := (Rates.range_points h1 fun g hg => (h3 g hg).2).2
  have tail : ∀ (k : ℕ) (hk : k + 1 < R.length), R[k + 1].a < R[k + 1].b := fun k hk => by
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (full k hk)
    have := (h3 _ (List.getElem_mem hk)).2.mem c hc
    exact this.1.trans_le this.2
  refine ⟨r0, ?_, ?_, fun k hk => ?_, ⟨?_, ?_⟩, fun k hk => ?_⟩
  · obtain ⟨g1, g2, -⟩ := rg 0 r0
    have := (h3 _ (List.getElem_mem r0)).2
    rw [← g2]
    cases h1 with
    | one _ h => exact h
    | cons _ h _ => exact h.le
  · obtain ⟨-, g2, g3⟩ := rg (R.length - 1) (Nat.sub_lt r0 Nat.one_pos)
    rw [← g2]; exact g3 (Nat.sub_add_cancel r0)
  · obtain ⟨g1, g2, -⟩ := rg (k + 1) (by omega)
    have := tail k (by omega)
    rw [g1, g2] at this; exact this
  · omega
  · exact (Nat.le_mul_of_pos_right _ hc).trans h4
  · obtain ⟨g1, g2, -⟩ := rg k (by omega)
    have m := List.getElem_mem (l := R) (n := k) (by omega)
    have e := (pts _ m).2
    rw [h2, g1, g2] at e
    unfold Rates.inside at e
    rw [e]; exact (h3 _ m).1

/-! ### The first source of each cut -/

variable {slot : ℤ → Steps ℤ} {sl : ℤ → ℤ} {n₀ n₁ : ℤ} {n : ℕ}

theorem first_name (hq : ∀ i, n₀ ≤ i → i ≤ n₁ → (slot i).val = sl i ∧ (slot i).cost ≤ 1) (hd : ∀ i i', n₀ ≤ i → i ≤ i' → i' ≤ n₁ → sl i' ≤ sl i) (h : n₀ ≤ n₁) (hn : n₁ - n₀ ≤ n) (c : ℤ) :
    let r := first n₀ n₁ fun i => do let s ← slot i; return decide (s ≤ c)
    ((n₀ ≤ r.val ∧ r.val ≤ n₁ + 1) ∧ ∀ i, n₀ ≤ i → i ≤ n₁ → (r.val ≤ i ↔ sl i ≤ c)) ∧ r.cost ≤ 2 * lg n + 1 := by
  obtain ⟨⟨a1, a2, a3⟩, a4⟩ := first_does (p := fun i => do let s ← slot i; return decide (s ≤ c)) (κ := 1) (N := n) (G := fun i => sl i ≤ c) hn (by omega)
    (fun i h1 h2 => ⟨by simp only [val_bind, val_pure, (hq i h1 h2).1, decide_eq_true_eq], by simp only [cost_bind, cost_pure]; exact (hq i h1 h2).2⟩) fun i j h1 h2 h3 h4 => (hd i j h1 h2 h3).trans h4
  exact ⟨⟨⟨a1, a2⟩, a3⟩, by omega⟩

/-- **The names at the cuts**: all that `layerGood` asks for. -/
theorem names_spec {Z : List Point} {a b : ℤ} {M A g : ℕ} {cut : ℕ → ℤ} (H : Split Z a b M A g cut) (hq : ∀ i, n₀ ≤ i → i ≤ n₁ → (slot i).val = sl i ∧ (slot i).cost ≤ 1) (hd : ∀ i i', n₀ ≤ i → i ≤ i' → i' ≤ n₁ → sl i' ≤ sl i)
    (h : n₀ ≤ n₁) (hs : ∀ i, n₀ ≤ i → i ≤ n₁ → a ≤ sl i ∧ sl i ≤ b) (hn : n₁ - n₀ ≤ n) {f : ℕ → ℤ} (hf : ∀ k ≤ g, f k = (first n₀ n₁ fun i => do let s ← slot i; return decide (s ≤ cut k)).val) :
    (f g = n₀ ∧ f 0 ≤ n₁ + 1) ∧ (∀ k < g, cut k < cut (k + 1) ∧ f (k + 1) ≤ f k) ∧ (∀ k ≤ g, ∀ i, f k ≤ i → i ≤ top n₁ f k → west a cut k ≤ sl i ∧ sl i ≤ cut k) ∧ ∀ k ≤ g, top n₁ f k - f k + 1 ≤ n₁ - n₀ + 1 := by
  have F : ∀ k ≤ g, (n₀ ≤ f k ∧ f k ≤ n₁ + 1) ∧ ∀ i, n₀ ≤ i → i ≤ n₁ → (f k ≤ i ↔ sl i ≤ cut k) := fun k hk => by rw [hf k hk]; exact (first_name hq hd h hn (cut k)).1
  have dn : ∀ k < g, f (k + 1) ≤ f k := fun k hk => by
    obtain ⟨⟨a1, a2⟩, a3⟩ := F k hk.le
    obtain ⟨⟨b1, b2⟩, b3⟩ := F (k + 1) hk
    rcases le_or_gt (f k) n₁ with c | c
    · exact (b3 _ a1 c).2 (((a3 _ a1 c).1 le_rfl).trans (H.strict k hk).le)
    · omega
  have tp : ∀ k ≤ g, top n₁ f k ≤ n₁ := fun k hk => Pass.top_le dn (F 0 (Nat.zero_le g)).1.2 hk
  refine ⟨⟨le_antisymm (((F g le_rfl).2 n₀ le_rfl h).2 (by rw [H.last]; exact (hs n₀ le_rfl h).2)) (F g le_rfl).1.1, (F 0 (Nat.zero_le g)).1.2⟩, fun k hk => ⟨H.strict k hk, dn k hk⟩, fun k hk i i1 i2 => ?_, fun k hk => ?_⟩
  · have j1 := (F k hk).1.1.trans i1
    have j2 := i2.trans (tp k hk)
    refine ⟨?_, ((F k hk).2 i j1 j2).1 i1⟩
    cases k with
    | zero => exact (hs i j1 j2).1
    | succ k =>
      have i2 : i ≤ f k - 1 := i2
      by_contra q
      have := ((F k (by omega)).2 i j1 j2).2 (not_le.1 q).le
      omega
  · have := tp k hk; have := (F k hk).1.1; omega

end RangeLIS.Curve.Ind.Tall
