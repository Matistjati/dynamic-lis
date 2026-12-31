import RangeLIS.Curve.TCross

/-!
# T1, a crossing with a direct oracle: `crossGood`, `crossSelGood`

**Paper:** `lem:static-index`.

* **`crossGood`**: "Compute the mixed differences from the `O(V)` steps of the initial row in `j` and the `O(V)` differences of consecutive physical rows just located."
* **`crossSelGood`**: "For the shared selector use paper 2, shared, with the retained sites": `selGood` with the runs just found; "Every step between these representatives has total variation at most one".
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape Rising)
open RangeLIS.BelowHalf.Store (Splits runs findGood)
open RangeLIS.BelowHalf.Sel (Frame Names NameReads Right Family Src Osc selGood)
open RangeLIS.BelowHalf.Ord (PMat)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

theorem crossT_eq (read : Entry) (x₀ x₁ z₀ z₁ : ℤ) : let R := runs (read x₀) z₁ z₀; let C := runs (fun x => read x z₀) x₁ x₀; let xs := (C.val.map Prod.fst).tail; let D := dropsT read x₁ z₁ (fun _ => z₀) xs
    (crossT read x₀ x₁ z₀ z₁).val = (xs, (stripsT x₀ x₁ R.val).val ++ D.val) ∧ (crossT read x₀ x₁ z₀ z₁).cost = R.cost + 2 * (R.val.length + 1) + C.cost + (C.val.length + 1) + 1 + D.cost := by
  refine ⟨rfl, ?_⟩
  simp only [crossT, stripsT, cost_bind, val_bind, val_mapL, cost_mapL, cost_appendL, List.length_map, cost_pure, cost_tick]
  ring

/-- What the two enumerations find. -/
theorem Crossing.lists {T : Mat} {x₀ x₁ z₀ z₁ : ℤ} {V n κ : ℕ} {read : Entry} {P₁ : Price} (h₁ : RangeLIS.BelowHalf.Store.FindGood P₁) (h : Crossing T x₀ x₁ z₀ z₁ V) (hx : x₁ - x₀ ≤ n) (hz : z₁ - z₀ ≤ n)
    (hr : read.Reads (full x₀ x₁ z₀ z₁) T κ) : let R := runs (read x₀) z₁ z₀; let C := runs (fun x => read x z₀) x₁ x₀; let xs := (C.val.map Prod.fst).tail
    (Splits (T x₀) z₁ z₀ R.val ∧ R.val.length ≤ V + 1 ∧ R.cost ≤ P₁.unit n κ * (V + 1 + 1)) ∧ (C.val.length ≤ V + 1 ∧ C.cost ≤ P₁.unit n κ * (V + 1 + 1)) ∧
      xs.length ≤ V ∧ xs.Pairwise (· < ·) ∧ ∀ x, x ∈ xs ↔ (x₀ < x ∧ x ≤ x₁) ∧ T x z₀ ≠ T (x - 1) z₀ := by
  intro R C xs
  have rd : ∀ x z, x₀ ≤ x → x ≤ x₁ → z₀ ≤ z → z ≤ z₁ → (read x z).val = T x z ∧ (read x z).cost ≤ κ := fun x z a b c d => hr x z (feas_full.2 ⟨⟨a, b⟩, c, d⟩)
  have s := h.some
  have cV : (Finset.Icc 0 (V : ℤ)).card = V + 1 := by rw [Int.card_Icc]; omega
  have f := (h₁ n κ z₀ z₁ hz).2.2 (read x₀) (Finset.Icc 0 (V : ℤ)) (Or.inl fun i j a b c => by
      dsimp only; rw [(rd x₀ i le_rfl s.1 a (b.trans c)).1, (rd x₀ j le_rfl s.1 (a.trans b) c).1]
      exact h.mono ⟨le_rfl, s.1⟩ a b c) fun i a b => ⟨by rw [(rd x₀ i le_rfl s.1 a b).1]; exact h.range ⟨le_rfl, s.1⟩ ⟨a, b⟩, (rd x₀ i le_rfl s.1 a b).2⟩
  have mono : RangeLIS.BelowHalf.Store.Mono (fun x => (read x z₀).val) x₀ x₁ := Or.inr fun i j a b c => by
      dsimp only; rw [(rd i z₀ a (b.trans c) le_rfl s.2).1, (rd j z₀ (a.trans b) c le_rfl s.2).1]
      exact h.anti a ⟨le_rfl, s.2⟩ b c
  have g := (h₁ n κ x₀ x₁ hx).2.2 (fun x => read x z₀) (Finset.Icc 0 (V : ℤ)) mono fun i a b => ⟨by rw [(rd i z₀ a b le_rfl s.2).1]; exact h.range ⟨a, b⟩ ⟨le_rfl, s.2⟩, (rd i z₀ a b le_rfl s.2).2⟩
  rw [cV] at f g
  obtain ⟨f1, f2, f3⟩ := f
  obtain ⟨g1, g2, g3⟩ := g
  have g1' : Splits (fun x => T x z₀) x₁ x₀ C.val := splits_congr (fun i a b => (rd i z₀ a b le_rfl s.2).1.symm) g1
  obtain ⟨⟨c1, c2⟩, c3⟩ := starts_iff g1' (runs_chain _ x₀ le_rfl mono).1
  refine ⟨⟨splits_congr (fun i a b => (rd x₀ i le_rfl s.1 a b).1.symm) f1, f2, f3⟩, ⟨g2, g3⟩, by simp only [xs, List.length_tail, List.length_map]; change C.val.length ≤ _ at g2; omega, c1.sublist (List.tail_sublist _), fun x => ?_⟩
  -- the first piece begins at `x₀`
  have hd : ∃ L, C.val.map Prod.fst = x₀ :: L := by
    revert g1'
    cases C.val with
    | nil => intro q; simp only [Splits] at q; omega
    | cons r L => intro q; exact ⟨L.map Prod.fst, by rw [List.map_cons, q.1.1]⟩
  obtain ⟨L, hL⟩ := hd
  have xL : xs = L := by simp only [xs, hL, List.tail_cons]
  rw [hL] at c1 c3
  rw [xL]
  have c4 := List.pairwise_cons.1 c1
  constructor
  · intro hx
    have l := c4.1 x hx
    have := (c3 x).1 (List.mem_cons_of_mem _ hx)
    rcases this.2 with e | e
    · omega
    · exact ⟨⟨l, this.1.2⟩, e⟩
  · rintro ⟨a, b⟩
    rcases List.mem_cons.1 ((c3 x).2 ⟨⟨a.1.le, a.2⟩, Or.inr b⟩) with e | e
    · omega
    · exact e

/-- **The description of a crossing.** -/
def crossGood : {P // CrossGood P} := by
  obtain ⟨P₁, h₁⟩ := findGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => 4 * P₁.unit n κ + (lg n * (2 * κ + 1) + 2) + 10 := by cheap
  refine ⟨P, fun n κ V T read x₀ x₁ z₀ z₁ h hx hz hr => ?_⟩
  have hP := hP n κ
  beta_reduce at hP
  obtain ⟨⟨f1, f2, f3⟩, ⟨g2, g3⟩, c1, c2, c3⟩ := h.lists h₁ hx hz hr
  obtain ⟨e1, e2⟩ := crossT_eq read x₀ x₁ z₀ z₁
  have rows : ∀ x ∈ (((runs (fun x => read x z₀) x₁ x₀).val.map Prod.fst).tail), DropRow T read z₀ z₁ κ ((fun _ => z₀) x) x := fun x hx => h.row hr ((c3 x).1 hx).1.1 ((c3 x).1 hx).1.2 ((c3 x).1 hx).2
  obtain ⟨p1, p2⟩ := rects_proper f1 h.some.1 (fun x hx => ((c3 x).1 hx).1.2) rows hz
  have d1 := (drops_spec (x₁ := x₁) (fun x hx => ⟨((c3 x).1 hx).1.2, rows x hx⟩) hz).2
  dsimp only at e1 e2 ⊢
  rw [e1]
  refine ⟨p1, by dsimp only; omega, fun x z f => ?_, ⟨c1, c2, c3⟩, ?_⟩
  · have f := feas_full.1 f
    refine rects_sum f1 (c2.imp fun h => ne_of_lt h) (fun x hx => ((c3 x).1 hx).1) rows (fun x a b hx z c d => h.same a b ?_ c d) hz f.1 f.2.1 f.2.2
    by_contra hc; exact hx ((c3 x).2 ⟨⟨a, b⟩, hc⟩)
  · have k : (4 * P₁.unit n κ + (lg n * (2 * κ + 1) + 2) + 10) * (V + 1) ≤ P.unit n κ * (V + 1) := Nat.mul_le_mul_right _ hP
    have k' : P₁.unit n κ * (V + 1 + 1) ≤ 2 * P₁.unit n κ * (V + 1) := by nlinarith
    have k'' : (4 * P₁.unit n κ + (lg n * (2 * κ + 1) + 2) + 10) * (V + 1) = 2 * (2 * P₁.unit n κ * (V + 1)) + ((lg n * (2 * κ + 1) + 2) * V + (lg n * (2 * κ + 1) + 2)) + 10 * (V + 1) := by ring
    have k3 := Nat.mul_le_mul_left (lg n * (2 * κ + 1) + 2) c1
    omega

/-- The number of marked places. -/
theorem sum_marks (xs : List ℤ) (x₀ x₁ : ℤ) : (∑ z ∈ Finset.Ico x₀ x₁, if z + 1 ∈ xs then 1 else 0) ≤ xs.length := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  refine le_trans ?_ (List.toFinset_card_le xs)
  refine Finset.card_le_card_of_injOn (fun z => z + 1) (fun z hz => ?_) fun z _ w _ h => by simpa using h
  exact List.mem_toFinset.2 (Finset.mem_filter.1 hz).2

/-- **The shared restricted solver of a crossing.** -/
def crossSelGood : {P // CrossSelGood P} := by
  obtain ⟨P₀, h₀⟩ := crossGood
  obtain ⟨P₁, h₁⟩ := selGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => 2 * P₁.unit n κ := by cheap
  refine ⟨P, fun n κ V T read f low F lo i₀ i₁ x₀ x₁ z₀ z₁ h hi hx hz hF hf hr => ?_⟩
  have hP := hP n κ
  beta_reduce at hP
  obtain ⟨-, -, -, ⟨c1, c2, c3⟩, -⟩ := h₀ n κ V T read x₀ x₁ z₀ z₁ h hx hz hr
  generalize (crossT read x₀ x₁ z₀ z₁).val.1 = xs at *
  have fam : Family ⟨i₀, i₁, x₀, x₁, z₁⟩ F (crossMat T x₀ x₁ z₀ z₁) lo (fun _ => z₀) := {
    okF := hF.ok
    okM := fun _ _ => Iff.rfl
    lo_mono := hF.mono
    ad_mono := fun _ _ _ _ _ => le_rfl
    incF := hF.inc
    incM := fun s t j k hst hjk h1 h2 => ⟨⟨⟨h1.1, h2.2⟩, h2.1, h1.2⟩, h.rises s t j k ⟨h1.1.1, by have := h1.1.2; show s < x₁ + 1; omega⟩ hst (feas_full.2 h2) hjk (by have := h1.2.2; show k < z₁ + 1; omega)⟩ }
  have fits : RangeLIS.BelowHalf.Sel.Fits ⟨i₀, i₁, x₀, x₁, z₁⟩ (fun _ => z₀) n := ⟨hi, h.some.1, hx, hz⟩
  have reads : (crossSrc f low read z₀).Reads κ ⟨i₀, i₁, x₀, x₁, z₁⟩ F (crossMat T x₀ x₁ z₀ z₁) lo (fun _ => z₀) := ⟨hf.1, fun x z m => hr x z (feas_full.2 m), hf.2, fun _ _ _ => ⟨rfl, Nat.zero_le _⟩⟩
  have runs' : RangeLIS.BelowHalf.Sel.Runs ⟨i₀, i₁, x₀, x₁, z₁⟩ F (crossMat T x₀ x₁ z₀ z₁) xs := ⟨c2, fun x hx => ((c3 x).1 hx).1, fun x z n m m' => by
      by_contra hc
      have a := m.1.1; have b := m'.1.2
      refine n ((c3 (x + 1)).2 ⟨⟨by omega, b⟩, fun e => hc ?_⟩)
      have := h.same (x := x + 1) (by omega) b e m.2.1 m.2.2
      rw [add_sub_cancel_right] at this
      exact this.symm, fun i x _ a b => hF.rise i x a b⟩
  have osc : Osc (crossMat T x₀ x₁ z₀ z₁) fun z => if z + 1 ∈ xs then 1 else 0 := fun x z z' m m' k k' => by
    have a := m.1.1; have b := m'.1.2
    have n1 := h.near (x := x + 1) (z := z) (by omega) b m.2
    have n2 := h.near (x := x + 1) (z := z') (by omega) b k.2
    rw [add_sub_cancel_right] at n1 n2
    show T x z - T (x + 1) z - (T x z' - T (x + 1) z') ≤ (((if x + 1 ∈ xs then 1 else 0 : ℕ)) : ℤ)
    split_ifs with hm
    · push_cast; omega
    · have e : T (x + 1) z₀ = T (x + 1 - 1) z₀ := by by_contra hc; exact hm ((c3 (x + 1)).2 ⟨⟨by omega, b⟩, hc⟩)
      have e1 := h.same (x := x + 1) (by omega) b e m.2.1 m.2.2
      have e2 := h.same (x := x + 1) (by omega) b e k.2.1 k.2.2
      rw [add_sub_cancel_right] at e1 e2
      push_cast; omega
  obtain ⟨q1, q2⟩ := h₁ n κ ⟨i₀, i₁, x₀, x₁, z₁⟩ _ F _ lo _ xs _ fam fits reads runs' osc
  refine ⟨fun i x l r a b c => ?_, ?_⟩
  · obtain ⟨⟨w1, w2⟩, w3, w4⟩ := q2 i x l r a b c
    exact ⟨⟨w1, w2.trans (by omega)⟩, w3, w4.trans (by omega)⟩
  · refine q1.trans ?_
    have s := sum_marks xs x₀ x₁
    dsimp only at s ⊢
    calc P₁.unit n κ * (1 + xs.length + ∑ z ∈ Finset.Ico x₀ x₁, if z + 1 ∈ xs then 1 else 0) ≤ P₁.unit n κ * (2 * (V + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * P₁.unit n κ * (V + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hP

end RangeLIS.Curve
