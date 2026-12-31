import RangeLIS.Curve.ORun

/-!
# The two rows of groups, from the division of B1

**Paper:** `sec:versions`.

`cutOf`: the cuts of a division; `row_cuts`: they are consecutive.  `front_pts`, `turn_pts`: the points of a range are the points of its group, in the order of its slots, in both orientations.  `role_size`: a group has at most `S²` records, or `2 L` times its size is at most `p`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Rates (divideT)
open RangeLIS.PaperText.Below (Ev turnPt evsAt ptsAt)

variable {A : Maker} {W : Truth} {I : Ind.Place} {C : Box} {u : ℕ} {a b : ℤ} {R : List Rates.Range} {Z : List PaperText.Below.Pt}

/-- The cut number `k`. -/
def cutOf (R : List Rates.Range) (b : ℤ) (k : ℕ) : ℤ := match R[k]? with
  | some r => r.a
  | none => b

theorem row_cuts (h : Rates.Row a b R) : cutOf R b 0 = a ∧ cutOf R b R.length = b ∧ 1 ≤ R.length ∧ ∀ k (hk : k < R.length), R[k].a = cutOf R b k ∧ R[k].b = cutOf R b (k + 1) ∧ cutOf R b k ≤ cutOf R b (k + 1) := by
  induction h with
  | one l hr =>
    refine ⟨rfl, rfl, le_rfl, fun k hk => ?_⟩
    obtain rfl : k = 0 := by simpa using hk
    exact ⟨rfl, rfl, hr⟩
  | @cons a c b l R hr _ ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have sh : ∀ k, cutOf (⟨a, c, l⟩ :: R) b (k + 1) = cutOf R b k := fun k => rfl
    refine ⟨rfl, by rw [List.length_cons, sh]; exact i2, by rw [List.length_cons]; omega, fun k hk => ?_⟩
    cases k with
    | zero => exact ⟨rfl, by rw [sh, i1]; rfl, by rw [sh, i1]; exact hr.le⟩
    | succ k => rw [sh, sh]; exact i4 k (by simpa using hk)

/-- The points of a slab with a height in the span of `C`. -/
theorem front_pts (hZ : ∀ c, c ∈ Z ↔ c ∈ (span I C u).pop W u) (ha : I.a ≤ a) (hb : b ≤ I.b) (c : PaperText.Below.Pt) : c ∈ Rates.inside a b Z ↔ c ∈ (lane I C u a b).pop W u := by
  unfold Rates.inside Ind.Place.pop
  rw [List.mem_filter, hZ]
  unfold Ind.Place.pop
  rw [Finset.mem_filter, Finset.mem_filter, decide_eq_true_eq]
  show (c ∈ I.file W u ∧ (I.a < c.1 ∧ c.1 ≤ I.b) ∧ C.r₁ < c.2 ∧ c.2 ≤ C.c₂) ∧ a < c.1 ∧ c.1 ≤ b ↔ c ∈ I.file W u ∧ (a < c.1 ∧ c.1 ≤ b) ∧ C.r₁ < c.2 ∧ c.2 ≤ C.c₂
  constructor
  · rintro ⟨⟨x, -, y⟩, z⟩; exact ⟨x, z, y⟩
  · rintro ⟨x, z, y⟩; exact ⟨⟨x, ⟨by omega, by omega⟩, y⟩, z⟩

theorem turnPts_spec (X n : ℤ) : ∀ L A : List PaperText.Below.Pt, (turnPtsT X n L A).val = (L.map (turnPt X n)).reverse ++ A ∧ (turnPtsT X n L A).cost = L.length + 1
  | [], A => ⟨rfl, rfl⟩
  | c :: L, A => by
    obtain ⟨x, y⟩ := turnPts_spec X n L (turnPt X n c :: A)
    refine ⟨?_, ?_⟩
    · show (turnPtsT X n L (turnPt X n c :: A)).val = _
      rw [x]; simp
    · show 1 + (turnPtsT X n L (turnPt X n c :: A)).cost = _
      rw [y, List.length_cons]; omega

/-- The points of the turned row. -/
def backPts (W : Truth) (C : Box) (Z : List PaperText.Below.Pt) : List PaperText.Below.Pt := ((Z.filter fun c => decide (c.2 ≤ C.c₁)).map (turnPt W.X W.n)).reverse

theorem back_mem (hZ : ∀ c, c ∈ Z ↔ c ∈ (span I C u).pop W u) (ho : C.c₁ ≤ C.c₂) (ha : W.X - I.b ≤ a) (hb : b ≤ W.X - I.a) (c : PaperText.Below.Pt) : c ∈ Rates.inside a b (backPts W C Z) ↔ c ∈ (flip W I C u a b).pop W u := by
  unfold Rates.inside backPts
  rw [List.mem_filter, List.mem_reverse, List.mem_map, decide_eq_true_eq]
  unfold Ind.Place.pop
  rw [Finset.mem_filter]
  show _ ↔ c ∈ ptsAt W.X W.n W.P W.es (!I.g) u ∧ (a < c.1 ∧ c.1 ≤ b) ∧ (W.n - C.c₁ : ℤ) < c.2 ∧ c.2 ≤ W.n - C.r₁
  rw [ptsAt_not]
  unfold PaperText.Below.turn
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨q, h1, rfl⟩, h2⟩
    rw [List.mem_filter, hZ, decide_eq_true_eq] at h1
    unfold Ind.Place.pop at h1
    rw [Finset.mem_filter] at h1
    obtain ⟨⟨h3, h4⟩, h5⟩ := h1
    have h4 : (I.a < q.1 ∧ q.1 ≤ I.b) ∧ C.r₁ < q.2 ∧ q.2 ≤ C.c₂ := h4
    refine ⟨⟨q, h3, rfl⟩, h2, ?_⟩
    show (W.n - C.c₁ : ℤ) < W.n + 1 - q.2 ∧ W.n + 1 - q.2 ≤ W.n - C.r₁
    omega
  · rintro ⟨⟨q, h3, rfl⟩, h2, h5⟩
    have h2' : a < W.X + 1 - q.1 ∧ W.X + 1 - q.1 ≤ b := h2
    have h5 : (W.n - C.c₁ : ℤ) < W.n + 1 - q.2 ∧ W.n + 1 - q.2 ≤ W.n - C.r₁ := h5
    refine ⟨⟨q, ?_, rfl⟩, h2⟩
    rw [List.mem_filter, hZ, decide_eq_true_eq]
    unfold Ind.Place.pop
    rw [Finset.mem_filter]
    refine ⟨⟨h3, ?_⟩, by omega⟩
    show (I.a < q.1 ∧ q.1 ≤ I.b) ∧ C.r₁ < q.2 ∧ q.2 ≤ C.c₂
    omega

theorem front_sorted (hZ : ∀ c, c ∈ Z ↔ c ∈ (span I C u).pop W u) (hs : Z.Pairwise fun c c' => c.1 < c'.1) : Rates.Sorted I.a I.b Z :=
  ⟨hs, fun q hq => by
    rw [hZ] at hq; unfold Ind.Place.pop at hq; rw [Finset.mem_filter] at hq
    exact hq.2.1⟩

theorem back_sorted (hZ : ∀ c, c ∈ Z ↔ c ∈ (span I C u).pop W u) (hs : Z.Pairwise fun c c' => c.1 < c'.1) : Rates.Sorted (W.X - I.b) (W.X - I.a) (backPts W C Z) := by
  refine ⟨?_, fun q hq => ?_⟩
  · unfold backPts
    rw [List.pairwise_reverse, List.pairwise_map]
    refine (hs.filter _).imp fun {x y} h => ?_
    show W.X + 1 - y.1 < W.X + 1 - x.1
    omega
  · unfold backPts at hq
    rw [List.mem_reverse, List.mem_map] at hq
    obtain ⟨c, h1, rfl⟩ := hq
    have := (front_sorted hZ hs).mem c (List.mem_of_mem_filter h1)
    show (W.X - I.b : ℤ) < W.X + 1 - c.1 ∧ W.X + 1 - c.1 ≤ W.X - I.a
    omega

/-! ### Sizes -/

/-- The size of a group: at most `m` points, `e` events. -/
theorem role_size {S L p m e : ℕ} (hL : 1 ≤ L) (hLS : 4 * L ≤ S) (hm : 4 * L * m ≤ max (L * S ^ 2) p) (he : e * S ≤ p) : m + e ≤ S ^ 2 ∨ 2 * L * (m + e) ≤ p := by
  have a : 4 * L * e ≤ p := (Nat.mul_le_mul_right e hLS).trans (by rw [Nat.mul_comm]; exact he)
  rcases le_total (L * S ^ 2) p with h | h
  · right
    rw [max_eq_right h] at hm
    nlinarith
  · left
    rw [max_eq_left h] at hm
    have b : 4 * m ≤ S ^ 2 := Nat.le_of_mul_le_mul_left (by rw [← Nat.mul_assoc, Nat.mul_comm L 4]; exact hm) hL
    have c : 4 * e ≤ S ^ 2 := Nat.le_of_mul_le_mul_left (by rw [← Nat.mul_assoc, Nat.mul_comm L 4]; exact a.trans h) hL
    omega

theorem countP_split {α : Type} (p q r : α → Bool) (h : ∀ x, (r x = true ↔ p x = true ∨ q x = true) ∧ ¬ (p x = true ∧ q x = true)) : ∀ L : List α, L.countP p + L.countP q = L.countP r
  | [] => rfl
  | x :: L => by
    have ih := countP_split p q r h L
    have hx := h x
    rw [List.countP_cons, List.countP_cons, List.countP_cons]
    revert hx
    cases p x <;> cases q x <;> cases r x <;> simp <;> omega

/-- **Disjoint slabs share the events and the points** of a file. -/
theorem lanes_sum {v s : ℕ} (cut : ℕ → ℤ) (m : ℕ) (h : ∀ k < m, cut k ≤ cut (k + 1)) (J : ℤ → ℤ → Ind.Place) (hJ : ∀ a b, (J a b).a = a ∧ (J a b).b = b ∧ (J a b).g = (J 0 0).g ∧ (J a b).d = (J 0 0).d ∧ (J a b).e = (J 0 0).e) :
    ∑ k ∈ Finset.range m, ((J (cut k) (cut (k + 1))).own W v s).length = ((J (cut 0) (cut m)).own W v s).length ∧ ∑ k ∈ Finset.range m, ((J (cut k) (cut (k + 1))).pop W v).card = ((J (cut 0) (cut m)).pop W v).card := by
  have cm : ∀ m' ≤ m, cut 0 ≤ cut m' := fun m' hm => by
    induction m' with
    | zero => exact le_rfl
    | succ m' ih => exact (ih (by omega)).trans (h m' (by omega))
  constructor
  · have e : ∀ a b, ((J a b).own W v s).length = ((evsAt W.X W.n W.es (J 0 0).g v s).countP fun e => decide (e.InBox a b (J 0 0).d (J 0 0).e)) := fun a b => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hJ a b
      unfold Ind.Place.own; rw [h1, h2, h3, h4, h5, List.countP_eq_length_filter]
    simp only [e]
    induction m with
    | zero =>
      refine (List.countP_eq_zero.2 fun q _ => ?_).symm
      rw [decide_eq_true_eq]; unfold Ev.InBox; omega
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (fun k hk => h k (by omega)) fun m' hm => cm m' (by omega)]
      have c := h m (Nat.lt_succ_self m)
      have c0 := cm m (by omega)
      refine countP_split _ _ _ (fun x => ?_) _
      simp only [decide_eq_true_eq]; unfold Ev.InBox; omega
  · have e : ∀ a b, (J a b).pop W v = ((ptsAt W.X W.n W.P W.es (J 0 0).g v).filter fun c => (J 0 0).d < c.2 ∧ c.2 ≤ (J 0 0).e).filter fun c => a < c.1 ∧ c.1 ≤ b := fun a b => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hJ a b
      unfold Ind.Place.pop Ind.Place.file; rw [h1, h2, h3, h4, h5, Finset.filter_filter]
      refine Finset.filter_congr fun c _ => and_comm
    simp only [e]
    generalize ((ptsAt W.X W.n W.P W.es (J 0 0).g v).filter fun c => (J 0 0).d < c.2 ∧ c.2 ≤ (J 0 0).e) = Q
    induction m with
    | zero =>
      refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun q _ => ?_)).symm
      omega
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (fun k hk => h k (by omega)) fun m' hm => cm m' (by omega)]
      have c := h m (Nat.lt_succ_self m)
      have c0 := cm m (by omega)
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext q; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
        · rintro ⟨h1, h2⟩
          by_cases hq : q.1 ≤ cut m
          · exact .inl ⟨h1, by omega⟩
          · exact .inr ⟨h1, by omega⟩
      · rw [Finset.disjoint_left]; intro q h1 h2
        rw [Finset.mem_filter] at h1 h2; omega

end RangeLIS.Curve.Low
