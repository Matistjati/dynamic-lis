import RangeLIS.Curve.PLine

/-!
# P4, the mathematics: least paths in order, and the prescribed intervals

**Paper:** `lem:row`.

`Tail`: the rest of a least path from a cut on.  `Under`, `Over`: what the bounding paths of a block give for a name of the block.
"This gives a prescribed interval that contains the least path at each cut", and, what P3 needs, the least site of **every** exit of the next prescribed interval (`Under.step`, `Over.step`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open RangeLIS.Curve.High (First)

variable {R : Row} {D k m : ℕ} {i i' j j' : ℤ} {p p' X Y : List ℤ}

/-- The heights of a least path at the cuts `k … k+m`; its end is `j`. -/
structure Row.Tail (R : Row) (k m : ℕ) (i j : ℤ) (p : List ℤ) : Prop where
  length : p.length = m + 1
  last : p.getD m 0 = j
  back : ∀ t < m, R.a (k + t) ≤ i → R.From (k + t) i (p.getD (t + 1) 0) (p.getD t 0)
  rest : ∀ t < m, i < R.a (k + t) → p.getD t 0 = R.l i

theorem isPath_iff : R.IsPath i j p ↔ R.Tail 0 R.g i j p :=
  ⟨fun h => ⟨h.length, h.last, fun t ht => by rw [Nat.zero_add]; exact h.back t ht, fun t ht => by rw [Nat.zero_add]; exact h.rest t ht⟩,
    fun h => ⟨h.length, h.last, fun t ht => by have := h.back t ht; rwa [Nat.zero_add] at this, fun t ht => by have := h.rest t ht; rwa [Nat.zero_add] at this⟩⟩

/-- Induction from the last cut to the first one. -/
theorem downward {P : ℕ → Prop} (m : ℕ) (h0 : P m) (h1 : ∀ t < m, P (t + 1) → P t) : ∀ t ≤ m, P t := by
  intro t ht
  obtain ⟨s, rfl⟩ : ∃ s, m = t + s := ⟨m - t, by omega⟩
  clear ht
  induction s generalizing t with
  | zero => exact h0
  | succ s ih => exact h1 t (by omega) (ih (t + 1) (by rwa [show t + 1 + s = t + (s + 1) by omega]) (by rwa [show t + 1 + s = t + (s + 1) by omega]))

/-- A least path stays in the domain of its name. -/
theorem Row.Tail.inside (h : R.Tail k m i j p) (hj : R.l i ≤ j ∧ j ≤ R.e) : ∀ t ≤ m, R.l i ≤ p.getD t 0 ∧ p.getD t 0 ≤ R.e := by
  refine downward m (by rw [h.last]; exact hj) fun t ht ih => ?_
  rcases le_or_gt (R.a (k + t)) i with c | c
  · have := (h.back t ht c).1.1; omega
  · have := h.rest t ht c; have := hj.1.trans hj.2; omega

/-- **Least paths are in order.** -/
theorem Row.Good.path_mono (hR : R.Good D) (hg : k + m = R.g) (hi : R.a R.g ≤ i) (hii : i ≤ i') (hi' : i' ≤ R.n₁) (h : R.Tail k m i j p) (h' : R.Tail k m i' j' p') (hj : R.l i ≤ j ∧ j ≤ R.e) (hj' : R.l i' ≤ j' ∧ j' ≤ R.e) (hjj : j ≤ j') :
    ∀ t ≤ m, p.getD t 0 ≤ p'.getD t 0 := by
  have a := h.inside hj
  have a' := h'.inside hj'
  refine downward m (by rw [h.last, h'.last]; exact hjj) fun t ht ih => ?_
  rcases le_or_gt (R.a (k + t)) i with c | c
  · exact hR.win_mono (by omega) true (feas_iff.2 ⟨⟨c, hii.trans hi'⟩, a (t + 1) ht⟩) (feas_iff.2 ⟨⟨c.trans hii, hi'⟩, a' (t + 1) ht⟩) hii ih (h.back t ht c) (h'.back t ht (c.trans hii))
  · rw [h.rest t ht c]
    exact (hR.clip i i' hi hii hi').2.1.trans (a' t ht.le).1

/-! ### Brackets -/

/-- `X` bounds the paths of the name `i` to exits from `j₀` on from below. -/
structure Row.Under (R : Row) (i j₀ : ℤ) (X : List ℤ) : Prop where
  length : X.length = R.g + 1
  top : X.getD R.g 0 ≤ j₀
  step : ∀ k < R.g, R.a k ≤ i → ∀ j x, R.l i ≤ j → X.getD (k + 1) 0 ≤ j → j ≤ R.e → R.From k i j x → X.getD k 0 ≤ x
  early : ∀ k < R.g, i < R.a k → X.getD k 0 ≤ R.l i

/-- `Y` bounds the paths of the name `i` to exits up to `j₁` from above. -/
structure Row.Over (R : Row) (i j₁ : ℤ) (Y : List ℤ) : Prop where
  length : Y.length = R.g + 1
  top : j₁ ≤ Y.getD R.g 0
  step : ∀ k < R.g, R.a k ≤ i → ∀ j x, R.l i ≤ j → j ≤ Y.getD (k + 1) 0 → j ≤ R.e → R.From k i j x → x ≤ Y.getD k 0
  range : ∀ k ≤ R.g, R.l i ≤ Y.getD k 0 ∧ Y.getD k 0 ≤ R.e

theorem getD_const {n k : ℕ} (h : k < n) (x : ℤ) : (List.replicate n x).getD k 0 = x := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_replicate]

theorem Row.Good.under_const (hR : R.Good D) (hi : R.a R.g ≤ i ∧ i ≤ R.n₁) {j₀ : ℤ} (hj : R.l i ≤ j₀) : R.Under i j₀ (List.replicate (R.g + 1) R.d) := by
  have c := (hR.clip i i hi.1 le_rfl hi.2).1
  refine ⟨List.length_replicate, by rw [getD_const (Nat.lt_succ_self _)]; exact c.trans hj, fun k hk _ j x _ _ _ hx => ?_, fun k hk _ => by rw [getD_const (by omega)]; exact c⟩
  rw [getD_const (by omega)]; exact c.trans hx.1.1.1

theorem Row.Good.over_const (hR : R.Good D) (hi : R.a R.g ≤ i ∧ i ≤ R.n₁) {j₁ : ℤ} (hj : j₁ ≤ R.e) : R.Over i j₁ (List.replicate (R.g + 1) R.e) := by
  have c := (hR.clip i i hi.1 le_rfl hi.2).2.2
  refine ⟨List.length_replicate, by rw [getD_const (Nat.lt_succ_self _)]; exact hj, fun k hk _ j x _ _ h hx => ?_, fun k hk => by rw [getD_const (by omega)]; exact ⟨c, le_rfl⟩⟩
  rw [getD_const (by omega)]; exact hx.1.1.2.trans h

/-- "The path from the last terminal of the solved left neighbour." -/
theorem Row.Good.under_path (hR : R.Good D) (hi : R.a R.g ≤ i') (hii : i' ≤ i) (hn : i ≤ R.n₁) (h : R.IsPath i' j' X) (hj' : R.l i' ≤ j' ∧ j' ≤ R.e) {j₀ : ℤ} (hj : j' ≤ j₀) : R.Under i j₀ X := by
  have a := (isPath_iff.1 h).inside hj'
  have c := (hR.clip i' i hi hii hn).2.1
  refine ⟨h.length, by rw [h.last]; exact hj, fun k hk b j x h1 h2 h3 hx => ?_, fun k hk b => ?_⟩
  · rcases le_or_gt (R.a k) i' with q | q
    · exact hR.win_mono hk true (feas_iff.2 ⟨⟨q, hii.trans hn⟩, a (k + 1) hk⟩) (feas_iff.2 ⟨⟨b, hn⟩, h1, h3⟩) hii h2 (h.back k hk q) hx
    · rw [h.rest k hk q]; exact c.trans hx.1.1.1
  · rw [h.rest k hk (lt_of_le_of_lt hii b)]; exact c

/-- "That from the first terminal of the solved right neighbour." -/
theorem Row.Good.over_path (hR : R.Good D) (hi : R.a R.g ≤ i) (hii : i ≤ i') (hn : i' ≤ R.n₁) (h : R.IsPath i' j' Y) (hj' : R.l i' ≤ j' ∧ j' ≤ R.e) {j₁ : ℤ} (hj : j₁ ≤ j') : R.Over i j₁ Y := by
  have a := (isPath_iff.1 h).inside hj'
  have c := (hR.clip i i' hi hii hn).2.1
  refine ⟨h.length, by rw [h.last]; exact hj, fun k hk b j x h1 h2 h3 hx => ?_, fun k hk => ⟨c.trans (a k hk).1, (a k hk).2⟩⟩
  exact hR.win_mono hk true (feas_iff.2 ⟨⟨b, hii.trans hn⟩, h1, h3⟩) (feas_iff.2 ⟨⟨b.trans hii, hn⟩, a (k + 1) hk⟩) hii h2 hx (h.back k hk (b.trans hii))

theorem Row.Under.le {j₀ : ℤ} (h : R.Under i j₀ X) (hp : R.IsPath i j₀ p) (hj : R.l i ≤ j₀ ∧ j₀ ≤ R.e) : ∀ k ≤ R.g, X.getD k 0 ≤ p.getD k 0 := by
  have a := (isPath_iff.1 hp).inside hj
  refine downward R.g (by rw [hp.last]; exact h.top) fun t ht ih => ?_
  rcases le_or_gt (R.a t) i with c | c
  · exact h.step t ht c _ _ (a (t + 1) ht).1 ih (a (t + 1) ht).2 (hp.back t ht c)
  · rw [hp.rest t ht c]; exact h.early t ht c

theorem Row.Over.ge {j₁ : ℤ} (h : R.Over i j₁ Y) (hp : R.IsPath i j₁ p) (hj : R.l i ≤ j₁ ∧ j₁ ≤ R.e) : ∀ k ≤ R.g, p.getD k 0 ≤ Y.getD k 0 := by
  have a := (isPath_iff.1 hp).inside hj
  refine downward R.g (by rw [hp.last]; exact h.top) fun t ht ih => ?_
  rcases le_or_gt (R.a t) i with c | c
  · exact h.step t ht c _ _ (a (t + 1) ht).1 ih (a (t + 1) ht).2 (hp.back t ht c)
  · rw [hp.rest t ht c]; exact (h.range t ht.le).1

theorem Row.Tail.cons {x : ℤ} (h : R.Tail (k + 1) m i j p) (h1 : R.a k ≤ i → R.From k i (p.getD 0 0) x) (h2 : i < R.a k → x = R.l i) : R.Tail k (m + 1) i j (x :: p) := by
  refine ⟨by rw [List.length_cons, h.length], h.last, fun t ht c => ?_, fun t ht c => ?_⟩
  · match t with
    | 0 => exact h1 c
    | t + 1 => rw [show k + (t + 1) = k + 1 + t by omega] at c ⊢; exact h.back t (by omega) c
  · match t with
    | 0 => exact h2 c
    | t + 1 => rw [show k + (t + 1) = k + 1 + t by omega] at c; exact h.rest t (by omega) c

/-- Every name has a least path to every exit. -/
theorem tail_exists (R : Row) (i j : ℤ) (hj : R.l i ≤ j) : ∀ m k, ∃ p, R.Tail k m i j p ∧ R.l i ≤ p.getD 0 0
  | 0, k => ⟨[j], ⟨rfl, rfl, fun t ht => absurd ht (Nat.not_lt_zero t), fun t ht => absurd ht (Nat.not_lt_zero t)⟩, hj⟩
  | m + 1, k => by
    obtain ⟨p, h, h'⟩ := tail_exists R i j hj m (k + 1)
    rcases le_or_gt (R.a k) i with c | c
    · obtain ⟨x, hx⟩ := High.exists_first h' (R.goal k true i (p.getD 0 0))
      exact ⟨x :: p, h.cons (fun _ => hx) fun q => absurd c (not_le.2 q), hx.1.1.1⟩
    · exact ⟨R.l i :: p, h.cons (fun q => absurd q (not_le.2 c)) fun _ => rfl, le_rfl⟩

theorem path_exists (R : Row) (hj : R.l i ≤ j) : ∃ p, R.IsPath i j p := by
  obtain ⟨p, h, -⟩ := tail_exists R i j hj R.g 0
  exact ⟨p, isPath_iff.2 h⟩

/-- The prescribed intervals are not empty. -/
theorem Row.Good.bracket (hR : R.Good D) (hi : R.a R.g ≤ i ∧ i ≤ R.n₁) {j₀ j₁ : ℤ} (hj : R.l i ≤ j₀ ∧ j₀ ≤ j₁ ∧ j₁ ≤ R.e) (h : R.Under i j₀ X) (h' : R.Over i j₁ Y) : ∀ k ≤ R.g, X.getD k 0 ≤ Y.getD k 0 := by
  obtain ⟨p, hp⟩ := path_exists R hj.1
  obtain ⟨q, hq⟩ := path_exists R (hj.1.trans hj.2.1)
  intro k hk
  exact (h.le hp ⟨hj.1, hj.2.1.trans hj.2.2⟩ k hk).trans ((hR.path_mono (by omega) hi.1 le_rfl hi.2 (isPath_iff.1 hp) (isPath_iff.1 hq) ⟨hj.1, hj.2.1.trans hj.2.2⟩ ⟨hj.1.trans hj.2.1, hj.2.2⟩ hj.2.1 k hk).trans (h'.ge hq ⟨hj.1.trans hj.2.1, hj.2.2⟩ k hk))

end RangeLIS.Curve.Pass
