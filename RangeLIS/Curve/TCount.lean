import RangeLIS.Curve.TSum
import RangeLIS.Curve.RCount

/-!
# T5, goals (2) and (3): masks between two dates, and the counts

**Paper:** `lem:dates`.

Between any two dates the change on a box is a sum of as many signed unit masks as there are events between them in its span, in both directions of time.  A touched life has at least one event in its piece, and all events of all pieces are at most `(t - u) · levels`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Mat Boxed)

/-! ### Four boundaries -/

/-- "For each summand, flag a box meeting without containment in its domain.  This uses at most four flags by S4": such a box contains two neighbours on one side of which the domain ends. -/
theorem straddles_le (D : Box) {L : List Box} (hL : Ordered L) : L.countP (fun b => decide (b.Straddles D)) ≤ 4 := by
  have key : ∀ p : Box → Bool, (∀ a b : Box, a.r₂ ≤ b.r₁ ∧ a.c₂ ≤ b.c₁ → p a = true → p b = true → False) → L.countP p ≤ 1 := by
    intro p hp
    rw [List.countP_eq_length_filter]
    have h1 : (L.filter p).Pairwise fun a b => a.r₂ ≤ b.r₁ ∧ a.c₂ ≤ b.c₁ := List.Pairwise.filter _ hL
    have h2 : ∀ b ∈ L.filter p, p b = true := fun b hb => (List.mem_filter.1 hb).2
    generalize L.filter p = F at h1 h2
    match F, h1, h2 with
    | [], _, _ => simp
    | [_], _, _ => simp
    | a :: b :: F, h1, h2 => exact (hp a b (List.rel_of_pairwise_cons h1 List.mem_cons_self) (h2 a (by simp)) (h2 b (by simp))).elim
  have k1 := key (fun b => decide (b.r₁ < D.r₁ ∧ D.r₁ ≤ b.r₂)) fun a b h ha hb => by simp only [decide_eq_true_eq] at ha hb; omega
  have k2 := key (fun b => decide (b.r₁ ≤ D.r₂ ∧ D.r₂ < b.r₂)) fun a b h ha hb => by simp only [decide_eq_true_eq] at ha hb; omega
  have k3 := key (fun b => decide (b.c₁ < D.c₁ ∧ D.c₁ ≤ b.c₂)) fun a b h ha hb => by simp only [decide_eq_true_eq] at ha hb; omega
  have k4 := key (fun b => decide (b.c₁ ≤ D.c₂ ∧ D.c₂ < b.c₂)) fun a b h ha hb => by simp only [decide_eq_true_eq] at ha hb; omega
  have : ∀ M : List Box, M.countP (fun b => decide (b.Straddles D)) ≤ M.countP (fun b => decide (b.r₁ < D.r₁ ∧ D.r₁ ≤ b.r₂)) + M.countP (fun b => decide (b.r₁ ≤ D.r₂ ∧ D.r₂ < b.r₂))
      + M.countP (fun b => decide (b.c₁ < D.c₁ ∧ D.c₁ ≤ b.c₂)) + M.countP (fun b => decide (b.c₁ ≤ D.c₂ ∧ D.c₂ < b.c₂)) := by
    intro M
    induction M with
    | nil => simp
    | cons b M ih =>
      simp only [List.countP_cons, decide_eq_true_eq]
      have : (if b.Straddles D then 1 else 0) ≤ (if b.r₁ < D.r₁ ∧ D.r₁ ≤ b.r₂ then 1 else 0) + (if b.r₁ ≤ D.r₂ ∧ D.r₂ < b.r₂ then 1 else 0)
          + (if b.c₁ < D.c₁ ∧ D.c₁ ≤ b.c₂ then 1 else 0) + (if b.c₁ ≤ D.c₂ ∧ D.c₂ < b.c₂ then 1 else 0) := by
        by_cases hs : b.Straddles D
        · rw [if_pos hs]
          have : (b.r₁ < D.r₁ ∧ D.r₁ ≤ b.r₂) ∨ (b.r₁ ≤ D.r₂ ∧ D.r₂ < b.r₂) ∨ (b.c₁ < D.c₁ ∧ D.c₁ ≤ b.c₂) ∨ (b.c₁ ≤ D.c₂ ∧ D.c₂ < b.c₂) := by
            unfold Box.Straddles Box.Meets Box.Within at hs; omega
          rcases this with c | c | c | c <;> rw [if_pos c] <;> omega
        · rw [if_neg hs]; omega
      omega
  have := this L
  omega

namespace History

variable (G : History)

theorem count_eq (b : Box) (u t : ℕ) : G.count b u t = ((Finset.Ico u t).filter fun s => b.Sees (G.y (s + 1))).card := by
  unfold count
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range')]
  refine Finset.card_bij' (fun s _ => s - 1) (fun s _ => s + 1) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at hs
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨by omega, by rw [Nat.sub_add_cancel (by omega)]; exact hs.2⟩
  · intro s hs
    rw [Finset.mem_filter, Finset.mem_Ico] at hs
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
    exact ⟨by omega, hs.2⟩
  · intro s hs
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1] at hs
    omega
  · intro s _; omega

theorem count_le (b : Box) (u t : ℕ) : G.count b u t ≤ t - u := by
  rw [count_eq]; exact (Finset.card_filter_le _ _).trans (by simp)

theorem count_mono (b : Box) {u u' t t' : ℕ} (h1 : u ≤ u') (h2 : t' ≤ t) : G.count b u' t' ≤ G.count b u t := by
  rw [count_eq, count_eq]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico h1 h2))

theorem count_pos {b : Box} {u t : ℕ} : 0 < G.count b u t ↔ ∃ s ∈ Finset.Ico u t, b.Sees (G.y (s + 1)) := by
  rw [count_eq, Finset.card_pos]
  exact ⟨fun ⟨s, hs⟩ => ⟨s, Finset.mem_filter.1 hs⟩, fun ⟨s, h1, h2⟩ => ⟨s, Finset.mem_filter.2 ⟨h1, h2⟩⟩⟩

end History

namespace History.Good

variable {G : History} {w : ℕ}

/-! ### (2) Masks, forwards and backwards -/

/-- One event, on a box, forwards and backwards, against any fixed matrix. -/
theorem step_masks (h : G.Good w) (b : Box) (s : ℕ) (N : Mat) : OneStep (full b.r₁ b.r₂ b.c₁ b.c₂) (fun x j => G.T s x j - N x j) (fun x j => G.T (s + 1) x j - N x j) ∧
    OneStep (full b.r₁ b.r₂ b.c₁ b.c₂) (fun x j => N x j - G.T s x j) (fun x j => N x j - G.T (s + 1) x j) := by
  obtain ⟨A, hA, _, e, he, h2⟩ := h.event s
  have hf : ∀ p j, (full b.r₁ b.r₂ b.c₁ b.c₂).Feas p j ↔ b.Has p j := by
    intro p j; unfold BelowHalf.Meet.Shape.Feas full Box.Has; simp only [BelowHalf.Meet.Shape.Row]; omega
  have hB : Boxed fun p j => A p j ∧ b.Has p j := by
    intro s t j k z x h1 h2 h3 h4 h5 h6
    refine ⟨hA s t j k z x h1.1 h2.1 h3 h4 h5 h6, ?_⟩
    have := h1.2; have := h2.2
    unfold Box.Has at *; omega
  constructor
  · rcases he with rfl | rfl
    · refine OneStep.of hB (fun p j a => (hf p j).2 a.2) true fun p j f => ⟨fun a => ?_, fun a => ?_⟩
      · rw [(h2 p j).1 a.1]; simp only [BelowHalf.Dual.sign, if_true]; ring
      · rw [(h2 p j).2 fun c => a ⟨c, (hf p j).1 f⟩]
    · refine OneStep.of hB (fun p j a => (hf p j).2 a.2) false fun p j f => ⟨fun a => ?_, fun a => ?_⟩
      · rw [(h2 p j).1 a.1]; simp only [BelowHalf.Dual.sign, Bool.false_eq_true, if_false]; ring
      · rw [(h2 p j).2 fun c => a ⟨c, (hf p j).1 f⟩]
  · rcases he with rfl | rfl
    · refine OneStep.of hB (fun p j a => (hf p j).2 a.2) false fun p j f => ⟨fun a => ?_, fun a => ?_⟩
      · rw [(h2 p j).1 a.1]; simp only [BelowHalf.Dual.sign, Bool.false_eq_true, if_false]; ring
      · rw [(h2 p j).2 fun c => a ⟨c, (hf p j).1 f⟩]
    · refine OneStep.of hB (fun p j a => (hf p j).2 a.2) true fun p j f => ⟨fun a => ?_, fun a => ?_⟩
      · rw [(h2 p j).1 a.1]; simp only [BelowHalf.Dual.sign, if_true]; ring
      · rw [(h2 p j).2 fun c => a ⟨c, (hf p j).1 f⟩]

/-- **The change between two dates, in either direction, is a sum of as many signed unit masks as there are events between them in the span**; nothing older counts.  For `(a, b) = (u, v)` the second part is the comparison from the retirement `v` back to `u`. -/
theorem piece_masks (h : G.Good w) (b : Box) {u t : ℕ} (hut : u ≤ t) :
    Masks (full b.r₁ b.r₂ b.c₁ b.c₂) (G.count b u t) (fun x j => G.T t x j - G.T u x j) ∧
      Masks (full b.r₁ b.r₂ b.c₁ b.c₂) (G.count b u t) (fun x j => G.T u x j - G.T t x j) := by
  have hf : ∀ p j, (full b.r₁ b.r₂ b.c₁ b.c₂).Feas p j → b.Has p j := by
    intro p j; unfold BelowHalf.Meet.Shape.Feas full Box.Has; simp only [BelowHalf.Meet.Shape.Row]; omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hut
  clear hut
  induction k with
  | zero =>
    have : G.count b u (u + 0) = 0 := Nat.le_zero.1 ((G.count_le b u (u + 0)).trans (by omega))
    rw [this]
    exact ⟨.zero fun p j _ => sub_self _, .zero fun p j _ => sub_self _⟩
  | succ k ih =>
    have e : G.count b u (u + (k + 1)) = G.count b u (u + k) + if b.Sees (G.y (u + k + 1)) then 1 else 0 := by
      unfold History.count
      rw [show u + (k + 1) - u = (u + k - u) + 1 by omega, List.range'_1_concat, List.countP_append, List.countP_singleton]
      simp only [decide_eq_true_eq]
      congr 2; rw [show u + 1 + (u + k - u) = u + k + 1 by omega]
    rw [e]
    by_cases hs : b.Sees (G.y (u + k + 1))
    · rw [if_pos hs]
      exact ⟨ih.1.step (h.step_masks b (u + k) (G.T u)).1, ih.2.step (h.step_masks b (u + k) (G.T u)).2⟩
    · rw [if_neg hs, add_zero]
      have hq : ∀ p j, b.Has p j → G.T (u + k + 1) p j = G.T (u + k) p j := fun p j hb => h.quiet (u + k) fun hc => hs (hb.sees hc.1 hc.2)
      exact ⟨ih.1.congr fun p j f => by rw [← add_assoc, hq p j (hf p j f)], ih.2.congr fun p j f => by rw [← add_assoc, hq p j (hf p j f)]⟩

/-- At most `2 k` boxes of an ordered list in `D` are not constant between two dates with `k` events in the span of `D`. -/
theorem nonflat_le (h : G.Good w) (D : Box) {u t : ℕ} (hut : u ≤ t) {L : List Box} (hL : Ordered L) (hD : ∀ b ∈ L, (b.r₁ ≤ b.r₂ ∧ b.c₁ ≤ b.c₂) ∧ b.Within D) [DecidablePred fun b => ¬ Flat (fun x j => G.T t x j - G.T u x j) b] :
    L.countP (fun b => decide (¬ Flat (fun x j => G.T t x j - G.T u x j) b)) ≤ 2 * G.count D u t := by
  have := (h.piece_masks D hut).1.nonflat hL fun b hb => ⟨(hD b hb).1, fun p j hp => by
    have := (hD b hb).2.has hp
    unfold BelowHalf.Meet.Shape.Feas full; unfold Box.Has at this; simp only [BelowHalf.Meet.Shape.Row]; omega⟩
  convert this

/-! ### (3) Counts -/

/-- "At each event only the path containing that point in its span sees the event." -/
theorem path_length (h : G.Good w) (s : ℕ) (y : ℤ) : (G.V s).countP (fun g => decide (g.dom.Sees y)) ≤ G.levels := by
  have := (h.parts s).path y
  rw [List.countP_map] at this
  exact this.trans (Nat.le_succ _)

/-- **The touched lives and their events**: with `c ≥ 1` events for each life, the sum of all `c` is at most `(t - u) · levels`.  So there are at most as many touched lives. -/
theorem lives_events (h : G.Good w) {u t : ℕ} : (∀ g ∈ G.lives u t, 0 < G.count g.dom (g.first u) (G.last g t)) ∧
    ∑ g ∈ G.lives u t, G.count g.dom (g.first u) (G.last g t) ≤ (t - u) * G.levels := by
  classical
  constructor
  · intro g hg
    obtain ⟨s, hs, h1, h2⟩ := mem_lives.1 hg
    exact G.count_pos.2 ⟨s, (h.active_iff hs h1 s).1 ⟨hs, h1⟩, h2⟩
  · have e : ∀ g ∈ G.lives u t, G.count g.dom (g.first u) (G.last g t) = ∑ r ∈ Finset.Ico u t, if g ∈ G.V r ∧ g.dom.Sees (G.y (r + 1)) then 1 else 0 := by
      intro g hg
      obtain ⟨s, hs, h1, _⟩ := mem_lives.1 hg
      rw [G.count_eq, Finset.card_filter, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      congr 1
      ext r
      simp only [Finset.mem_filter]
      rw [← h.active_iff hs h1 r]; tauto
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    calc _ ≤ ∑ r ∈ Finset.Ico u t, G.levels := Finset.sum_le_sum fun r _ => ?_
      _ = (t - u) * G.levels := by simp
    refine le_trans ?_ (h.path_length r (G.y (r + 1)))
    rw [← Finset.card_filter, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((h.nodup r).filter _)]
    refine Finset.card_le_card fun g hg => ?_
    rw [Finset.mem_filter] at hg
    simpa using hg.2

end History.Good

end RangeLIS.Curve
