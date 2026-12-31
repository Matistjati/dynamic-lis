module

public import RangeLIS.BelowHalf.LiveView

/-!
# Part 5: which rows have a minimizer on, below or above the changed entries (`meets`, `below`, `above` of `LiveDefs.lean`)

The pure statements are in `MeetRows.lean`. `Marks`: the row readers of an event are right.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Dual

open Steps Store
open Meet
open DynLIS.CubeOuter (Price lg)

variable {B : Base} {n κ K : ℕ} {S : Shape} {M M' : Mat} {G p q α β : ℤ → ℤ} {I : ℤ → Steps (ℤ × ℤ)} {E : Event} {A : ℤ → ℤ → Prop} {k l : ℤ}

/-- The readers `rows` and `hull` of `E` are right for the mask `A = ⋃ [α, β)`. -/
structure Marks (E : Event) (κ : ℕ) (S : Shape) (A : ℤ → ℤ → Prop) (α β : ℤ → ℤ) : Prop where
  ends : MaskEnds S A α β
  rows : ∀ z, S.Row z → (E.rows z).val = (α z, β z) ∧ (E.rows z).cost ≤ κ
  hull : ∀ l h, let r := (E.hull l h).val;
    (∀ z x, l ≤ z → z ≤ h → A z x → r.1 ≤ z ∧ z ≤ r.2) ∧
    (r.1 ≤ r.2 → (l ≤ r.1 ∧ r.2 ≤ h) ∧ (∃ x, A r.1 x) ∧ ∃ x, A r.2 x) ∧ (E.hull l h).cost ≤ κ

theorem Event.Reads.marks (H : E.Reads κ S A α β) : Marks E κ S A α β := ⟨H.ends, H.rows, H.hull⟩

/-- `both` on the rows, for two monotone conditions. -/
theorem both_rows (F : Fr B n κ S) {s t : ℤ → Steps Bool} {P Q : ℤ → Prop} (hs : ∀ z, S.Row z → ((s z).val = true ↔ P z) ∧ (s z).cost ≤ K)
    (ht : ∀ z, S.Row z → ((t z).val = true ↔ Q z) ∧ (t z).cost ≤ K) (up : ∀ y z, S.Row y → S.Row z → y ≤ z → P y → P z)
    (down : ∀ y z, S.Row y → S.Row z → y ≤ z → Q z → Q y) : let r := both B.lo B.hi s t;
    (∀ z, S.Row z → (P z ∧ Q z ↔ r.val.1 ≤ z ∧ z ≤ r.val.2)) ∧ (B.lo ≤ r.val.1 ∧ r.val.2 ≤ B.hi) ∧ r.cost ≤ two n K := by
  have h0 := F.some
  have u1 : DynLIS.CubeBlock.K3.Up B.lo B.hi s := fun i j h1 h2 h3 h =>
    (hs j (F.row.2 ⟨by omega, h3⟩)).1.2 (up i j (F.row.2 ⟨h1, by omega⟩) (F.row.2 ⟨by omega, h3⟩) h2 ((hs i (F.row.2 ⟨h1, by omega⟩)).1.1 h))
  have u2 : DynLIS.CubeBlock.K3.Down B.lo B.hi t := fun i j h1 h2 h3 h =>
    (ht i (F.row.2 ⟨h1, by omega⟩)).1.2 (down i j (F.row.2 ⟨h1, by omega⟩) (F.row.2 ⟨by omega, h3⟩) h2 ((ht j (F.row.2 ⟨by omega, h3⟩)).1.1 h))
  refine ⟨fun z hz => ?_, ⟨(DynLIS.CubeBlock.K3.first_range _ (by omega)).1, (DynLIS.CubeBlock.K3.last_range _ (by omega)).2⟩,
    both_cost F.rows fun i h1 h2 => ⟨(hs i (F.row.2 ⟨h1, h2⟩)).2, (ht i (F.row.2 ⟨h1, h2⟩)).2⟩⟩
  obtain ⟨h1, h2⟩ := F.row.1 hz
  rw [← both_spec u1 u2 h1 h2, (hs z hz).1, (ht z hz).1]

/-- **On the changed entries**, in the lower state. -/
theorem meets_spec (F : Fr B n κ S) (hM : Rising S M) (hM' : Rising S M') (hE : Edit S M M' A) (H : Rows S K M G p q I) (D : Marks E κ S A α β)
    (k l : ℤ) : let r := meets B I E k l;
    (∀ z, S.Row z → ((∃ x, Sits S M G z x ∧ A z x ∧ k ≤ x ∧ x < l + 1) ↔ r.val.1 ≤ z ∧ z ≤ r.val.2)) ∧ (r.val.1 ≤ r.val.2 → B.lo ≤ r.val.1 ∧ r.val.2 ≤ B.hi) ∧
      r.cost ≤ two n (K + κ) + κ := by
  obtain ⟨up, uq⟩ := ends_up F.good hM H.ends
  obtain ⟨b1, b2, b3⟩ := both_rows (K := K + κ) F (P := Late q α k (l + 1)) (Q := Early p β k (l + 1))
    (s := fun z => do let i ← I z; let a ← E.rows z; return decide (a.1 < i.2 ∧ a.1 ≤ l ∧ k < i.2))
    (t := fun z => do let i ← I z; let a ← E.rows z; return decide (i.1 < a.2 ∧ i.1 ≤ l ∧ k < a.2))
    (fun z hz => by
      have h1 := H.read z hz
      have h2 := D.rows z hz
      simp only [val_bind, val_pure, cost_bind, cost_pure, decide_eq_true_eq, h1.1, h2.1, Late]
      exact ⟨by omega, by omega⟩)
    (fun z hz => by
      have h1 := H.read z hz
      have h2 := D.rows z hz
      simp only [val_bind, val_pure, cost_bind, cost_pure, decide_eq_true_eq, h1.1, h2.1, Early]
      exact ⟨by omega, by omega⟩)
    (fun y z hy hz h => late_up uq D.ends.low hy hz h) (fun y z hy hz h => early_down up D.ends.high hy hz h)
  simp only [meets]
  revert b1 b2 b3
  generalize both B.lo B.hi _ _ = r
  intro b1 b2 b3
  by_cases hk : k ≤ l
  · obtain ⟨h1, h2, h3⟩ := D.hull r.val.1 r.val.2
    simp only [val_bind, cost_bind, ite_eq_left hk]
    refine ⟨fun z hz => ?_, fun h => ?_, by omega⟩
    · by_cases hh : (E.hull r.val.1 r.val.2).val.1 ≤ (E.hull r.val.1 r.val.2).val.2
      · obtain ⟨⟨c1, c2⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩ := h2 hh
        have rx := (hE.sub _ _ hx).1
        have ry := (hE.sub _ _ hy).1
        refine meet_find F.good hM hM' hE H.ends D.ends (by omega) ⟨rx, ?_, x, hx⟩ ⟨ry, ?_, y, hy⟩ (fun z hz h ⟨x, hx⟩ => ?_) hz
        · exact ((b1 _ rx).2 ⟨c1, hh.trans c2⟩).symm
        · exact ((b1 _ ry).2 ⟨c1.trans hh, c2⟩).symm
        · have := (b1 z hz).1 h.symm
          exact h1 z x this.1 this.2 hx
      · refine ⟨fun ⟨x, hx, ax, h⟩ => ?_, fun h => absurd (h.1.trans h.2) hh⟩
        have := (meet_iff F.good H.ends D.ends (by omega) hz).1 ⟨x, hx, ax, h⟩
        have := (b1 z hz).1 this.1.symm
        exact absurd ((h1 z x this.1 this.2 ax).1.trans (h1 z x this.1 this.2 ax).2) hh
    · obtain ⟨⟨c1, c2⟩, -⟩ := h2 h
      omega
  · simp only [val_bind, cost_bind, ite_eq_right hk, val_pure, cost_pure]
    exact ⟨fun z hz => ⟨fun ⟨x, h⟩ => by omega, fun h => by omega⟩, fun h => by omega, by omega⟩

theorem below_spec (F : Fr B n κ S) (hM : Rising S M) (H : Rows S K M G p q I) (D : Marks E κ S A α β) (hk : k ≤ l) : let r := below B I E k l;
    (∀ z, S.Row z → ((∃ x, Sits S M G z x ∧ x < α z ∧ k ≤ x ∧ x < l + 1) ↔ r.val.1 ≤ z ∧ z ≤ r.val.2)) ∧ (B.lo ≤ r.val.1 ∧ r.val.2 ≤ B.hi) ∧
      r.cost ≤ two n (K + κ) := by
  obtain ⟨up, uq⟩ := ends_up F.good hM H.ends
  obtain ⟨b1, b2, b3⟩ := both_rows (K := K + κ) F (P := fun z => k < q z) (Q := Early p α k (l + 1))
    (s := fun z => do let i ← I z; return decide (k < i.2))
    (t := fun z => do let i ← I z; let a ← E.rows z; return decide (i.1 < a.1 ∧ i.1 ≤ l ∧ k < a.1))
    (fun z hz => by
      have h1 := H.read z hz
      simp only [val_bind, val_pure, cost_bind, cost_pure, decide_eq_true_eq, h1.1]
      exact ⟨trivial, by omega⟩)
    (fun z hz => by
      have h1 := H.read z hz
      have h2 := D.rows z hz
      simp only [val_bind, val_pure, cost_bind, cost_pure, decide_eq_true_eq, h1.1, h2.1, Early]
      exact ⟨by omega, by omega⟩)
    (fun y z hy hz h h' => h'.trans_le (uq y z hy hz h)) (fun y z hy hz h => early_down up D.ends.low hy hz h)
  exact ⟨fun z hz => by rw [below_iff F.good H.ends (by omega) hz, and_comm]; exact b1 z hz, b2, b3⟩

theorem above_spec (F : Fr B n κ S) (hM : Rising S M) (H : Rows S K M G p q I) (D : Marks E κ S A α β) (hk : k ≤ l) : let r := above B I E k l;
    (∀ z, S.Row z → ((∃ x, Sits S M G z x ∧ β z ≤ x ∧ k ≤ x ∧ x < l + 1) ↔ r.val.1 ≤ z ∧ z ≤ r.val.2)) ∧ (B.lo ≤ r.val.1 ∧ r.val.2 ≤ B.hi) ∧
      r.cost ≤ two n (K + κ) := by
  obtain ⟨up, uq⟩ := ends_up F.good hM H.ends
  obtain ⟨b1, b2, b3⟩ := both_rows (K := K + κ) F (P := Late q β k (l + 1)) (Q := fun z => p z < l + 1)
    (s := fun z => do let i ← I z; let a ← E.rows z; return decide (a.2 < i.2 ∧ a.2 ≤ l ∧ k < i.2))
    (t := fun z => do let i ← I z; return decide (i.1 ≤ l))
    (fun z hz => by
      have h1 := H.read z hz
      have h2 := D.rows z hz
      simp only [val_bind, val_pure, cost_bind, cost_pure, decide_eq_true_eq, h1.1, h2.1, Late]
      exact ⟨by omega, by omega⟩)
    (fun z hz => by
      have h1 := H.read z hz
      simp only [val_bind, val_pure, cost_bind, cost_pure, decide_eq_true_eq, h1.1]
      exact ⟨by simp only [Int.lt_add_one_iff], by omega⟩)
    (fun y z hy hz h => late_up uq D.ends.high hy hz h) (fun y z hy hz h h' => (up y z hy hz h).trans_lt h')
  exact ⟨fun z hz => by rw [above_iff F.good H.ends (by omega) hz]; exact b1 z hz, b2, b3⟩

end RangeLIS.BelowHalf.Dual
