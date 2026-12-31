import RangeLIS.Curve.PWin
import RangeLIS.Curve.RLines

/-!
# The runs that meet an interval, and three numbers that a halving does not increase

**Paper:** `lem:frozen`, `lem:group-line`.

A task has the runs that meet its true winners.  If it is split, then the parts together have at most one run more (`meet_split`), and every border of a run is between the frozen winners of at most one part (`cross_split`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open Steps
open RangeLIS.BelowHalf.Store (Splits)

variable {g : ℤ → ℤ} {l h w w' v v' u u' : ℤ} {P : List Piece}

def meet (w w' : ℤ) (P : List Piece) : List Piece := P.filter fun p => decide (p.1 ≤ w' ∧ w ≤ p.2.1)

theorem meetT_spec (w w' : ℤ) (P : List Piece) : (meetT w w' P).val = meet w w' P ∧ (meetT w w' P).cost = P.length + 1 := ⟨rfl, rfl⟩

/-- `P` are adjacent runs of `g` that cover `w … w'`, and each of them meets it. -/
structure Meets (g : ℤ → ℤ) (w w' : ℤ) (P : List Piece) : Prop where
  splits : ∃ l h, Splits g h l P ∧ l ≤ w ∧ w' ≤ h
  each : ∀ p ∈ P, p.1 ≤ w' ∧ w ≤ p.2.1

theorem meet_far : ∀ {P : List Piece} {l : ℤ}, Splits g h l P → w' < l → meet w w' P = [] := by
  intro P l H hw
  unfold meet
  rw [List.filter_eq_nil_iff]
  intro p hp
  have := (splits_mem H p hp).1
  simp only [decide_eq_true_eq]; omega

theorem meet_splits (hw : w ≤ w') (hh : w' ≤ h) : ∀ {P : List Piece} {l : ℤ}, Splits g h l P → l ≤ w' → ∃ l' h', Splits g h' l' (meet w w' P) ∧ (l ≤ l' ∧ l' ≤ max l w) ∧ w' ≤ h'
  | [], l, H, hl => by simp only [Splits] at H; omega
  | r :: P, l, ⟨h1, h2, h3⟩, hl => by
    unfold meet
    by_cases c : w ≤ r.2.1
    · rw [List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; omega)]
      by_cases c' : w' ≤ r.2.1
      · have := meet_far (w := w) h3 (show w' < r.2.1 + 1 by omega)
        unfold meet at this
        rw [this]
        exact ⟨l, r.2.1, ⟨⟨h1.1, h1.2.1, le_rfl⟩, h2, by simp only [Splits]; omega⟩, ⟨le_rfl, le_max_left _ _⟩, c'⟩
      · obtain ⟨l', h', a, b, d⟩ := meet_splits hw hh h3 (by omega)
        obtain rfl : l' = r.2.1 + 1 := by omega
        exact ⟨l, h', ⟨⟨h1.1, h1.2.1, by omega⟩, h2, a⟩, ⟨le_rfl, le_max_left _ _⟩, d⟩
    · rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; omega)]
      obtain ⟨l', h', a, b, d⟩ := meet_splits hw hh h3 (by omega)
      exact ⟨l', h', a, by omega, d⟩

theorem meet_ok (H : Splits g h l P) (h1 : l ≤ w) (h2 : w ≤ w') (h3 : w' ≤ h) : Meets g w w' (meet w w' P) := by
  obtain ⟨l', h', a, b, c⟩ := meet_splits h2 h3 H (by omega)
  exact ⟨⟨l', h', a, by omega, c⟩, fun p hp => by simpa using (List.mem_filter.1 hp).2⟩

theorem Meets.sub (H : Meets g w w' P) (h1 : w ≤ v) (h2 : v ≤ v') (h3 : v' ≤ w') : Meets g v v' (meet v v' P) := by
  obtain ⟨l, h, a, b, c⟩ := H.splits
  exact meet_ok a (b.trans h1) h2 (h3.trans c)

theorem Meets.pos (H : Meets g w w' P) (hw : w ≤ w') : 1 ≤ P.length := by
  obtain ⟨l, h, a, b, c⟩ := H.splits
  obtain ⟨r, hr, -⟩ := splits_cover a w b (hw.trans c)
  exact List.length_pos_of_mem hr

/-- The request of P2 from the runs of a task. -/
theorem Meets.cut (H : Meets g w w' P) (hw : w ≤ w') : Splits g w' w (cutHigh w (cutLow w' P)) := by
  obtain ⟨l, h, a, b, c⟩ := H.splits
  have := cutHigh_splits (q := w) (cutLow_splits c a)
  rwa [max_eq_right b] at this

/-- One run: it has its value on the whole interval. -/
theorem Meets.one {p : Piece} (H : Meets g w w' [p]) (hw : w ≤ w') : (p.1 ≤ w ∧ w' ≤ p.2.1) ∧ ∀ x, p.1 ≤ x → x ≤ p.2.1 → g x = p.2.2 := by
  obtain ⟨l, h, ⟨h1, h2, h3⟩, b, c⟩ := H.splits
  simp only [Splits] at h3
  exact ⟨by omega, fun x a b => h2 x (by omega) b⟩

/-! ### The numbers -/

theorem countP_split {α : Type} {a b c : α → Bool} (h1 : ∀ x, a x = true → c x = true) (h2 : ∀ x, b x = true → c x = true) (h3 : ∀ x, ¬ (a x = true ∧ b x = true)) : ∀ L : List α, L.countP a + L.countP b ≤ L.countP c
  | [] => by simp
  | x :: L => by
    have ih := countP_split h1 h2 h3 L
    have := h1 x; have := h2 x; have := h3 x
    simp only [List.countP_cons]
    split_ifs <;> first | omega | tauto

theorem starts_ends (hv : v ≤ v') : ∀ {P : List Piece} {l : ℤ}, Splits g h l P → P.countP (fun p => decide (p.1 ≤ v)) + P.countP (fun p => decide (v' ≤ p.2.1)) ≤ P.length + 1
  | [], _, _ => by simp
  | r :: P, l, ⟨h1, h2, h3⟩ => by
    have ih := starts_ends hv h3
    have e1 := List.countP_le_length (p := fun p : Piece => decide (v' ≤ p.2.1)) (l := P)
    simp only [List.countP_cons, List.length_cons, decide_eq_true_eq]
    by_cases c : v' ≤ r.2.1
    · have : P.countP (fun p => decide (p.1 ≤ v)) = 0 := by
        rw [List.countP_eq_zero]
        intro p hp
        have := (splits_mem h3 p hp).1
        simp only [decide_eq_true_eq]; omega
      rw [this]; split_ifs <;> omega
    · rw [ite_eq_right c]; split_ifs <;> omega

/-- The two parts of a task have at most one run more than the task. -/
theorem Meets.meet_split (H : Meets g w w' P) (h1 : w ≤ v) (h2 : v ≤ v') (h3 : v' ≤ w') : ((meet w v P).length - 1) + ((meet v' w' P).length - 1) ≤ P.length - 1 := by
  obtain ⟨l, h, a, b, c⟩ := H.splits
  have e := starts_ends h2 a
  have a1 := (H.sub le_rfl h1 (h2.trans h3)).pos h1
  have a2 := (H.sub (h1.trans h2) h3 le_rfl).pos h3
  have b1 : (meet w v P).length ≤ P.countP (fun p => decide (p.1 ≤ v)) := by
    unfold meet; rw [← List.countP_eq_length_filter]
    exact List.countP_mono_left fun p _ hp => by simp only [decide_eq_true_eq] at hp ⊢; exact hp.1
  have b2 : (meet v' w' P).length ≤ P.countP (fun p => decide (v' ≤ p.2.1)) := by
    unfold meet; rw [← List.countP_eq_length_filter]
    exact List.countP_mono_left fun p _ hp => by simp only [decide_eq_true_eq] at hp ⊢; exact hp.2
  omega

/-- The borders of the runs that lie between two places. -/
def crossN (u u' : ℤ) (P : List Piece) : ℕ := P.countP (fun p => decide (u < p.1 ∧ p.1 ≤ u')) + P.countP fun p => decide (u ≤ p.2.1 ∧ p.2.1 < u')

theorem crossN_le (u u' : ℤ) (P : List Piece) : crossN u u' P ≤ 2 * P.length := by
  have h1 := List.countP_le_length (p := fun p : Piece => decide (u < p.1 ∧ p.1 ≤ u')) (l := P)
  have h2 := List.countP_le_length (p := fun p : Piece => decide (u ≤ p.2.1 ∧ p.2.1 < u')) (l := P)
  unfold crossN; omega

theorem cross_split {a b m m' : ℤ} (P : List Piece) (h1 : a ≤ m) (h2 : m ≤ m') (h3 : m' ≤ b) : crossN a m (meet w w' P) + crossN m' b (meet v v' P) ≤ crossN a b P := by
  have s1 : (meet w w' P).Sublist P := List.filter_sublist
  have s2 : (meet v v' P).Sublist P := List.filter_sublist
  have e1 := countP_split (a := fun p : Piece => decide (a < p.1 ∧ p.1 ≤ m)) (b := fun p : Piece => decide (m' < p.1 ∧ p.1 ≤ b)) (c := fun p : Piece => decide (a < p.1 ∧ p.1 ≤ b))
    (fun x hx => by simp only [decide_eq_true_eq] at hx ⊢; omega) (fun x hx => by simp only [decide_eq_true_eq] at hx ⊢; omega) (fun x hx => by simp only [decide_eq_true_eq] at hx; omega) P
  have e2 := countP_split (a := fun p : Piece => decide (a ≤ p.2.1 ∧ p.2.1 < m)) (b := fun p : Piece => decide (m' ≤ p.2.1 ∧ p.2.1 < b)) (c := fun p : Piece => decide (a ≤ p.2.1 ∧ p.2.1 < b))
    (fun x hx => by simp only [decide_eq_true_eq] at hx ⊢; omega) (fun x hx => by simp only [decide_eq_true_eq] at hx ⊢; omega) (fun x hx => by simp only [decide_eq_true_eq] at hx; omega) P
  have a1 := s1.countP_le (p := fun p : Piece => decide (a < p.1 ∧ p.1 ≤ m))
  have a2 := s1.countP_le (p := fun p : Piece => decide (a ≤ p.2.1 ∧ p.2.1 < m))
  have a3 := s2.countP_le (p := fun p : Piece => decide (m' < p.1 ∧ p.1 ≤ b))
  have a4 := s2.countP_le (p := fun p : Piece => decide (m' ≤ p.2.1 ∧ p.2.1 < b))
  unfold crossN; omega

/-- Different sides of a run: one of its borders is between the places. -/
theorem cross_pos {p : Piece} (hp : p.1 ≤ p.2.1) (h : u ≤ u') (hs : side p u ≠ side p u') : 1 ≤ crossN u u' [p] := by
  unfold side at hs
  unfold crossN
  simp only [List.countP_singleton, decide_eq_true_eq]
  split_ifs at hs ⊢ <;> first | omega | tauto

end RangeLIS.Curve.Pass
