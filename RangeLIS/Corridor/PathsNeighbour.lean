module

public import RangeLIS.Corridor.PathsRow

/-!
# Rows between two neighbours

A neighbour is the canonical path of an earlier or a later request (`NbLeft`, `NbRight`) or the grid end.
-/

@[expose] public section

namespace RangeLIS.Corridor

/-- The first height of the row at boundary `t`, for the start `x`, the box `b` and the left neighbour `p`. -/
def rowLo (k : ℕ) (p : ℕ → ℕ) (b : Box) (x t : ℕ) : ℕ :=
  if t = 0 then x else if t = k then max (max (p t) x) b.z0 else max (p t) x

/-- The last height of the row at boundary `t`, for the right neighbour `p'`. -/
def rowHi (p' : ℕ → ℕ) (b : Box) (x t : ℕ) : ℕ := if t = 0 then x else min (p' t) b.z1

/-- `p` is the grid end `0`, or the canonical path of a request before `(b, β, x)`. -/
def NbLeft (A : ℕ → ℕ → ℕ → ℤ) (k : ℕ) (P : ℕ → ℕ → ℕ → ℤ) (β : ℕ → ℤ) (b : Box) (x : ℕ) (p : ℕ → ℕ) : Prop :=
  (∀ t ≤ k, p t = 0) ∨ ∃ (β₁ : ℕ → ℤ) (b₁ : Box) (y : ℕ), LeftOf b₁ β₁ b β ∧ y ≤ x ∧ Canon A k P β₁ b₁ p y

/-- `p'` is the grid end `n`, or the canonical path of a request after `(b, β, x)`. -/
def NbRight (A : ℕ → ℕ → ℕ → ℤ) (k : ℕ) (P : ℕ → ℕ → ℕ → ℤ) (β : ℕ → ℤ) (b : Box) (n x : ℕ) (p' : ℕ → ℕ) : Prop :=
  (∀ t ≤ k, p' t = n) ∨
    ∃ (β₂ : ℕ → ℤ) (b₂ : Box) (y : ℕ), b₂.Good ∧ LeftOf b β b₂ β₂ ∧ x ≤ y ∧ y ≤ b₂.x1 ∧ Canon A k P β₂ b₂ p' y

section
variable {A P : ℕ → ℕ → ℕ → ℤ} {k n x : ℕ} {β : ℕ → ℤ} {b : Box} {p p' : ℕ → ℕ}

theorem NbLeft.mono (h : NbLeft A k P β b x p) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) : p i ≤ p j := by
  rcases h with h | ⟨_, _, _, _, _, h⟩
  · rw [h i (hij.trans hj), h j hj]
  · exact h.isPath.le_of_le hij hj

theorem NbRight.mono (h : NbRight A k P β b n x p') {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) : p' i ≤ p' j := by
  rcases h with h | ⟨_, _, _, _, _, _, _, h⟩
  · rw [h i (hij.trans hj), h j hj]
  · exact h.isPath.le_of_le hij hj

/-- The left neighbour is below the canonical path. -/
theorem NbLeft.le_canon (h : NbLeft A k P β b x p) (hk : 1 ≤ k) (hA : ∀ t < k, IsTransfer (A t))
    (hP : ∀ t, 1 ≤ t → t ≤ k → IsTransfer (P t)) {q : ℕ → ℕ} (hq : Canon A k P β b q x) : ∀ t ≤ k, p t ≤ q t := by
  intro t ht
  rcases h with h | ⟨β₁, b₁, y, h1, h2, h⟩
  · rw [h t ht]; exact Nat.zero_le _
  · induction ht using Nat.decreasingInduction with
    | self => exact last_mono (hP k hk le_rfl) h1 h2 h.2.1 hq.2.1
    | of_succ t ht ih =>
      rcases Nat.eq_zero_or_pos t with rfl | h0
      · rw [h.1, hq.1]; exact h2
      · exact split_mono (hP t h0 ht.le) (hA t ht) h2 ih (h.2.2 t h0 ht) (hq.2.2 t h0 ht)

/-- The canonical path is below the right neighbour. -/
theorem NbRight.canon_le (h : NbRight A k P β b n x p') (hk : 1 ≤ k) (hA : ∀ t < k, IsTransfer (A t))
    (hP : ∀ t, 1 ≤ t → t ≤ k → IsTransfer (P t)) (hn : b.z1 ≤ n) {q : ℕ → ℕ} (hq : Canon A k P β b q x) :
    ∀ t ≤ k, q t ≤ p' t := by
  intro t ht
  rcases h with h | ⟨β₂, b₂, y, _, h1, h2, _, h⟩
  · rw [h t ht]; exact ((hq.isPath.le_of_le ht le_rfl).trans hq.2.1.1.2).trans hn
  · induction ht using Nat.decreasingInduction with
    | self => exact last_mono (hP k hk le_rfl) h1 h2 hq.2.1 h.2.1
    | of_succ t ht ih =>
      rcases Nat.eq_zero_or_pos t with rfl | h0
      · rw [h.1, hq.1]; exact h2
      · exact split_mono (hP t h0 ht.le) (hA t ht) h2 ih (hq.2.2 t h0 ht) (h.2.2 t h0 ht)

/-- Every request has a canonical path. -/
theorem exists_canon (A P : ℕ → ℕ → ℕ → ℤ) (k : ℕ) (β : ℕ → ℤ) (b : Box) (x : ℕ) (hb : max x b.z0 ≤ b.z1) (hk : 1 ≤ k) :
    ∃ q, Canon A k P β b q x := by
  obtain ⟨e, he⟩ := exists_isLeast (fun z => P k x z + β z) hb
  have key : ∀ m ≤ k, ∃ q : ℕ → ℕ, q k = e ∧ (∀ t, m ≤ t → t ≤ k → x ≤ q t) ∧
      ∀ t, m ≤ t → 1 ≤ t → t < k → IsGreatest (fun s => P t x s + A t s (q (t + 1))) x (q (t + 1)) (q t) := by
    intro m hm
    induction hm using Nat.decreasingInduction with
    | self =>
      exact ⟨fun _ => e, rfl, fun _ _ _ => (le_max_left _ _).trans he.1.1, fun t h1 _ h2 => by omega⟩
    | of_succ m hm ih =>
      obtain ⟨q, q1, q2, q3⟩ := ih
      obtain ⟨g, hg⟩ := exists_isGreatest (fun s => P m x s + A m s (q (m + 1))) (q2 (m + 1) le_rfl hm)
      refine ⟨fun i => if i = m then g else q i, by simp [hm.ne', q1], fun t h1 h2 => ?_, fun t h1 h2 h3 => ?_⟩
      · by_cases h : t = m
        · simpa [h] using hg.1.1
        · simpa [h] using q2 t (by omega) h2
      · by_cases h : t = m
        · subst h; simpa using hg
        · have h4 : t + 1 ≠ m := by omega
          simpa [h, h4] using q3 t (by omega) h2 h3
  obtain ⟨q, q1, _, q3⟩ := key 0 (Nat.zero_le k)
  have hk0 : k ≠ 0 := by omega
  refine ⟨fun i => if i = 0 then x else q i, by simp, by simpa [hk0, q1] using he, fun t h1 h2 => ?_⟩
  have h3 : t ≠ 0 := by omega
  simpa [h3] using q3 t (Nat.zero_le t) h1 h2

/-- The canonical path of the request runs inside the rows. -/
theorem canon_mem_row (hk : 1 ≤ k) (hA : ∀ t < k, IsTransfer (A t)) (hP : ∀ t, 1 ≤ t → t ≤ k → IsTransfer (P t))
    (hn : b.z1 ≤ n) (hl : NbLeft A k P β b x p) (hr : NbRight A k P β b n x p') {q : ℕ → ℕ} (hq : Canon A k P β b q x) :
    ∀ t ≤ k, rowLo k p b x t ≤ q t ∧ q t ≤ rowHi p' b x t := by
  intro t ht
  rcases Nat.eq_zero_or_pos t with rfl | h0
  · simp [rowLo, rowHi, hq.1]
  have h1 := hl.le_canon hk hA hP hq t ht
  have h2 := hr.canon_le hk hA hP hn hq t ht
  have h3 := hq.low ht
  have h4 := (hq.isPath.le_of_le ht le_rfl).trans hq.2.1.1.2
  have h5 := hq.2.1.1.1
  have h6 : t ≠ 0 := by omega
  refine ⟨?_, by simp only [rowHi, h6, ite_false]; exact le_min h2 h4⟩
  simp only [rowLo, h6, ite_false]
  split_ifs with h7
  · subst h7; exact max_le (max_le h1 h3) ((le_max_right _ _).trans h5)
  · exact max_le h1 h3

/-- No row is empty. -/
theorem rowLo_le_rowHi (hk : 1 ≤ k) (hA : ∀ t < k, IsTransfer (A t)) (hP : ∀ t, 1 ≤ t → t ≤ k → IsTransfer (P t))
    (hb : b.Good) (hx : x ≤ b.x1) (hn : b.z1 ≤ n) (hl : NbLeft A k P β b x p) (hr : NbRight A k P β b n x p') :
    ∀ t ≤ k, rowLo k p b x t ≤ rowHi p' b x t := by
  obtain ⟨q, hq⟩ := exists_canon A P k β b x (max_le (hx.trans hb.2.2.2) hb.2.1) hk
  intro t ht
  have := canon_mem_row hk hA hP hn hl hr hq t ht
  exact this.1.trans this.2

/-- The first heights are nondecreasing along the path. -/
theorem rowLo_mono (hl : NbLeft A k P β b x p) : ∀ t < k, rowLo k p b x t ≤ rowLo k p b x (t + 1) := by
  intro t ht
  have h1 : p t ≤ p (t + 1) := hl.mono (Nat.le_succ t) ht
  have h2 : t ≠ k := by omega
  simp only [rowLo, h2, Nat.succ_ne_zero, ite_false]
  split_ifs <;> omega

/-- The last heights are nondecreasing along the path. -/
theorem rowHi_mono (hk : 1 ≤ k) (hA : ∀ t < k, IsTransfer (A t)) (hP : ∀ t, 1 ≤ t → t ≤ k → IsTransfer (P t))
    (hb : b.Good) (hx : x ≤ b.x1) (hn : b.z1 ≤ n) (hr : NbRight A k P β b n x p') :
    ∀ t < k, rowHi p' b x t ≤ rowHi p' b x (t + 1) := by
  intro t ht
  rcases Nat.eq_zero_or_pos t with rfl | h0
  · obtain ⟨q, hq⟩ := exists_canon A P k β b x (max_le (hx.trans hb.2.2.2) hb.2.1) hk
    have := canon_mem_row hk hA hP hn (p := fun _ => 0) (Or.inl fun _ _ => rfl) hr hq (0 + 1) ht
    exact (show rowHi p' b x 0 = x from rfl).trans_le ((hq.low ht).trans this.2)
  · have h1 : p' t ≤ p' (t + 1) := hr.mono (Nat.le_succ t) ht
    have h2 : t ≠ 0 := by omega
    simp only [rowHi, h2, Nat.succ_ne_zero, ite_false]
    exact min_le_min_right _ h1

/-- **The restriction loses no optimum**, also when a neighbour is missing. -/
theorem neighbour_rows (hA : ∀ t < k, IsTransfer (A t)) (hP : ∀ t, 1 ≤ t → t ≤ k → IsTransfer (P t)) (hn : b.z1 ≤ n)
    (hl : NbLeft A k P β b x p) (hr : NbRight A k P β b n x p') : KeepRows A k P x (rowLo k p b x) (rowHi p' b x) := by
  refine ⟨by simp [rowLo, rowHi], fun t _ => ?_, fun t h1 ht z s hz hz' hs => ?_⟩
  · simp only [rowLo]; split_ifs <;> omega
  have h2 : t ≠ 0 := by omega
  have h3 : t ≠ k := by omega
  have hz1 : p (t + 1) ≤ z := le_trans (by simp only [rowLo, Nat.succ_ne_zero, ite_false]; split_ifs <;> omega) hz
  simp only [rowHi, Nat.succ_ne_zero, ite_false] at hz'
  simp only [rowLo, rowHi, h2, h3, ite_false]
  have hs2 := hs.1.2
  refine ⟨max_le ?_ hs.1.1, le_min ?_ (by omega)⟩
  · rcases hl with h | ⟨_, _, y, _, h4, h⟩
    · rw [h t ht.le]; exact Nat.zero_le _
    · exact split_mono (hP t h1 ht.le) (hA t ht) h4 hz1 (h.2.2 t h1 ht) hs
  · rcases hr with h | ⟨_, _, y, _, _, h4, _, h⟩
    · rw [h t ht.le]; omega
    · exact split_mono (hP t h1 ht.le) (hA t ht) h4 (by omega) hs (h.2.2 t h1 ht)

end

end RangeLIS.Corridor
