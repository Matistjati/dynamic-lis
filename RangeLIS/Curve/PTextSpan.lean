import RangeLIS.PaperText.EGeneralTime

/-!
# The text in Lean, §8: the events that concern one term

**Paper:** `lem:general`.

"An event in the slab *concerns* the rectangle if its height lies in `(x₁,z₂]`."  `spanOf P l w`: the points of the span; `clock P l w t`: how many of the first `t` events concern it.
`span_history`: the span with these events alone is a history again, with the clock as its time; so lem:general, which speaks of events in its rectangle, can be used for each term.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open RangeLIS.PaperText RangeLIS.PaperText.E

variable {a b α β l w : ℤ} {S T : ℕ} {P : ℕ → Finset E.Pt}

/-- The points of the span. -/
def spanOf (P : Finset E.Pt) (l w : ℤ) : Finset E.Pt := P.filter fun c => l < c.2 ∧ c.2 ≤ w

/-- The number of the first `t` events that concern the span. -/
def clock (P : ℕ → Finset E.Pt) (l w : ℤ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => clock P l w t + if spanOf (P t) l w = spanOf (P (t + 1)) l w then 0 else 1

theorem clock_le (t : ℕ) : clock P l w t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => unfold clock; split_ifs <;> omega

theorem clock_mono {s t : ℕ} (h : s ≤ t) : clock P l w s ≤ clock P l w t := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact ih.trans (by rw [clock]; exact Nat.le_add_right _ _)

/-- The clock counts the events with a height in `(l,w]`. -/
theorem clock_event {t : ℕ} {c : E.Pt} {add : Bool} (h : IsEvent P t c add) : clock P l w (t + 1) = clock P l w t + if l < c.2 ∧ c.2 ≤ w then 1 else 0 := by
  have key : spanOf (P t) l w = spanOf (P (t + 1)) l w ↔ ¬ (l < c.2 ∧ c.2 ≤ w) := by
    unfold IsEvent at h
    constructor
    · intro e hc
      have := Finset.ext_iff.1 e c
      simp only [spanOf, Finset.mem_filter, hc, and_self, and_true] at this
      split_ifs at h with ha
      · rw [h.2] at this; exact h.1 (this.2 (Finset.mem_insert_self _ _))
      · rw [h.2] at this; exact Finset.notMem_erase c (P t) (this.1 h.1)
    · intro hc
      ext d
      simp only [spanOf, Finset.mem_filter]
      split_ifs at h with ha
      · rw [h.2, Finset.mem_insert]
        exact ⟨fun k => ⟨.inr k.1, k.2⟩, fun k => ⟨k.1.resolve_left fun e => hc (e ▸ k.2), k.2⟩⟩
      · rw [h.2, Finset.mem_erase]
        exact ⟨fun k => ⟨⟨fun e => hc (e ▸ k.2), k.1⟩, k.2⟩, fun k => ⟨k.1.2, k.2⟩⟩
  rw [clock]
  congr 1
  by_cases hc : l < c.2 ∧ c.2 ≤ w
  · rw [if_neg (by rw [key]; exact not_not.2 hc), if_pos hc]
  · rw [if_pos (key.2 hc), if_neg hc]

/-- Between two dates with the same clock the span is the same. -/
theorem span_same {s t : ℕ} (h : s ≤ t) : clock P l w s = clock P l w t → spanOf (P s) l w = spanOf (P t) l w := by
  induction t, h using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ t h ih =>
    intro e
    have m := clock_mono (P := P) (l := l) (w := w) h
    rw [clock] at e
    split_ifs at e with k
    · exact (ih (by omega)).trans k
    · omega

/-- Every step of the clock is an event. -/
theorem clock_step : ∀ (t i : ℕ), i < clock P l w t → ∃ s < t, clock P l w s = i ∧ clock P l w (s + 1) = i + 1
  | 0, i, h => absurd h (Nat.not_lt_zero _)
  | t + 1, i, h => by
    by_cases k : i < clock P l w t
    · obtain ⟨s, h1, h2⟩ := clock_step t i k
      exact ⟨s, h1.trans (Nat.lt_succ_self t), h2⟩
    · refine ⟨t, Nat.lt_succ_self t, ?_⟩
      have e := h
      rw [clock] at e ⊢
      split_ifs at e ⊢ <;> omega

/-- **The span as a history of its own.** -/
theorem span_history (h : History a b α β S T P) (hl : α ≤ l) (hw : w ≤ β) : ∃ Q : ℕ → Finset E.Pt,
    History a b l w S (clock P l w T) Q ∧ (∀ t ≤ T, Q (clock P l w t) = spanOf (P t) l w) ∧ Q 0 = spanOf (P 0) l w := by
  classical
  -- one date for every value of the clock
  have ex : ∀ i ≤ clock P l w T, ∃ t ≤ T, clock P l w t = i := fun i hi => by
    rcases hi.lt_or_eq with k | rfl
    · obtain ⟨s, h1, h2, -⟩ := clock_step T i k; exact ⟨s, h1.le, h2⟩
    · exact ⟨T, le_rfl, rfl⟩
  choose! τ t1 t2 using ex
  have same : ∀ {s t : ℕ}, clock P l w s = clock P l w t → spanOf (P s) l w = spanOf (P t) l w := fun {s t} e => by
    rcases le_total s t with k | k
    · exact span_same k e
    · exact (span_same k e.symm).symm
  have at_ : ∀ t ≤ T, spanOf (P (τ (clock P l w t))) l w = spanOf (P t) l w := fun t ht => same (t2 _ (clock_mono ht))
  refine ⟨fun i => spanOf (P (τ i)) l w, ⟨(clock_le T).trans h.few, fun i hi c hc => ?_, fun i hi c hc d hd e => ?_, fun i hi => ?_⟩, at_, at_ 0 (Nat.zero_le _)⟩
  · obtain ⟨m, k⟩ := Finset.mem_filter.1 hc
    exact ⟨(h.rect _ (t1 i hi) c m).1, k⟩
  · exact h.one _ (t1 i hi) c (Finset.mem_filter.1 hc).1 d (Finset.mem_filter.1 hd).1 e
  · obtain ⟨s, s1, s2, s3⟩ := clock_step T i hi
    have e1 := at_ s s1.le
    have e2 := at_ (s + 1) s1
    rw [s2] at e1; rw [s3] at e2
    rw [e1, e2]
    have ne : spanOf (P s) l w ≠ spanOf (P (s + 1)) l w := fun e => by rw [clock, if_pos e] at s3; omega
    obtain ⟨c, ⟨n, e⟩ | ⟨m, e⟩⟩ := h.step s s1
    · by_cases hc : l < c.2 ∧ c.2 ≤ w
      · exact ⟨c, .inl ⟨fun k => n (Finset.mem_filter.1 k).1, by rw [e]; unfold spanOf; rw [Finset.filter_insert, if_pos hc]⟩⟩
      · exact absurd (by rw [e]; unfold spanOf; rw [Finset.filter_insert, if_neg hc]) ne
    · by_cases hc : l < c.2 ∧ c.2 ≤ w
      · exact ⟨c, .inr ⟨Finset.mem_filter.2 ⟨m, hc⟩, by rw [e]; unfold spanOf; rw [Finset.filter_erase]⟩⟩
      · refine absurd ?_ ne
        rw [e]; unfold spanOf; rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
        exact fun k => hc (Finset.mem_filter.1 k).2

end RangeLIS.Curve.Text
