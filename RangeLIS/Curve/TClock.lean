import RangeLIS.Curve.ITerms
import RangeLIS.Curve.TAcross

/-!
# The clock of a group and the dates of the file

**Paper:** `lem:regions`.

T4 and T5 count the events of one group; T1–T3 and the terms use the dates of the file (`ITruth.lean`).
* `date_spec`: the date of a clock reading is a date of the life with this reading; `date_mono`, `date_le`.
* `Shows.raw`: the raw score at a date is the one of the history at its clock reading.
* `Shows.count_evs`: the events on a span between two dates, counted in the file, are those counted on the clock.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open RangeLIS.PaperText.Below (Ev evsAt)

variable {W : Truth} {I : Place} {G : History} {now : ℕ}

namespace Place

theorem own_one (u : ℕ) : (I.own W u (u + 1)).length ≤ 1 := by
  refine (List.length_filter_le _ _).trans ?_
  have : ((W.es.take (u + 1)).drop u).length ≤ 1 := by rw [List.length_drop, List.length_take]; omega
  unfold evsAt; split_ifs
  · rwa [List.length_map]
  · exact this

theorem own_self (u : ℕ) : I.own W u u = [] := by
  have : (W.es.take u).drop u = [] := List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
  unfold own evsAt; split_ifs <;> simp [this]

/-- The clock takes every value. -/
theorem loc_takes {s : ℕ} : ∀ {D : ℕ}, I.D₀ ≤ D → s ≤ I.loc W D → ∃ t, I.D₀ ≤ t ∧ t ≤ D ∧ I.loc W t = s := by
  intro D hD
  induction D, hD using Nat.le_induction with
  | base => exact fun h => ⟨I.D₀, le_rfl, le_rfl, by rw [loc_birth] at h ⊢; omega⟩
  | succ D hD ih =>
    intro h
    by_cases c : s ≤ I.loc W D
    · obtain ⟨t, h1, h2, h3⟩ := ih c
      exact ⟨t, h1, h2.trans (Nat.le_succ _), h3⟩
    · have a1 : I.loc W (D + 1) = I.loc W D + (I.own W D (D + 1)).length := loc_add hD (Nat.le_succ D)
      have a2 := own_one (W := W) (I := I) D
      exact ⟨D + 1, hD.trans (Nat.le_succ _), le_rfl, by omega⟩

/-- **The date of a reading of the clock.** -/
theorem date_spec {s D : ℕ} (hD : I.D₀ ≤ D) (h : s ≤ I.loc W D) : I.D₀ ≤ I.date W s ∧ I.date W s ≤ D ∧ I.loc W (I.date W s) = s := by
  obtain ⟨t, h1, h2, h3⟩ := loc_takes hD h
  have m : I.date W s ∈ {D | I.D₀ ≤ D ∧ I.loc W D = s} := Nat.sInf_mem ⟨t, h1, h3⟩
  exact ⟨m.1, (Nat.sInf_le (⟨h1, h3⟩ : t ∈ {D | I.D₀ ≤ D ∧ I.loc W D = s})).trans h2, m.2⟩

/-- The first date with the reading of `t` is not after `t`. -/
theorem date_le {s t : ℕ} (ht : I.D₀ ≤ t) (h : s ≤ I.loc W t) : I.date W s ≤ t := (date_spec ht h).2.1

theorem date_mono {s s' D : ℕ} (hD : I.D₀ ≤ D) (h : s ≤ s') (h' : s' ≤ I.loc W D) : I.date W s ≤ I.date W s' := by
  obtain ⟨a1, a2, a3⟩ := date_spec hD (h.trans h')
  obtain ⟨b1, b2, b3⟩ := date_spec hD h'
  exact date_le b1 (by rw [b3]; exact h)

theorem date_birth : I.date W 0 = I.D₀ := by
  obtain ⟨a1, a2, a3⟩ := date_spec (W := W) (I := I) le_rfl (Nat.zero_le (I.loc W I.D₀))
  exact le_antisymm a2 a1

/-- The events on a span, date by date, are those between the two dates. -/
theorem evs_seen (b : Box) {u t : ℕ} (h : u ≤ t) : evs (I.seen W b) u t = ((I.own W u t).filter fun v => decide (b.Sees v.c.2)).length := by
  induction t, h using Nat.le_induction with
  | base => rw [own_self]; simp [evs]
  | succ t h ih =>
    rw [own_split h (Nat.le_succ t), List.filter_append, List.length_append, ← ih, ← evs_add _ h (Nat.le_succ t)]
    congr 1
    simp [evs, seen]

end Place

theorem Shows.raw (h : Shows W I G now) {t : ℕ} (h1 : I.D₀ ≤ t) (h2 : t ≤ now) {x j : ℤ} (hx : I.d ≤ x ∧ x ≤ j ∧ j ≤ I.e) : I.score W t x j = G.T (I.loc W t) x j := (h.score t h1 h2 x j hx.1 hx.2.1 hx.2.2).symm

/-- **The events on the span of a term or a region**, in the file and on the clock. -/
theorem Shows.count_evs (h : Shows W I G now) {b : Box} (hb : I.d ≤ b.r₁ ∧ b.c₂ ≤ I.e) {u t : ℕ} (h1 : I.D₀ ≤ u) (h2 : u ≤ t) (h3 : t ≤ now) : evs (I.seen W b) u t = G.count b (I.loc W u) (I.loc W t) := by
  rw [h.count_loc hb h1 h2 h3, Place.evs_seen b h2]
  unfold Place.own
  rw [List.filter_filter]
  congr 1
  refine List.filter_congr fun v _ => ?_
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  unfold Box.Sees PaperText.Below.Ev.InBox
  omega

end RangeLIS.Curve.Ind
