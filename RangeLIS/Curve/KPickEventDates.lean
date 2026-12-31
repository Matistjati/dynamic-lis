import RangeLIS.Curve.THShifts

/-!
# D4, one event of a high cell: the dates

**Paper:** `lem:high-step`.

| text | here |
|---|---|
| "Every `H` events of the cell", between an event and the adoption that it completes | `wait`: the adoption dates until number `m`, then numbers above the file |
| a layer depends only on the dates of the adoptions that it has seen | `Layer.Good.redate`, `Layer.Bill.redate` |
| the clock `loc = m H + age`: when an adoption is due | `due_not`, `due_now`, `due_past` |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Tall

open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Little (Log)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B κ : ℕ} {I : Place} {q : Plot} {L : Layer A} {F : Flank A} {T T' : ℕ → ℕ} {D m : ℕ}

/-! ### Other dates that agree until the last version -/

theorem Kid.Is.redate {r : Role} {K : Kid A} {s : Script A} (h : K.Is Z W p k κ₀ F T D r s) (e : ∀ i ≤ F.log.size, T' i = T i) : K.Is Z W p k κ₀ F T' D r s :=
  { h with starts := h.starts.trans (List.map_congr_left fun i hi => (e i (by have := List.mem_range.1 hi; omega)).symm) }

theorem Flank.Good.redate {fan : ℕ} (h : F.Good Z W p k κ₀ B fan T D) (hm : StrictMono T') (e : ∀ i ≤ F.log.size, T' i = T i) (d : ∀ i, T' i ≤ D ↔ i ≤ F.log.size) : F.Good Z W p k κ₀ B fan T' D := by
  obtain ⟨ver, l⟩ := h.log
  obtain ⟨G, g1, g2, g3⟩ := h.kids
  refine { h with log := ⟨ver, l.congr hm e fun _ _ => rfl⟩, dates := ⟨(e 0 (Nat.zero_le _)).trans h.dates.1, d⟩, score := fun i hi => ?_, kids := ⟨G, g1, g2, fun r hr => ⟨(g3 r hr).1, (g3 r hr).2.1, fun hq => ?_⟩⟩ }
  · rw [e i hi]; exact h.score i hi
  · obtain ⟨K, s, a, b⟩ := (g3 r hr).2.2 hq
    exact ⟨K, s, a, b.redate e⟩

theorem Flank.Own.redate {N : Num} {P : ℕ} (h : F.Own W N P T κ) (hm : StrictMono T') (e : ∀ i ≤ F.log.size, T' i = T i) : F.Own W N P T' κ := by
  obtain ⟨ver, l, g⟩ := h.prof
  refine { h with prof := ⟨ver, l.congr hm e fun _ _ => rfl, fun i hi => ?_⟩ }
  rw [e i hi]; exact g i hi

theorem Layer.Moved.redate {h : ℕ} {two : Bool} (M : L.Moved W I q T h κ two) (hm : StrictMono T') (e : ∀ i ≤ (L.side two).log.size, T' i = T i) : L.Moved W I q T' h κ two := by
  obtain ⟨ver, l, z, g⟩ := M
  refine ⟨ver, l.congr hm e fun _ _ => rfl, z, fun i hi => ?_⟩
  rw [e i hi.le, e (i + 1) hi]; exact g i hi

/-- **The state of a layer depends only on the dates until its last adoption.** -/
theorem Layer.Good.redate (h : L.Good Z W p k κ₀ B κ I q T D) (hm : StrictMono T') (e : ∀ i ≤ L.two.log.size, T' i = T i) (d : Due T' D L.two.log.size) : L.Good Z W p k κ₀ B κ I q T' D := by
  have s : ∀ two, (L.side two).log.size = L.two.log.size := fun two => by cases two; exacts [h.size, rfl]
  refine { h with legs := fun two => ⟨(h.legs two).1.redate hm (by rw [s]; exact e) (by rw [s]; exact d), (h.legs two).2.redate hm (by rw [s]; exact e)⟩, moved := fun two => (h.moved two).redate hm (by rw [s]; exact e), trees := h.trees.redate hm ?_ }
  rw [← h.trees.size.2]; exact e

theorem Flank.Bill.redate {X : ℕ} (h : F.Bill Z W p k κ₀ T D X) (e : ∀ i ≤ F.log.size, T' i = T i) : F.Bill Z W p k κ₀ T' D X := by
  obtain ⟨s, ⟨G, g1, g2⟩, hX⟩ := h
  refine ⟨s, ⟨G, g1, fun r hr hq => ?_⟩, hX⟩
  obtain ⟨K, a, b⟩ := g2 r hr hq
  exact ⟨K, a, b.redate e⟩

theorem Layer.Bill.redate {X : ℕ} (h : L.Bill Z W p k κ₀ T D X) (hs : L.one.log.size = L.two.log.size) (e : ∀ i ≤ L.two.log.size, T' i = T i) : L.Bill Z W p k κ₀ T' D X := by
  obtain ⟨x, y, a, b, c⟩ := h
  exact ⟨x, y, a.redate (by rw [hs]; exact e), b.redate e, c⟩

/-! ### The dates between an event and its adoption -/

/-- The adoption dates until number `m`; the next one has not come. -/
noncomputable def wait (W : Truth) (I : Place) (q : Plot) (m i : ℕ) : ℕ := if i ≤ m then tms W I q i else W.es.length + 1 + i

theorem wait_mono (hm : StrictMono (tms W I q)) (h : tms W I q m ≤ W.es.length) : StrictMono (wait W I q m) := by
  intro i j hij
  unfold wait
  split_ifs with a b b
  · exact hm hij
  · have := hm.monotone a; omega
  · omega
  · omega

theorem wait_due (hm : StrictMono (tms W I q)) (h : tms W I q m ≤ D) (hD : D ≤ W.es.length) : Due (wait W I q m) D m := by
  intro i
  unfold wait
  split_ifs with a
  · exact ⟨fun _ => a, fun _ => (hm.monotone a).trans h⟩
  · exact ⟨fun x => by omega, fun x => absurd x a⟩

/-! ### The clock -/

section
variable (hD : q.D < D) (hn : D ≤ W.es.length)
include hD hn

/-- The adoption `m` has come, and the clock shows its number. -/
theorem due_past (h : tms W I q m ≤ D - 1) : (home I q).loc W (tms W I q m) = m * q.per ∧ ((home I q).own W (tms W I q m) D).length = (home I q).loc W D - m * q.per := by
  obtain ⟨a, b, -⟩ := tms_first (W := W) (I := I) (q := q) (hD.le.trans hn) (show D - 1 ≤ W.es.length by omega) h
  have c := Place.loc_add (W := W) (I := home I q) a (h.trans (Nat.sub_le _ _))
  exact ⟨b, by rw [c, b]; omega⟩

/-- No adoption is due before the period is full. -/
theorem due_not (hm : StrictMono (tms W I q)) (h : tms W I q m ≤ D - 1) (c : (home I q).loc W D < (m + 1) * q.per) : Due (tms W I q) D m := by
  intro i
  refine ⟨fun x => ?_, fun x => (hm.monotone x).trans (h.trans (Nat.sub_le _ _))⟩
  obtain ⟨a, b, -⟩ := tms_first (W := W) (I := I) (q := q) (hD.le.trans hn) hn x
  have l := Place.loc_mono (W := W) (I := home I q) a x
  rw [b] at l
  have := lt_of_mul_lt_mul_right (l.trans_lt c) (Nat.zero_le _)
  omega

/-- The event that fills the period has the date of the next adoption. -/
theorem due_now (one : ((home I q).own W (D - 1) D).length = 1) (c : (home I q).loc W D = (m + 1) * q.per) : tms W I q (m + 1) = D :=
  tms_eq hD hn c (by have := own_last (W := W) (I := I) hD; omega)

end

end RangeLIS.Curve.Ind.Tall
