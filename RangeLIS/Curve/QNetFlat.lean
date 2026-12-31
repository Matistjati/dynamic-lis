import RangeLIS.Curve.QNetStatements

/-!
# P6, physical sources: the height of a least path at a cut

**Paper:** `lem:row-screen`, `cor:row-long`.

`At P v c z j x`: `x` is the least height at the cut `c` of an optimal path from the source `v` to the exit `j` at the cut `z`.  It does not depend on the other cuts:

* `At.comp`: least predecessors, taken cut by cut, give it ("consistency", S1);
* `At.mono`: it is ordered in the source and in the exit ("It is still ordered by S1 on physical cuts, irrespective of how those paths were found");
* `hgt`: this height as a function; at `z` itself it is `j`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Net

open RangeLIS.PaperText.Below (ch tr OneEach SlotInj ch_monge ch_tr_split ch_tr_join)
open RangeLIS.Curve.High (First Best exists_first)

/-- A point of the plane. -/
abbrev Dot := PaperText.Below.Pt

variable {P : Finset Dot} {v v' : Dot} {a b c c' z j j' x x' y : ℤ}

/-- The score of the source `v` through the height `x` at the cut `c`. -/
def aim (P : Finset Dot) (v : Dot) (c z j : ℤ) : ℤ → ℤ := fun x => (ch P v (c, x) : ℤ) + tr P c z x j

def At (P : Finset Dot) (v : Dot) (c z j x : ℤ) : Prop := First v.2 j (aim P v c z j) x

theorem aim_le (hP : SlotInj P) (h1 : v.1 ≤ c) (h2 : c ≤ z) (h3 : v.2 ≤ x) (h4 : x ≤ j) : aim P v c z j x ≤ ch P v (z, j) := by
  have := ch_tr_join hP h1 h2 h3 h4
  unfold aim; exact_mod_cast this

theorem best_at (hP : SlotInj P) (h1 : v.1 ≤ c) (h2 : c ≤ z) : Best v.2 j (aim P v c z j) x ↔ (v.2 ≤ x ∧ x ≤ j) ∧ aim P v c z j x = ch P v (z, j) := by
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, le_antisymm (aim_le hP h1 h2 hx.1 hx.2) ?_⟩
    obtain ⟨s, s1, s2, e⟩ := ch_tr_split hP h1 h2 (hx.1.trans hx.2)
    have := h s s1 s2
    rw [e]; refine le_trans (le_of_eq ?_) this
    unfold aim; push_cast; rfl
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun y h3 h4 => h ▸ aim_le hP h1 h2 h3 h4⟩

theorem At.range (h : At P v c z j x) : v.2 ≤ x ∧ x ≤ j := h.1.1

theorem at_exists (P : Finset Dot) (c z : ℤ) (h : v.2 ≤ j) : ∃ x, At P v c z j x := exists_first h _

theorem At.unique (h : At P v c z j x) (h' : At P v c z j y) : x = y := First.unique h h'
where First.unique {lo hi : ℤ} {f : ℤ → ℤ} {x y : ℤ} (h : First lo hi f x) (h' : First lo hi f y) : x = y := le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)

/-- "S1 gives consistency and order of all coincident cuts": sources ordered by increasing height and decreasing slot, and ordered exits, have ordered heights at every cut. -/
theorem At.mono (hP : SlotInj P) (hv : v.2 ≤ v'.2 ∧ v'.1 ≤ v.1) (hj : j ≤ j') (h1 : v.1 ≤ c) (h2 : c ≤ z) (h : At P v c z j x) (h' : At P v' c z j' x') : x ≤ x' := by
  by_contra hc
  rw [not_le] at hc
  have r := h.range; have r' := h'.range
  -- `x'` for the first pair, `x` for the second
  have m1 := ch_monge hP (u := v) (u' := v') (v := (c, x')) (v' := (c, x)) hv.2 hv.1 le_rfl hc.le ⟨hv.2.trans h1, r'.1⟩ ⟨h1, r.1⟩
  have m2 := ch_monge hP (u := (c, x')) (u' := (c, x)) (v := (z, j)) (v' := (z, j')) le_rfl hc.le le_rfl hj ⟨h2, r.2⟩ ⟨h2, r'.2⟩
  have b' := h'.1.2 x (hv.1.trans r'.1 |>.trans hc.le |> fun _ => r'.1.trans hc.le) (r.2.trans hj)
  have b := h.1.2 x' (hv.1.trans r'.1) (hc.le.trans r.2)
  have e : aim P v c z j x' = aim P v c z j x := by
    refine le_antisymm b ?_
    unfold aim tr at *
    zify at m1 m2
    linarith
  exact absurd (h.2 x' ⟨⟨hv.1.trans r'.1, hc.le.trans r.2⟩, fun y h3 h4 => e ▸ h.1.2 y h3 h4⟩) (not_le.2 hc)

/-- **Least predecessors compose**: from the cut `z` to `b`, and from `b` to `a`. -/
theorem At.comp (hP : SlotInj P) (h1 : v.1 ≤ a) (h2 : a ≤ b) (h3 : b ≤ z) (h : At P v b z j y) (h' : At P v a b y x) : At P v a z j x := by
  have r := h.range; have r' := h'.range
  have e := ((best_at hP (h1.trans h2) h3).1 h.1).2
  have e' := ((best_at hP h1 h2).1 h'.1).2
  refine ⟨(best_at hP h1 (h2.trans h3)).2 ⟨⟨r'.1, r'.2.trans r.2⟩, le_antisymm (aim_le hP h1 (h2.trans h3) r'.1 (r'.2.trans r.2)) ?_⟩, fun x₁ hb => ?_⟩
  · have := ch_tr_join hP (v := (a, x)) (a := b) (b := z) h2 h3 r'.2 r.2
    unfold aim tr at *
    zify at this
    linarith
  · obtain ⟨hx, e₁⟩ := (best_at hP h1 (h2.trans h3)).1 hb
    obtain ⟨y₁, s1, s2, s3⟩ := ch_tr_split hP (v := (a, x₁)) (a := b) (b := z) h2 h3 hx.2
    have q1 := ch_tr_join hP (v := v) (a := a) (b := b) h1 h2 hx.1 s1
    have q2 := ch_tr_join hP (v := v) (a := b) (b := z) (h1.trans h2) h3 (hx.1.trans s1) s2
    have f1 : y ≤ y₁ := h.2 y₁ ((best_at hP (h1.trans h2) h3).2 ⟨⟨hx.1.trans s1, s2⟩, by
      unfold aim tr at *; zify at s3 q1 q2; linarith⟩)
    have f2 : Best v.2 y₁ (aim P v a b y₁) x₁ := (best_at hP h1 h2).2 ⟨⟨hx.1, s1⟩, by
      unfold aim tr at *; zify at s3 q1 q2; linarith⟩
    obtain ⟨x₂, g⟩ := at_exists (v := v) P a b (hx.1.trans s1)
    exact (h'.mono hP ⟨le_rfl, le_rfl⟩ f1 h1 h2 g).trans (g.2 _ f2)

/-! ### The height as a function -/

open Classical in
/-- The height at the cut `c`; at the last cut the exit itself. -/
noncomputable def hgt (P : Finset Dot) (v : Dot) (z j c : ℤ) : ℤ := if c = z then j else if h : ∃ x, At P v c z j x then h.choose else j

theorem hgt_last : hgt P v z j z = j := if_pos rfl

theorem hgt_at (hj : v.2 ≤ j) (hc : c ≠ z) : At P v c z j (hgt P v z j c) := by
  have h := at_exists (v := v) P c z hj
  unfold hgt
  rw [if_neg hc, dif_pos h]
  exact h.choose_spec

theorem At.eq_hgt (h : At P v c z j x) (hc : c ≠ z) : x = hgt P v z j c := h.unique (hgt_at (h.range.1.trans h.range.2) hc)

theorem hgt_range (hj : v.2 ≤ j) : v.2 ≤ hgt P v z j c ∧ hgt P v z j c ≤ j := by
  by_cases hc : c = z
  · rw [hc, hgt_last]; exact ⟨hj, le_rfl⟩
  · exact (hgt_at hj hc).range

/-- Every step between two cuts is a least predecessor. -/
theorem hgt_step (hP : SlotInj P) (hj : v.2 ≤ j) (h1 : v.1 ≤ c) (h2 : c ≤ c') (h3 : c' ≤ z) (hc : c ≠ z) : At P v c c' (hgt P v z j c') (hgt P v z j c) := by
  by_cases hc' : c' = z
  · subst hc'; rw [hgt_last]; exact hgt_at hj hc
  · obtain ⟨x, hx⟩ := at_exists (v := v) P c c' (hgt_range (P := P) (z := z) (c := c') hj).1
    rwa [← ((hgt_at hj hc').comp hP h1 h2 h3 hx).eq_hgt hc]

theorem hgt_mono (hP : SlotInj P) (hv : v.2 ≤ v'.2 ∧ v'.1 ≤ v.1) (hj : j ≤ j') (h1 : v.2 ≤ j) (h1' : v'.2 ≤ j') (h2 : v.1 ≤ c) (h3 : c ≤ z) : hgt P v z j c ≤ hgt P v' z j' c := by
  by_cases hc : c = z
  · rw [hc, hgt_last, hgt_last]; exact hj
  · exact (hgt_at h1 hc).mono hP hv hj h2 h3 (hgt_at h1' hc)

/-! ### The visits of a route -/

/-- **What the records of P5 say**: on a route of nonempty slabs every entrance and every exit is the height of the least path at that cut. -/
theorem way_heights {ν : Type} (hP : SlotInj P) (hj : v.2 ≤ j) : ∀ (A : List (Visit ν)) {c : ℤ}, v.1 ≤ c → Linked c (A.map Visit.role) z → Joint A j → (∀ w ∈ A, w.role.x < w.role.y) →
    (∀ w ∈ A, At P v w.role.x w.role.y w.j w.x) → c ≤ z ∧ ∀ w ∈ A, (c ≤ w.role.x ∧ w.role.y ≤ z) ∧ w.x = hgt P v z j w.role.x ∧ w.j = hgt P v z j w.role.y
  | [], _, _, h, _, _, _ => ⟨le_of_eq h, fun _ h => absurd h List.not_mem_nil⟩
  | [w], c, h1, h2, h3, h4, h5 => by
    obtain ⟨⟨e1, _⟩, e3⟩ := h2
    have e3 : w.role.y = z := e3
    have e4 : w.j = j := h3
    have s := h4 w List.mem_cons_self
    refine ⟨by omega, fun w' hw' => ?_⟩
    rw [List.mem_singleton] at hw'
    subst hw'
    have a := h5 w' List.mem_cons_self
    rw [e3, e4] at a
    exact ⟨⟨by omega, by omega⟩, a.eq_hgt (by omega), by rw [e3, e4, hgt_last]⟩
  | w :: w₁ :: A, c, h1, h2, h3, h4, h5 => by
    obtain ⟨⟨e1, _⟩, e3⟩ := h2
    have s := h4 w List.mem_cons_self
    have s1 := h4 w₁ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨i1, i2⟩ := way_heights hP hj (w₁ :: A) (c := w.role.y) (by omega) e3 h3.2 (fun w' hw' => h4 w' (List.mem_cons_of_mem _ hw')) fun w' hw' => h5 w' (List.mem_cons_of_mem _ hw')
    have e4 : w₁.role.x = w.role.y := e3.1.1
    obtain ⟨k1, k2, -⟩ := i2 w₁ List.mem_cons_self
    refine ⟨by omega, fun w' hw' => ?_⟩
    rcases List.mem_cons.1 hw' with rfl | hw'
    · have ne : w'.role.y ≠ z := by omega
      have ex : w'.j = hgt P v z j w'.role.y := by rw [h3.1, k2, e4]
      have a := h5 w' List.mem_cons_self
      have b := hgt_at (P := P) hj ne
      rw [← ex] at b
      exact ⟨⟨by omega, by omega⟩, (b.comp hP (by omega) s.le (by omega) a).eq_hgt (by omega), ex⟩
    · obtain ⟨q1, q2⟩ := i2 w' hw'
      exact ⟨⟨by omega, q1.2⟩, q2⟩

end RangeLIS.Curve.Net
