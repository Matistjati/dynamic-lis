import RangeLIS.Curve.WCCount

/-!
# Sums over the refreshes of a term and over the terms of a generation

**Paper:** `lem:layer-solvers`.

* `steps_sum`: **a term refreshes only what has changed since its last reference**: with the reference date `R`, which only grows, the intervals between two references are disjoint; so the events in them are counted once.
* `terms_count`: an event of a generation is seen by at most `w` of its terms.
* `terms_touch`: "Nonuniform changes straddle at least one original boundary and have polylogarithmic incidence": the changes that begin or end inside the rows of a term, over all terms of a generation.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind

variable {G : History} {w : ℕ}

/-- The intervals between two references are disjoint. -/
theorem steps_sum (f R : ℕ → ℕ) (hR : Monotone R) (b : ℕ) : ∀ t, b ≤ t → ∑ D ∈ Finset.Ico b t, ∑ u ∈ Finset.Ico (R D) (R (D + 1)), f u = ∑ u ∈ Finset.Ico (R b) (R t), f u := by
  refine Nat.le_induction (by simp) fun t ht ih => ?_
  rw [Finset.sum_Ico_succ_top ht, ih, Finset.sum_Ico_consecutive _ (hR ht) (hR (Nat.le_succ t))]

/-- **The refreshes of one term**: at each event of its span at most `a`, and at a new reference at most `c` for each event since the last one. -/
theorem refresh_sum {f R p : ℕ → ℕ} (hR : Monotone R) {a c b t : ℕ} (hbt : b ≤ t) (hb : b ≤ R b) (ht : R t ≤ t) (hp : ∀ D, b ≤ D → D < t → p D ≤ a * f D + c * ∑ u ∈ Finset.Ico (R D) (R (D + 1)), f u) :
    ∑ D ∈ Finset.Ico b t, p D ≤ (a + c) * ∑ u ∈ Finset.Ico b t, f u := by
  calc ∑ D ∈ Finset.Ico b t, p D ≤ ∑ D ∈ Finset.Ico b t, (a * f D + c * ∑ u ∈ Finset.Ico (R D) (R (D + 1)), f u) := Finset.sum_le_sum fun D hD => hp D (Finset.mem_Ico.1 hD).1 (Finset.mem_Ico.1 hD).2
    _ = a * ∑ D ∈ Finset.Ico b t, f D + c * ∑ u ∈ Finset.Ico (R b) (R t), f u := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, steps_sum f R hR b t hbt]
    _ ≤ a * ∑ D ∈ Finset.Ico b t, f D + c * ∑ u ∈ Finset.Ico b t, f u := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico hb ht))) _
    _ = _ := by ring

/-- An event of a generation is seen by few of its terms, and by none if the generation does not see it. -/
theorem terms_see (h : G.Good w) {s : ℕ} {g : Gen} (hg : g ∈ G.V s) (y : ℤ) : g.terms.countP (fun C => decide (C.dom.Sees y)) ≤ w * if g.dom.Sees y then 1 else 0 := by
  split_ifs with c
  · rw [mul_one]; exact (h.cut s g hg).few y
  · rw [List.countP_eq_zero.2 fun C hC hb => ?_]
    · exact Nat.zero_le _
    · obtain ⟨-, i1, -⟩ := in_group h hg hC
      have := of_decide_eq_true hb
      unfold Box.Sees at this c; omega

/-- **The events of all terms of a generation.** -/
theorem terms_count (h : G.Good w) {s : ℕ} {g : Gen} (hg : g ∈ G.V s) (u t : ℕ) : (g.terms.map fun C => G.count C.dom u t).sum ≤ w * G.count g.dom u t := by
  have key : ∀ I : List ℕ, (g.terms.map fun C => I.countP fun s => decide (C.dom.Sees (G.y s))).sum ≤ w * I.countP fun s => decide (g.dom.Sees (G.y s)) := by
    intro I
    induction I with
    | nil => simp
    | cons i I ih =>
      have e := terms_see h hg (G.y i)
      have e' : g.terms.countP (fun C => decide (C.dom.Sees (G.y i))) = (g.terms.map fun C => if C.dom.Sees (G.y i) then 1 else 0).sum := by
        generalize g.terms = L
        induction L with
        | nil => rfl
        | cons C L ih => simp only [List.countP_cons, List.map_cons, List.sum_cons, ih, decide_eq_true_eq]; omega
      simp only [List.countP_cons, decide_eq_true_eq]
      rw [sum_map_add', Nat.mul_add, ← e']
      omega
  exact key _

/-- The rows of a term are rows of its generation. -/
theorem in_rows (h : G.Good w) {s : ℕ} {g : Gen} (hg : g ∈ G.V s) {C : Term} (hC : C ∈ g.terms) : g.dom.r₁ ≤ C.dom.r₁ ∧ C.dom.r₂ ≤ g.dom.r₂ := by
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := (h.cut s g hg).proper C hC
  have a := (h.cut s g hg).sub C hC C.dom.r₁ C.dom.c₁ ⟨⟨⟨le_rfl, p1⟩, le_rfl, p2⟩, p3⟩
  have b := (h.cut s g hg).sub C hC C.dom.r₂ C.dom.c₂ ⟨⟨⟨p1, le_rfl⟩, p2, le_rfl⟩, p4⟩
  unfold Box.Owns Box.Has at a b
  omega

/-- **The changes of a family on all terms of a generation**: each of the two ends of a change is a boundary inside the rows of at most `w` terms. -/
theorem terms_touch (h : G.Good w) {s : ℕ} {g : Gen} (hg : g ∈ G.V s) (L : List Shift) : (g.terms.map fun C => touch L C.dom).sum ≤ 2 * w * touch L g.dom := by
  set L' := L.filter fun u => decide ((g.dom.r₁ < u.2.1 ∧ u.2.1 ≤ g.dom.r₂) ∨ (g.dom.r₁ ≤ u.2.2.1 ∧ u.2.2.1 < g.dom.r₂)) with hL
  have e : ∀ C ∈ g.terms, touch L C.dom = touch L' C.dom := fun C hC => by
    obtain ⟨a, b⟩ := in_rows h hg hC
    unfold touch
    rw [hL, List.filter_filter]
    congr 1
    refine List.filter_congr fun u _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [List.map_congr_left e]
  have key := sum_filter_le (fun (b : Box) (u : Shift) => decide ((b.r₁ < u.2.1 ∧ u.2.1 ≤ b.r₂) ∨ (b.r₁ ≤ u.2.2.1 ∧ u.2.2.1 < b.r₂))) (fun u => u.2.2.2.natAbs + 1) (2 * w) (g.terms.map Term.dom) L' fun u _ => by
    rw [List.countP_map]
    have h1 := (h.cut s g hg).few u.2.1
    have h2 := (h.cut s g hg).few (u.2.2.1 + 1)
    refine (count_le_add _ (fun C : Term => decide (C.dom.Sees u.2.1)) (fun C => decide (C.dom.Sees (u.2.2.1 + 1))) _ fun C hC hb => ?_).trans (by omega)
    obtain ⟨-, -, p4⟩ := (h.cut s g hg).proper C hC
    have hb := of_decide_eq_true hb
    simp only [decide_eq_true_eq, Box.Sees]
    omega
  rw [List.map_map] at key
  exact key

end RangeLIS.Curve.Ind
