import RangeLIS.Curve.HCharge

/-!
# Letter H, proofs 17: one read for a whole depth

**Paper:** `thm:ordered-maxima`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.Steps

variable {ι σ α β : Type}

theorem joinL_spec : ∀ ls : List (List α), (joinL ls).val = ls.flatten ∧ (joinL ls).cost = sumL ls List.length + 2 * ls.length + 1
  | [] => ⟨rfl, rfl⟩
  | l :: ls => by
    obtain ⟨h1, h2⟩ := joinL_spec ls
    have e : joinL (l :: ls) = (do tick; let r ← joinL ls; appendL l r) := rfl
    rw [e]
    simp only [val_bind, cost_bind, cost_tick, val_appendL, cost_appendL, h1, h2, sumL_cons, List.length_cons, List.flatten_cons]
    exact ⟨trivial, by omega⟩

theorem forall_cut {R : α → β → Prop} : ∀ (q : List α) {w : List α} {rs : List β}, List.Forall₂ R (q ++ w) rs → List.Forall₂ R q (rs.take q.length) ∧ List.Forall₂ R w (rs.drop q.length)
  | [], _, _, h => ⟨by simp, by simpa using h⟩
  | a :: q, w, rs, h => by
    rw [List.cons_append] at h
    cases h with
    | cons h1 h2 =>
      obtain ⟨g1, g2⟩ := forall_cut q h2
      exact ⟨by rw [List.length_cons, List.take_succ_cons]; exact .cons h1 g1, by rw [List.length_cons, List.drop_succ_cons]; exact g2⟩

theorem shareL_spec {R : α → β → Prop} : ∀ (qss : List (List α)) (rs : List β), List.Forall₂ R qss.flatten rs → List.Forall₂ (List.Forall₂ R) qss (shareL qss rs).val ∧ (shareL qss rs).cost = 3 * sumL qss List.length + 4 * qss.length + 1 ∧ (shareL qss rs).val.flatten = rs
  | [], rs, h => ⟨.nil, rfl, by cases h; rfl⟩
  | q :: qss, rs, h => by
    rw [List.flatten_cons] at h
    obtain ⟨h1, h2⟩ := forall_cut q h
    obtain ⟨g1, g2, g3⟩ := shareL_spec qss _ h2
    unfold shareL
    simp only [val_bind, cost_bind, cost_tick, val_lenL, cost_lenL, val_takeL, cost_takeL, val_dropL, cost_dropL, val_pure, cost_pure, g2, sumL_cons, List.length_cons]
    exact ⟨.cons h1 g1, by omega, by rw [List.flatten_cons, g3]; exact List.take_append_drop _ _⟩

theorem ask_all {R : α → β → Prop} {f : List α → Steps (List β)} {qss : List (List α)} (h : List.Forall₂ R qss.flatten (f qss.flatten).val) :
    List.Forall₂ (List.Forall₂ R) qss (ask f qss).val ∧ (ask f qss).cost = (f qss.flatten).cost + 4 * sumL qss List.length + 6 * qss.length + 2 ∧ (ask f qss).val.flatten = (f qss.flatten).val := by
  obtain ⟨h1, h2⟩ := joinL_spec qss
  obtain ⟨g1, g2, g3⟩ := shareL_spec qss _ h
  unfold ask
  simp only [val_bind, cost_bind, h1, h2, g2]
  exact ⟨g1, by omega, g3⟩

/-! ### The boxes of a depth are ordered -/

variable [DecidableEq ι] {G : Group ι} {I : ι → σ → (ℤ → ℤ) → Prop} {t d : ℕ}

/-- A box of the middle request of a block, with an interval inside of `P`. -/
def AskOk (G : Group ι) (N : Node ι σ) (q : Ask ι) : Prop :=
  ∃ Y ∈ N.lay, Y.On G.box (G.j N.mid) (N.s0 G.dl) (N.s1 G.dh) ∧ q.c = Y.c ∧ q.i = N.mid ∧ q.s0 = max (N.s0 G.dl) (G.box Y.c).x0 ∧ q.s1 = min (N.s1 G.dh) (G.box Y.c).x1 ∧ Y.pl G.box ≤ q.lo ∧ q.lo ≤ q.hi ∧ q.hi ≤ Y.pr G.box

theorem asks_ok (h : G.Ok t) {W : List α} {nd : α → Node ι σ} {f : α → List (Ask ι)} (hN : ∀ w ∈ W, NodeOk G I d (nd w)) (ord : (W.map nd).Pairwise Before) (h1 : ∀ w ∈ W, ∀ q ∈ f w, AskOk G (nd w) q)
    (h2 : ∀ w ∈ W, ((f w).map Ask.c).Nodup) : G.Asks (W.map f).flatten := by
  constructor
  · refine List.pairwise_flatten.2 ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hl
      exact (List.pairwise_map.1 (h2 w hw)).imp fun ne e => absurd e ne
    · rw [List.pairwise_map] at ord ⊢
      refine (List.Pairwise.and_mem.1 ord).imp ?_
      rintro w w' ⟨hw, hw', b1, b2, b3⟩ q hq q' hq' e
      obtain ⟨Y, y1, -, c1, i1, -, s1, -, -, p1⟩ := h1 w hw q hq
      obtain ⟨Y', y1', -, c1', i1', s0', -, p0', -, -⟩ := h1 w' hw' q' hq'
      have m := Node.mid_rng (hN w hw)
      have m' := Node.mid_rng (hN w' hw')
      have ec : Y.c = Y'.c := by rw [← c1, ← c1', e]
      have o1 : BlkOk G I Y.c (nd w, Y) := ⟨⟨d, hN w hw⟩, y1, rfl⟩
      have o2 : BlkOk G I Y.c (nd w', Y') := ⟨⟨d, hN w' hw'⟩, y1', ec.symm⟩
      have pq := (Apart.pq h ((hN w hw).lay Y y1).vis o1 o2 ⟨b1, b3 Y y1 Y' y1' ec⟩).1
      rw [hiP_eq] at p1
      rw [loP_eq, ← ec] at p0'
      dsimp only at pq
      refine ⟨by omega, ?_, by omega⟩
      rw [s1, s0']
      exact (min_le_left _ _).trans ((min_le_right _ _).trans (b2.trans ((le_max_right _ _).trans (le_max_left _ _))))
  · intro q hq
    obtain ⟨l, hl, hq⟩ := List.mem_flatten.1 hq
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hl
    obtain ⟨Y, y1, on, c1, i1, s0, s1, p1, p2, p3⟩ := h1 w hw q hq
    have L := (hN w hw).lay Y y1
    have m := Node.mid_rng (hN w hw)
    have g := (hN w hw).rng
    obtain ⟨q1, q2, q3⟩ := L.pivots h g.1 g.2.2 m.1 m.2
    rw [c1, i1, s0, s1]
    exact ⟨L.vis, by omega, by omega, on.1, on.2.1, (le_max_left _ _).trans (le_max_left _ _), le_max_right _ _, on.2.2, (min_le_left _ _).trans (min_le_left _ _), min_le_right _ _, q1.trans p1, p2, p3.trans q3⟩

/-- The sum of the internal variations of `Y` over all boxes of a depth. -/
theorem vary_all {A v : ι → ℕ} (h : G.Ok t) (hB : G.Budget A v) {qs : List (Ask ι)} (hq : G.Asks qs) : sumL qs (fun q => vary (G.Y q.c q.i q.s0 q.s1) q.lo q.hi) ≤ sumL G.vis v := by
  rw [sumL_names (c := Ask.c) h.nodup fun q m => (hq.2 q m).1]
  refine sumL_le fun c hc => ?_
  rw [← sumL_filter]
  have s : (qs.filter fun q => q.c = c).Sublist qs := List.filter_sublist
  have e := hB.var c hc (qs.filter fun q => q.c = c) ⟨hq.1.sublist s, fun q m => hq.2 q (s.subset m)⟩ fun q m => of_decide_eq_true (List.mem_filter.1 m).2
  refine le_trans (le_of_eq (sumL_congr fun q m => ?_)) e
  rw [of_decide_eq_true (List.mem_filter.1 m).2]

end RangeLIS.Curve.High
