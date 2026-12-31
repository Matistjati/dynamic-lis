module

public import RangeLIS.Corridor.EditsRuns

/-!
# What `d` edits change: weighted optima

`gainStmt`. For one insertion and any weights at the end, the starts whose optimum grows are an interval
(`Ins.gain_convex`), so one edit makes at most two breaks in a box; and none in a box where its mask is constant.
-/

@[expose] public section

namespace RangeLIS.Corridor.EditsAux

theorem le_gain {C : ℕ → ℕ → ℤ} {β : ℕ → ℤ} {b : Box} {x z : ℕ} (h0 : x ≤ z) (h1 : b.z0 ≤ z) (h2 : z ≤ b.z1) :
    C x z + β z ≤ gain C β b x :=
  opt_ge (f := fun z => C x z + β z) (max_le h0 h1) h2

theorem exists_gain (C : ℕ → ℕ → ℤ) (β : ℕ → ℤ) {b : Box} {x : ℕ} (hb : b.Good) (hx : x ≤ b.x1) :
    ∃ z, x ≤ z ∧ b.z0 ≤ z ∧ z ≤ b.z1 ∧ gain C β b x = C x z + β z := by
  obtain ⟨z, h1, h2, e⟩ := opt_attained (fun z => C x z + β z) (max_le (hx.trans hb.2.2.2) hb.2.1)
  exact ⟨z, (le_max_left _ _).trans h1, (le_max_right _ _).trans h1, h2, e⟩

variable {A B O N : ℕ → ℕ → ℤ} {h : ℕ}

theorem Ins.gain_bit (I : Ins A B O N h) (β : ℕ → ℤ) {b : Box} (hb : b.Good) {x : ℕ} (hx : x ≤ b.x1) :
    gain N β b x - gain O β b x = 0 ∨ gain N β b x - gain O β b x = 1 := by
  obtain ⟨z, a1, a2, a3, a4⟩ := exists_gain N β hb hx
  obtain ⟨y, b1, b2, b3, b4⟩ := exists_gain O β hb hx
  have c := le_gain (C := O) (β := β) a1 a2 a3
  have d := le_gain (C := N) (β := β) b1 b2 b3
  have e := I.bit x z
  have f := I.bit x y
  omega

/-- The starts whose optimum grows by one insertion are an interval. -/
theorem Ins.gain_convex (I : Ins A B O N h) (β : ℕ → ℤ) {b : Box} (hb : b.Good) {x p x' : ℕ}
    (hp : x ≤ p) (hp' : p ≤ x') (hx' : x' ≤ b.x1) (e : gain N β b x - gain O β b x = 1)
    (e' : gain N β b x' - gain O β b x' = 1) : gain N β b p - gain O β b p = 1 := by
  rcases I.gain_bit β hb (hp'.trans hx') with c | c
  swap
  · exact c
  exfalso
  obtain ⟨z, a1, a2, a3, a4⟩ := exists_gain N β hb ((hp.trans hp').trans hx')
  obtain ⟨z', b1, b2, b3, b4⟩ := exists_gain N β hb hx'
  obtain ⟨q, c1, c2, c3, c4⟩ := exists_gain O β hb (hp'.trans hx')
  have a5 := le_gain (C := O) (β := β) a1 a2 a3
  have b5 := le_gain (C := O) (β := β) b1 b2 b3
  obtain ⟨u1, u2, u3, -⟩ := I.one (x := x) (z := z) (by have := I.bit x z; omega)
  obtain ⟨v1, v2, v3, -⟩ := I.one (x := x') (z := z') (by have := I.bit x' z'; omega)
  -- the new letter with the end `z` or `z'` does not beat the old optimum at `p`
  have n1 := le_gain (C := N) (β := β) (x := p) (z := z) (by omega) a2 a3
  have n2 := le_gain (C := N) (β := β) (x := p) (z := z') (by omega) b2 b3
  have m1 := I.new p z (by omega) u2
  have m2 := I.new p z' (by omega) v2
  obtain ⟨t, t1, t2, t3⟩ := I.att p q c1
  rcases lt_or_ge t h with k | k
  · have m3 := I.tA.monge x p t (h - 1) hp t1 (by omega)
    have m4 := I.lo x t q (by omega) t2
    have m5 := le_gain (C := O) (β := β) (x := x) (z := q) (by omega) c2 c3
    omega
  · have m3 := I.tA.monge p x' (h - 1) t hp' (by omega) (by omega)
    have m4 := I.lo x' t q (by omega) t2
    have m5 := le_gain (C := O) (β := β) (x := x') (z := q) (by omega) c2 c3
    omega

theorem Ins.gain_breaks (I : Ins A B O N h) (β : ℕ → ℤ) {b : Box} (hb : b.Good) :
    breaks (fun x => gain N β b x - gain O β b x) b.x0 b.x1 ≤ 2 :=
  breaks_convex (fun _ _ h2 => I.gain_bit β hb h2) fun _ _ _ _ h2 h3 h4 e e' => I.gain_convex β hb h2 h3 h4 e e'

/-- A constant difference stays constant under weighted optima. -/
theorem gain_const {C C' : ℕ → ℕ → ℤ} (β : ℕ → ℤ) {b : Box} (hb : b.Good) {c : ℤ}
    (hD : Const (fun x z => C' x z - C x z) b c) {x : ℕ} (h0 : b.x0 ≤ x) (hx : x ≤ b.x1) :
    gain C' β b x - gain C β b x = c := by
  obtain ⟨z, a1, a2, a3, a4⟩ := exists_gain C' β hb hx
  obtain ⟨y, b1, b2, b3, b4⟩ := exists_gain C β hb hx
  have d1 := le_gain (C := C) (β := β) a1 a2 a3
  have d2 := le_gain (C := C') (β := β) b1 b2 b3
  have e1 := hD x z h0 hx a2 a3 a1
  have e2 := hD x y h0 hx b2 b3 b1
  simp only at e1 e2
  omega

/-- One edit makes at most two breaks in one box. -/
theorem edit_gain_two (ht : TransferStmt) (hc : ConcatStmt) {w w' : Word} (e : Edit w w') (β : ℕ → ℤ) {b : Box}
    (hb : b.Good) : breaks (fun x => gain (T w') β b x - gain (T w) β b x) b.x0 b.x1 ≤ 2 := by
  obtain ⟨A, B, h, I | I⟩ := edit_ins ht hc e
  · exact I.gain_breaks β hb
  · rw [breaks_neg (f := fun x => gain (T w) β b x - gain (T w') β b x) fun x => by ring]
    exact I.gain_breaks β hb

/-- A sum of terms at most two counts the terms that are not zero. -/
theorem sum_le_filter {α : Type*} (F : α → ℕ) (l : List α) (hF : ∀ a ∈ l, F a ≤ 2) :
    (l.map F).sum ≤ 2 * (l.filter fun a => decide (F a ≠ 0)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := ih fun b hb => hF b (List.mem_cons_of_mem _ hb)
    have h2 := hF a (by simp)
    rw [List.map_cons, List.sum_cons, List.filter_cons]
    split_ifs with k
    · rw [List.length_cons]
      omega
    · have : F a = 0 := by simpa using k
      omega

/-- One edit makes at most four breaks over ordered boxes with unrelated weights. -/
theorem edit_gain_four (ht : TransferStmt) (hc : ConcatStmt) {w w' : Word} (e : Edit w w')
    (js : List (Box × (ℕ → ℤ))) (hg : ∀ j ∈ js, j.1.Good) (ho : (js.map Prod.fst).Pairwise Box.Before) :
    (js.map fun j => breaks (fun x => gain (T w') j.2 j.1 x - gain (T w) j.2 j.1 x) j.1.x0 j.1.x1).sum ≤ 4 := by
  have a := sum_le_filter
    (fun j : Box × (ℕ → ℤ) => breaks (fun x => gain (T w') j.2 j.1 x - gain (T w) j.2 j.1 x) j.1.x0 j.1.x1) js
    fun j hj => edit_gain_two ht hc e j.2 (hg j hj)
  refine a.trans ?_
  have b := edit_two ht hc e
    ((js.filter fun j => decide
      (breaks (fun x => gain (T w') j.2 j.1 x - gain (T w) j.2 j.1 x) j.1.x0 j.1.x1 ≠ 0)).map Prod.fst) ?_
    (ho.sublist (List.filter_sublist.map _))
  · rw [List.length_map] at b
    omega
  · intro b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hj
    rintro ⟨c, hD⟩
    exact of_decide_eq_true h2 (breaks_const fun x k1 k2 => gain_const j.2 (hg j h1) hD k1 k2)

end RangeLIS.Corridor.EditsAux

namespace RangeLIS.Corridor
open EditsAux

/-- Weighted optima of ordered boxes with unrelated weights: at most four breaks per edit, over all boxes. -/
theorem gainStmt (ht : TransferStmt) (hc : ConcatStmt) : GainStmt := by
  intro d w w' E js hg ho
  induction E with
  | refl w _ =>
    refine (List.sum_eq_zero fun n hn => ?_).le
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hn
    exact breaks_const (c := 0) fun x _ _ => by ring
  | @step d w w' w'' _ e ih =>
    have a := ih
    have b := edit_gain_four ht hc e js hg ho
    have c : (js.map fun j =>
          breaks (fun x => gain (T w'') j.2 j.1 x - gain (T w) j.2 j.1 x) j.1.x0 j.1.x1).sum ≤
        (js.map fun j => breaks (fun x => gain (T w'') j.2 j.1 x - gain (T w') j.2 j.1 x) j.1.x0 j.1.x1 +
          breaks (fun x => gain (T w') j.2 j.1 x - gain (T w) j.2 j.1 x) j.1.x0 j.1.x1).sum :=
      List.sum_le_sum fun j _ => breaks_add fun x => by ring
    rw [List.sum_map_add] at c
    omega

end RangeLIS.Corridor
