import RangeLIS.Curve.TKitTerms
import RangeLIS.Curve.WNDates

/-!
# All terms in use at one date, as one list

**Paper:** `lem:regions`.

* `allOf_few`: "polylogarithmically many terms at a node", here: with one exit.
* `allOf_owner`: a pair has one term.
* `allOf_seen`: the events of `(π, t]`, summed over all terms: each is seen by at most `levels · w` of them.
* `allOf_load`: the sum of `P_C` is `P_G`, for small triangles have `P_C = 0`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Quest

open RangeLIS.Curve.Ind (Meaning Shows ends_few owner_one sum_le_count)

/-! ### Lists -/

theorem count_unique {α : Type} {p : α → Bool} {L : List α} (h : L.countP p ≤ 1) {a b : α} (ha : a ∈ L) (hb : b ∈ L) (pa : p a = true) (pb : p b = true) : a = b := by
  rw [List.countP_eq_length_filter] at h
  have ma := List.mem_filter.2 ⟨ha, pa⟩
  have mb := List.mem_filter.2 ⟨hb, pb⟩
  match e : L.filter p, h with
  | [], _ => rw [e] at ma; simp at ma
  | [c], _ => rw [e] at ma mb; rw [List.mem_singleton.1 ma, List.mem_singleton.1 mb]
  | _ :: _ :: _, h => simp at h

theorem count_swap {α β : Type} (p : α → β → Bool) (R : List β) : ∀ L : List α, (L.map fun a => R.countP (p a)).sum = (R.map fun b => L.countP fun a => p a b).sum
  | [] => by simp
  | a :: L => by
    rw [List.map_cons, List.sum_cons, count_swap p R L]
    induction R with
    | nil => rfl
    | cons b R ih =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons] at ih ⊢
      omega

theorem sum_flat {α β : Type} (f : β → ℕ) (F : α → List β) : ∀ L : List α, ((L.flatMap F).map f).sum = (L.map fun a => ((F a).map f).sum).sum
  | [] => rfl
  | a :: L => by rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, sum_flat f F L]

/-! ### The terms -/

/-- All terms in use at the clock reading `s`, with their generations. -/
def allOf (G : History) (s : ℕ) : List (Gen × Term) := (G.V s).flatMap fun g => g.terms.map fun C => (g, C)

variable {G : History} {w s : ℕ}

theorem mem_allOf {x : Gen × Term} : x ∈ allOf G s ↔ x.1 ∈ G.V s ∧ x.2 ∈ x.1.terms := by
  unfold allOf
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨g, hg, C, hC, rfl⟩; exact ⟨hg, hC⟩
  · rintro ⟨hg, hC⟩; exact ⟨_, hg, _, hC, rfl⟩

theorem count_allOf (p : Term → Bool) : (allOf G s).countP (fun x => p x.2) = ((G.V s).map fun g => g.terms.countP p).sum := by
  unfold allOf
  rw [List.countP_flatMap]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  show (g.terms.map _).countP _ = _
  rw [List.countP_map]; rfl

theorem allOf_nodup (h : G.Good w) : (allOf G s).Nodup := by
  classical
  unfold allOf
  rw [List.nodup_flatMap]
  refine ⟨fun g hg => ?_, ?_⟩
  · refine List.Nodup.map (fun a b e => (Prod.mk.inj e).2) ?_
    rw [List.nodup_iff_count_le_one]
    intro C
    by_cases hC : C ∈ g.terms
    · obtain ⟨⟨p1, p2⟩, p3, p4⟩ := (h.cut s g hg).proper C hC
      have o : C.dom.Owns C.dom.r₁ C.dom.c₁ := ⟨⟨⟨le_rfl, p1⟩, le_rfl, p2⟩, p3⟩
      rw [← (h.cut s g hg).one _ _ ((h.cut s g hg).sub C hC _ _ o), List.count]
      refine List.countP_mono_left fun C' _ e => ?_
      rw [eq_of_beq e]; exact decide_eq_true o
    · rw [List.count_eq_zero_of_not_mem hC]; exact Nat.zero_le _
  · refine (h.nodup s).imp fun {a b} ne => ?_
    intro x h1 h2
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 h1
    obtain ⟨_, _, e⟩ := List.mem_map.1 h2
    exact ne (Prod.mk.inj e).1.symm

/-- **An exit belongs to few terms.** -/
theorem allOf_few (h : G.Good w) (s : ℕ) (j : ℤ) : ((allOf G s).filter fun x => One.exit j x.2.dom).length ≤ G.levels * (w + 1) := by
  rw [← List.countP_eq_length_filter, count_allOf fun C => One.exit j C.dom]
  exact ends_few h s j

/-- **A pair has one term.** -/
theorem allOf_owner (h : G.Good w) {x j : ℤ} : (G.d ≤ x → x ≤ j → j ≤ G.e → ∃ y ∈ allOf G s, y.2.dom.Owns x j) ∧ ∀ y ∈ allOf G s, ∀ y' ∈ allOf G s, y.2.dom.Owns x j → y'.2.dom.Owns x j → y = y' := by
  constructor
  · intro h1 h2 h3
    obtain ⟨g, hg, ho⟩ := h.owner s h1 h2 h3
    obtain ⟨C, hC, hb⟩ := List.countP_pos_iff.1 (by rw [(h.cut s g hg).one x j ho]; norm_num)
    exact ⟨(g, C), mem_allOf.2 ⟨hg, hC⟩, of_decide_eq_true hb⟩
  · intro y hy y' hy' o o'
    have := (owner_one h s x j).2
    rw [← count_allOf fun C => decide (C.dom.Owns x j)] at this
    exact count_unique this hy hy' (decide_eq_true o) (decide_eq_true o')

/-- One height is seen by few terms. -/
theorem allOf_sees (h : G.Good w) (s : ℕ) (y : ℤ) : (allOf G s).countP (fun x => decide (x.2.dom.Sees y)) ≤ G.levels * w := by
  rw [count_allOf fun C => decide (C.dom.Sees y)]
  refine (sum_le_count (fun g : Gen => decide (g.dom.Sees y)) _ w _ fun g hg => ?_).trans (Nat.mul_le_mul_right _ (h.path_length s y))
  split_ifs with c
  · exact (h.cut s g hg).few y
  · rw [List.countP_eq_zero.2 fun C hC hb => ?_]
    obtain ⟨⟨p1, p2⟩, p3, p4⟩ := (h.cut s g hg).proper C hC
    have a := (h.cut s g hg).sub C hC C.dom.r₁ C.dom.c₁ ⟨⟨⟨le_rfl, p1⟩, le_rfl, p2⟩, p3⟩
    have b := (h.cut s g hg).sub C hC C.dom.r₂ C.dom.c₂ ⟨⟨⟨p1, le_rfl⟩, p2, le_rfl⟩, p4⟩
    have q := of_decide_eq_true hb
    refine c (decide_eq_true ?_)
    unfold Box.Owns Box.Has at a b
    unfold Box.Sees at q ⊢
    omega

/-- **The sum of `P_C`.** -/
theorem allOf_load (P : Term → ℕ) (h : ∀ g ∈ G.V s, ∀ C ∈ g.terms, g.dom.Small → P C = 0) : ((allOf G s).map fun x => P x.2).sum = High4.load G P s := by
  unfold allOf High4.load
  rw [sum_flat]
  generalize G.V s = V at h
  induction V with
  | nil => rfl
  | cons g V ih =>
    have ih := ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    have e : ((g.terms.map fun C => (g, C)).map fun x : Gen × Term => P x.2) = g.terms.map P := by rw [List.map_map]; rfl
    rw [List.map_cons, List.sum_cons, ih, e]
    by_cases c : g.dom.Small
    · rw [List.filter_cons_of_neg (by simpa using c), List.sum_eq_zero fun x hx => ?_, Nat.zero_add]
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hx
      exact h g List.mem_cons_self C hC c
    · rw [List.filter_cons_of_pos (by simpa using c), List.map_cons, List.sum_cons]

/-- **The events of `(π, t]` over all terms in use at one date.** -/
theorem allOf_seen {W : Ind.Truth} {I : Ind.Place} {M : Meaning} {now π t : ℕ} (hS : Shows W I M.G now) (h : M.G.Good w) (h1 : I.D₀ ≤ π) (h2 : π ≤ t) (h3 : t ≤ now) (s : ℕ) :
    ((allOf M.G s).map fun x => evs (I.seen W x.2.dom) π t).sum ≤ M.G.levels * w * (I.own W π t).length := by
  have e : ((allOf M.G s).map fun x => evs (I.seen W x.2.dom) π t) = (allOf M.G s).map fun x => (List.range' (I.loc W π + 1) (I.loc W t - I.loc W π)).countP fun r => decide (x.2.dom.Sees (M.G.y r)) := by
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨m1, m2⟩ := mem_allOf.1 hx
    obtain ⟨-, r1, r2⟩ := Ind.term_range h m1 m2
    obtain ⟨e1, e2⟩ := hS.ends
    exact hS.count_evs ⟨e1 ▸ r1, e2 ▸ r2⟩ h1 h2 h3
  rw [e, count_swap fun (x : Gen × Term) r => decide (x.2.dom.Sees (M.G.y r))]
  have l : I.loc W t - I.loc W π = (I.own W π t).length := by have := Ind.Place.loc_add (W := W) (I := I) h1 h2; omega
  refine (List.sum_le_card_nsmul _ (M.G.levels * w) fun x hx => ?_).trans (le_of_eq ?_)
  · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
    exact allOf_sees h s _
  · rw [List.length_map, List.length_range', l, smul_eq_mul, mul_comm]

end RangeLIS.Curve.Quest
