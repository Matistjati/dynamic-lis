import RangeLIS.Curve.USGen

/-!
# Paper, §13: **`lem_small_lists_b`** (lem:small-lists (b))

**Paper:** `lem:small-lists`.

"Let a small triangle have `m ≤ 2S²` points at birth. … (b) For an ordered family of `N ≤ O(S)` inputs, whose weights do not decrease with the site and are read directly, the solvers of §11 and the selectors of the other terms are built in `≲ S + m` time, kept up to date in `≲ S` time for an event, and changed in `≲ 1 + N + e` time if the family changes by `e` steps, each by one on an interval of sites for one input."

| text | here |
|---|---|
| "a small triangle" with its terms | `SmallGen`: what lem:cells, lem:terms and lem:small say of the counts, `u ≲ 1` |
| the family, `N ≤ O(S)`; ordered, read directly | `Lab.Lends` (`LentOk`, with `Fam.Ok`: `N ≤ S`, clips, increasing differences, terminal steps `0`, `1`) |
| "the solvers … and the selectors" are right | `Lab.StIs`: at every key, that is after every event and every change of the family |
| "`e` steps, each by one on an interval of sites for one input" | `L`, a list of `e` shifts with `±1` |
| `≲` | the factor of a program, a price at `B.κ`, `B.κ'`, times a polynomial in `u` |

The third bound is `≲ 1 + e`: the summand `N` of the text is for writing down the new profiles, which the caller does ("lent" here).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.MText

open Steps WaveLIS
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Desk₀ unitsOf touch)
open RangeLIS.Curve.Quest RangeLIS.Curve.Quest.Lab
open RangeLIS.BelowHalf.Store (Table TableGood)
open DynLIS.CubeOuter (Price)

variable {B : Lab} {g : Gen} {P : Price} {x : Desk₀} {a b D m u : ℕ} {s : St}

/-- **The terms of a small triangle with `m` points at its birth.**  `u ≲ 1`. -/
structure SmallGen (B : Lab) (g : Gen) (m u : ℕ) : Prop where
  size : (1 ≤ B.S ∧ 1 ≤ u) ∧ m ≤ 2 * B.S ^ 2
  real : B.φ.real = true
  /-- lem:terms: `≲ 1 + m / S` terms -/
  few : g.terms.length * B.S ≤ u * (B.S + m)
  /-- lem:small: `≲ 1 + m / S` pivots, and at most `O(S)` in a layer; `Q ≲ 1` layers -/
  layers : ∀ C ∈ g.terms, B.hi C = true → (B.tale C).m ≤ u ∧ ∀ γ < (B.tale C).m, (B.tale C).marks γ ≤ u * B.S
  pivots : ((g.terms.filter B.hi).map fun C => ((List.range (B.tale C).m).map (B.tale C).marks).sum).sum * B.S ≤ u * (B.S + m)
  /-- every point is in `≲ 1` spans -/
  mass : ((g.terms.filter B.hi).map fun C => ((B.tale C).Z B.u).length).sum ≤ u * m
  /-- "A leaf has at most `2S` points and the scores of a low rectangle are at most `3S` at all dates" -/
  low : ∀ C ∈ g.terms, B.hi C = false → ∀ t, B.u ≤ t → t ≤ B.L → flatNeed ((B.flat C).slab B.φ 0) ((B.flat C).Z t) ((B.flat C).R t) ≤ u * B.S
  /-- an adoption after each event: when an event comes, the reference is the date before it -/
  fresh : ∀ C ∈ g.terms, B.hi C = true → ∀ γ < (B.tale C).m, ∀ t, B.u < t → t ≤ B.L → evs (B.ev C) ((B.tale C).ref γ (t - 1)) t ≤ 1

theorem sum_split {α : Type} (p : α → Bool) (f h : α → ℕ) : ∀ L : List α, (∀ y ∈ L, p y = true → f y ≤ h y) → ∀ c, (∀ y ∈ L, p y = false → f y ≤ c) → (L.map f).sum ≤ ((L.filter p).map h).sum + L.length * c
  | [], _, _, _ => by simp
  | y :: L, h1, c, h2 => by
    have i := sum_split p f h L (fun z hz => h1 z (List.mem_cons_of_mem _ hz)) c fun z hz => h2 z (List.mem_cons_of_mem _ hz)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    cases e : p y with
    | true => rw [List.filter_cons_of_pos e, List.map_cons, List.sum_cons]; have := h1 y List.mem_cons_self e; omega
    | false => rw [List.filter_cons_of_neg (by simp [e])]; have := h2 y List.mem_cons_self e; omega

theorem sum_const_le {α : Type} (f : α → ℕ) (c : ℕ) : ∀ L : List α, (∀ y ∈ L, f y ≤ c) → (L.map f).sum ≤ L.length * c
  | [], _ => by simp
  | y :: L, h => by
    have i := sum_const_le f c L fun z hz => h z (List.mem_cons_of_mem _ hz)
    have := h y List.mem_cons_self
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- The layers of the state are those of the tale. -/
theorem stand_sum (hD : B.Desk g x D) {C : Term} (hC : C ∈ g.terms) (h : B.hi C = true) (c : ℕ) :
    ((x.kit.stand C).map fun l => c + (l.p₁ + 1 - l.p₀).toNat).sum = (B.tale C).m * c + ((List.range (B.tale C).m).map (B.tale C).marks).sum := by
  have T := hD.high C hC h
  have e : (x.kit.stand C).map (fun l => c + (l.p₁ + 1 - l.p₀).toNat) = (List.range (B.tale C).m).map fun γ => c + (B.tale C).marks γ := by
    refine List.ext_getElem (by simp [T.size]) fun k h1 h2 => ?_
    rw [List.length_map] at h1
    have := (T.axes k _ (List.getElem?_eq_getElem h1)).1
    simp only [List.getElem_map, List.getElem_range]
    unfold Tale.marks
    rw [this.1, this.2]
  rw [e, List.sum_map_add]
  simp

/-- **Building**: the sum of the prices of the terms. -/
theorem first_sum (hD : B.Desk g x B.u) (hL : B.Lends x B.u) (t : SmallGen B g m u) (hu : B.u ≤ B.L) :
    1 + g.terms.length + (g.terms.map (firstP B x true B.u)).sum ≤ 9 * u ^ 2 * (B.S + m) := by
  obtain ⟨⟨S1, u1⟩, -⟩ := t.size
  have nm : (B.φ.n₁ + 1 - B.φ.n₀).toNat ≤ B.S := by have := hL.ok.few t.real; omega
  have h1 := sum_split B.hi (firstP B x true B.u) (fun C => (u + 1) * ((B.tale C).Z B.u).length + ((List.range (B.tale C).m).map (B.tale C).marks).sum + u * (B.S + 1)) g.terms (fun C hC h => by
    unfold firstP
    rw [if_pos h]
    simp only [if_true]
    have e := stand_sum hD hC h (((B.tale C).Z B.u).length + (B.φ.n₁ + 1 - B.φ.n₀).toNat + 1)
    have e' : ((x.kit.stand C).map fun l => ((B.tale C).Z B.u).length + (l.p₁ + 1 - l.p₀).toNat + (B.φ.n₁ + 1 - B.φ.n₀).toNat + 1) = (x.kit.stand C).map fun l => (((B.tale C).Z B.u).length + (B.φ.n₁ + 1 - B.φ.n₀).toNat + 1) + (l.p₁ + 1 - l.p₀).toNat := List.map_congr_left fun l _ => by omega
    rw [e', e]
    have a : (B.tale C).m * (((B.tale C).Z B.u).length + (B.φ.n₁ + 1 - B.φ.n₀).toNat + 1) ≤ u * (((B.tale C).Z B.u).length + (B.S + 1)) := Nat.mul_le_mul (t.layers C hC h).1 (by omega)
    rw [Nat.mul_add u] at a
    rw [Nat.add_mul, Nat.one_mul]; omega) (u * B.S) fun C hC h => by
    unfold firstP
    rw [if_neg (by simp [h])]
    exact t.low C hC h _ le_rfl hu
  have h2 : ((g.terms.filter B.hi).map fun C => (u + 1) * ((B.tale C).Z B.u).length + ((List.range (B.tale C).m).map (B.tale C).marks).sum + u * (B.S + 1)).sum ≤ (u + 1) * (u * m) + u * (B.S + m) + g.terms.length * (u * (B.S + 1)) := by
    rw [List.sum_map_add, List.sum_map_add, List.sum_map_mul_left]
    refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ t.mass) ((Nat.le_mul_of_pos_right _ S1).trans t.pivots)) ((sum_const_le _ _ _ fun _ _ => le_rfl).trans (Nat.mul_le_mul_right _ (List.length_filter_le _ _)))
  have k := t.few
  have k1 : g.terms.length ≤ u * (B.S + m) := (Nat.le_mul_of_pos_right _ S1).trans k
  have k2 : g.terms.length * (u * (B.S + 1)) ≤ 2 * (u * (u * (B.S + m))) := by
    calc _ = u * (g.terms.length * (B.S + 1)) := by ring
      _ ≤ u * (g.terms.length * (2 * B.S)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 2 * (u * (g.terms.length * B.S)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ k)
  have k3 : g.terms.length * (u * B.S) ≤ u * (u * (B.S + m)) := by
    calc _ = u * (g.terms.length * B.S) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ k
  have k4 : u * (B.S + m) ≤ u * (u * (B.S + m)) := Nat.le_mul_of_pos_left _ u1
  have k5 : 1 ≤ u * (B.S + m) := Nat.mul_pos u1 (by omega)
  have k6 : (u + 1) * (u * m) ≤ 2 * (u * (u * (B.S + m))) := by
    calc _ ≤ (2 * u) * (u * (B.S + m)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  have e : 9 * u ^ 2 * (B.S + m) = 9 * (u * (u * (B.S + m))) := by ring
  omega

/-- What an event costs at one layer: `1 + N + W`, for one event since the last adoption. -/
def eventP (B : Lab) (u : ℕ) : Term → StandLayer → ℕ := fun _ _ => 1 + B.S + u * B.S

theorem few_all (t : SmallGen B g m u) : g.terms.length ≤ 3 * (u * B.S) := by
  obtain ⟨⟨S1, u1⟩, m2⟩ := t.size
  refine Nat.le_of_mul_le_mul_right (t.few.trans ?_) S1
  calc _ ≤ u * (3 * (B.S * B.S)) := Nat.mul_le_mul_left _ (by have := Nat.le_mul_of_pos_left B.S S1; rw [pow_two] at m2; omega)
    _ = _ := by ring

/-- **An event** concerns `≲ 1` terms, and each costs `≲ S`. -/
theorem move_sum {y : ℤ} (hD : B.Desk g x D) (t : SmallGen B g m u) (hf : Finds x g u) (h1 : B.u < D) (h2 : D ≤ B.L) (hr : ∀ C ∈ g.terms, B.hi C = false → B.u ≤ (B.flat C).last D ∧ (B.flat C).last D ≤ D) :
    1 + g.terms.length + ((g.terms.filter fun C => decide (C.dom.Sees y)).map (moveQ B x (eventP B u) D)).sum ≤ 8 * u ^ 3 * B.S := by
  obtain ⟨⟨S1, u1⟩, -⟩ := t.size
  have e : u ≤ u * B.S := Nat.le_mul_of_pos_right _ S1
  have e2 : B.S ≤ u * B.S := Nat.le_mul_of_pos_left _ u1
  have one : ∀ C ∈ g.terms.filter fun C => decide (C.dom.Sees y), moveQ B x (eventP B u) D C ≤ 3 * (u * (u * B.S)) + 1 := fun C hC => by
    have hC := (List.mem_filter.1 hC).1
    have e3 : u * B.S ≤ u * (u * B.S) := Nat.le_mul_of_pos_left _ u1
    unfold moveQ
    split_ifs with c1 c2 c3
    · refine (sum_const_le _ _ _ fun _ _ => le_rfl).trans ((Nat.mul_le_mul_right _ ((hD.high C hC c1).size.le.trans (t.layers C hC c1).1)).trans ?_)
      show u * (1 + B.S + u * B.S) ≤ _
      calc _ ≤ u * (3 * (u * B.S)) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 * (u * (u * B.S)) := by ring
        _ ≤ _ := Nat.le_succ _
    · omega
    · have := t.low C hC (by simpa using c1) _ (hr C hC (by simpa using c1)).1 ((hr C hC (by simpa using c1)).2.trans h2)
      omega
    · omega
  have a := (sum_const_le _ _ _ one).trans (Nat.mul_le_mul_right _ (hf y).2.2)
  have b := few_all t
  have c0 : 8 * u ^ 3 * B.S = 8 * (u * (u * (u * B.S))) := by ring
  have c1 : u * B.S ≤ u * (u * B.S) := Nat.le_mul_of_pos_left _ u1
  have c2 : u * (u * B.S) ≤ u * (u * (u * B.S)) := Nat.le_mul_of_pos_left _ u1
  have c3 : u * (3 * (u * (u * B.S)) + 1) = 3 * (u * (u * (u * B.S))) + u := by ring
  omega

/-- **A step has to be carried out only in the `≲ 1` terms that have one of its two ends among their sites.** -/
theorem touch_sum (hf : Finds x g u) (box : ∀ C ∈ g.terms, C.dom.r₂ ≤ C.dom.c₂) : ∀ L : List Shift, (∀ v ∈ L, v.2.2.2.natAbs = 1) → (g.terms.map fun C => touch L C.dom).sum ≤ 4 * u * L.length
  | [], _ => (sum_const_le _ 0 _ fun _ _ => le_rfl).trans (by simp)
  | v :: L, h => by
    have i := touch_sum hf box L fun w hw => h w (List.mem_cons_of_mem _ hw)
    have two : ∀ T : List Term, (∀ C ∈ T, C.dom.r₂ ≤ C.dom.c₂) → (T.map fun C => touch (v :: L) C.dom).sum ≤ 2 * ((T.filter fun C => decide (C.dom.Sees v.2.1)).length + (T.filter fun C => decide (C.dom.Sees (v.2.2.1 + 1))).length) + (T.map fun C => touch L C.dom).sum := by
      intro T bT
      induction T with
      | nil => simp
      | cons C T ih =>
        have := ih fun C hC => bT C (List.mem_cons_of_mem _ hC)
        have bC := bT C List.mem_cons_self
        have hv := h v List.mem_cons_self
        have one : touch (v :: L) C.dom ≤ 2 * ((if C.dom.Sees v.2.1 then 1 else 0) + if C.dom.Sees (v.2.2.1 + 1) then 1 else 0) + touch L C.dom := by
          unfold touch unitsOf
          by_cases c : (C.dom.r₁ < v.2.1 ∧ v.2.1 ≤ C.dom.r₂) ∨ (C.dom.r₁ ≤ v.2.2.1 ∧ v.2.2.1 < C.dom.r₂)
          · rw [List.filter_cons_of_pos (by simpa using c), List.map_cons, List.sum_cons, hv]
            unfold Box.Sees
            split_ifs <;> omega
          · rw [List.filter_cons_of_neg (by simpa using c)]; omega
        simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true_eq]
        split_ifs at one ⊢ <;> (try simp only [List.length_cons]) <;> omega
    have a := two g.terms box
    have b := (hf v.2.1).2.2
    have c := (hf (v.2.2.1 + 1)).2.2
    have e : 4 * u * (v :: L).length = 4 * u * L.length + 4 * u := by rw [List.length_cons]; ring
    omega
end RangeLIS.Curve.MText
