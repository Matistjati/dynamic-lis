import RangeLIS.Curve.USItem

/-!
# The loops over the terms of a generation

**Paper:** `lem:joint`, `lem:layer-solvers`.

* `itemsT_spec`: a program on the items of some terms.
* `Dealt`, `dealT_spec`: every change of a new family goes to the terms that it cuts: B5, "only the original interval ends can require a nonuniform repair".  The terms are found by the logs (`LogKit.hit`), at most `K` for one end, so there is no pass over all terms.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.Curve.Ind (Desk₀ unitsOf)
open RangeLIS.BelowHalf.Store (Table TableGood)
open DynLIS.CubeOuter (Price)

/-- **The terms of a generation have consecutive names**, from that of the first one on. -/
theorem name_place {g : Gen} (h : ∃ o, g.terms.map Term.name = List.range' o g.terms.length) {i : ℕ} {C : Term} (hC : g.terms[i]? = some C) : C.name = headOf g + i := by
  obtain ⟨o, h⟩ := h
  have at_ : ∀ {i : ℕ} {C : Term}, g.terms[i]? = some C → C.name = o + i := fun {i C} hC => by
    have e : (g.terms.map Term.name)[i]? = some C.name := by rw [List.getElem?_map, hC]; rfl
    rw [h, List.getElem?_range' (List.getElem?_eq_some_iff.1 hC).1] at e
    have := Option.some.inj e
    omega
  have h0 : headOf g = o := by
    unfold headOf
    cases ht : g.terms with
    | nil => rw [ht] at hC; simp at hC
    | cons C' L => have := at_ (i := 0) (C := C') (by rw [ht]; rfl); simpa using this
  rw [h0]; exact at_ hC

theorem itemsT_spec (f : Term → Item → Steps Item) (o : ℕ) : ∀ (L : List Term) (a : Array Item), (L.Pairwise fun C C' => C.name - o ≠ C'.name - o) → let r := itemsT f o L a
    r.val.size = a.size ∧ (∀ (C : Term) (i : Item), C ∈ L → a[C.name - o]? = some i → r.val[C.name - o]? = some (f C i).val) ∧ (∀ j : ℕ, (∀ C ∈ L, C.name - o ≠ j) → r.val[j]? = a[j]?) ∧
      ∀ c : Term → ℕ, (∀ C ∈ L, ∀ i, a[C.name - o]? = some i → (f C i).cost ≤ c C) → r.cost ≤ (L.map c).sum + 2 * L.length + 1
  | [], a, _ => ⟨rfl, fun C i h => absurd h List.not_mem_nil, fun _ _ => rfl, fun _ _ => by simp [itemsT]⟩
  | C :: L, a, hp => by
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 hp
    cases hc : a[C.name - o]? with
    | none =>
      obtain ⟨h1, h2, h3, h4⟩ := itemsT_spec f o L a p2
      have e1 : (itemsT f o (C :: L) a).val = (itemsT f o L a).val := by simp only [itemsT, hc, val_bind]
      have e2 : (itemsT f o (C :: L) a).cost = 1 + (itemsT f o L a).cost := by simp only [itemsT, hc, cost_bind, cost_tick]
      intro r
      refine ⟨by show (itemsT f o (C :: L) a).val.size = _; rw [e1, h1], fun C' i hC' hi => ?_, fun j hj => ?_, fun c hcc => ?_⟩
      · rcases List.mem_cons.1 hC' with rfl | k
        · rw [hc] at hi; exact absurd hi (by simp)
        · show (itemsT f o (C :: L) a).val[_]? = _; rw [e1]; exact h2 C' i k hi
      · show (itemsT f o (C :: L) a).val[_]? = _; rw [e1]; exact h3 j fun C' k => hj C' (List.mem_cons_of_mem _ k)
      · show (itemsT f o (C :: L) a).cost ≤ _
        have := h4 c fun C' k i hi => hcc C' (List.mem_cons_of_mem _ k) i hi
        rw [e2]; simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    | some i₀ =>
      obtain ⟨h1, h2, h3, h4⟩ := itemsT_spec f o L (a.setIfInBounds (C.name - o) (f C i₀).val) p2
      have lt : C.name - o < a.size := (Array.getElem?_eq_some_iff.1 hc).1
      have e1 : (itemsT f o (C :: L) a).val = (itemsT f o L (a.setIfInBounds (C.name - o) (f C i₀).val)).val := by simp only [itemsT, hc, val_bind, val_writeA]
      have e2 : (itemsT f o (C :: L) a).cost = 1 + ((f C i₀).cost + (1 + (itemsT f o L (a.setIfInBounds (C.name - o) (f C i₀).val)).cost)) := by simp only [itemsT, hc, cost_bind, cost_tick, val_writeA, cost_writeA]
      intro r
      refine ⟨by show (itemsT f o (C :: L) a).val.size = _; rw [e1, h1, Array.size_setIfInBounds], fun C' i hC' hi => ?_, fun j hj => ?_, fun c hcc => ?_⟩
      · show (itemsT f o (C :: L) a).val[_]? = _
        rw [e1]
        rcases List.mem_cons.1 hC' with rfl | k
        · rw [h3 _ fun C'' k => (p1 C'' k).symm, Array.getElem?_setIfInBounds_self_of_lt lt]
          rw [hc] at hi; rw [Option.some.inj hi]
        · exact h2 C' i k (by rw [Array.getElem?_setIfInBounds_ne (p1 C' k)]; exact hi)
      · show (itemsT f o (C :: L) a).val[_]? = _
        rw [e1, h3 j fun C' k => hj C' (List.mem_cons_of_mem _ k), Array.getElem?_setIfInBounds_ne (hj C List.mem_cons_self)]
      · show (itemsT f o (C :: L) a).cost ≤ _
        have a1 := hcc C List.mem_cons_self i₀ hc
        have := h4 c fun C' k i hi => hcc C' (List.mem_cons_of_mem _ k) i (by rw [Array.getElem?_setIfInBounds_ne (p1 C' k)] at hi; exact hi)
        rw [e2]; simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

/-! ### The changes to the terms -/

/-- **What the table and the list have**: the term `C` has got `G C`; the list has the terms that have got something, once. -/
structure Dealt (g : Gen) (o m : ℕ) (G : Term → List Shift) (r : Table (List Shift) × List Term) : Prop where
  tab : ∃ F, Table.Is 0 (m : ℤ) r.1 F ∧ ∀ C ∈ g.terms, F ((C.name - o : ℕ) : ℤ) = if G C = [] then none else some (G C)
  once : r.2.Nodup
  mem : ∀ C, C ∈ r.2 ↔ C ∈ g.terms ∧ G C ≠ []

theorem Dealt.congr {g : Gen} {o m : ℕ} {G G' : Term → List Shift} {r : Table (List Shift) × List Term} (h : Dealt g o m G r) (e : ∀ C ∈ g.terms, G' C = G C) : Dealt g o m G' r := by
  obtain ⟨F, f1, f2⟩ := h.tab
  exact ⟨⟨F, f1, fun C hC => by rw [e C hC]; exact f2 C hC⟩, h.once, fun C => (h.mem C).trans (and_congr_right fun hC => by rw [e C hC])⟩

variable {g : Gen} {o m : ℕ}

open Classical in
theorem giveT_spec {P : Price} (hP : TableGood Table.Is P) (hr : ∀ C ∈ g.terms, C.name - o ≤ m) (inj : ∀ C ∈ g.terms, ∀ C' ∈ g.terms, C.name - o = C'.name - o → C = C') (u : Shift) :
    ∀ (A : List Term) (G : Term → List Shift) (r : Table (List Shift) × List Term), (∀ C ∈ A, C ∈ g.terms) → A.Nodup → Dealt g o m G r →
      Dealt g o m (fun C => if C ∈ A then u :: G C else G C) (giveT o u A r).val ∧ (giveT o u A r).cost ≤ (2 * P.unit m 0 + 1) * A.length + 1
  | [], G, r, _, _, h => ⟨h.congr fun C _ => if_neg List.not_mem_nil, by simp [giveT]⟩
  | C :: A, G, r, hA, hn, h => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hn
    have hC := hA C List.mem_cons_self
    obtain ⟨F, f1, f2⟩ := h.tab
    obtain ⟨⟨g1, g2⟩, p⟩ := (hP (List Shift) m 0 (m : ℤ) (Int.natCast_nonneg _) (by omega)).2 r.1 F f1 ((C.name - o : ℕ) : ℤ) (Int.natCast_nonneg _) (by have := hr C hC; omega)
    obtain ⟨p1, p2⟩ := p (u :: ((F ((C.name - o : ℕ) : ℤ)).getD []))
    set w := r.1.get ((C.name - o : ℕ) : ℤ) with ew
    set T := r.1.put ((C.name - o : ℕ) : ℤ) (u :: ((F ((C.name - o : ℕ) : ℤ)).getD [])) with eT
    have wG : (F ((C.name - o : ℕ) : ℤ)).getD [] = G C := by rw [f2 C hC]; split_ifs with k; exacts [k.symm, rfl]
    set R : List Term := match F ((C.name - o : ℕ) : ℤ) with | none => C :: r.2 | some _ => r.2 with eR
    have stp : Dealt g o m (fun C' => if C' = C then u :: G C' else G C') (T.val, R) := by
      refine ⟨⟨_, p1, fun C' hC' => ?_⟩, ?_, fun C' => ?_⟩
      · by_cases e : C' = C
        · subst e; simp only [if_true, reduceCtorEq, if_false]; rw [wG]
        · have ne : ¬ ((C'.name - o : ℕ) : ℤ) = ((C.name - o : ℕ) : ℤ) := fun k => e (inj C' hC' C hC (by exact_mod_cast k))
          simp only [if_neg e, if_neg ne]; exact f2 C' hC'
      · show R.Nodup
        rw [eR, f2 C hC]
        split_ifs with k
        · exact List.nodup_cons.2 ⟨fun q => ((h.mem C).1 q).2 k, h.once⟩
        · exact h.once
      · show C' ∈ R ↔ _
        rw [eR, f2 C hC]
        by_cases k : G C = []
        · rw [if_pos k]
          simp only [List.mem_cons]
          by_cases e : C' = C
          · subst e; simp [hC]
          · simp only [e, false_or, if_false]; exact h.mem C'
        · rw [if_neg k]
          by_cases e : C' = C
          · subst e; simp only [if_true]; exact (h.mem C').trans ⟨fun q => ⟨q.1, by simp⟩, fun q => ⟨q.1, k⟩⟩
          · simp only [e, if_false]; exact h.mem C'
    obtain ⟨i1, i2⟩ := giveT_spec hP hr inj u A _ (T.val, R) (fun C' k => hA C' (List.mem_cons_of_mem _ k)) n2 stp
    have e1 : (giveT o u (C :: A) r).val = (giveT o u A (T.val, R)).val := by simp only [giveT, val_bind, ← ew, g1, ← eT]; rfl
    have e2 : (giveT o u (C :: A) r).cost = 1 + (w.cost + (T.cost + (giveT o u A (T.val, R)).cost)) := by simp only [giveT, cost_bind, cost_tick, val_bind, ← ew, g1, ← eT]; rfl
    rw [e1, e2]
    refine ⟨i1.congr fun C' _ => ?_, by rw [List.length_cons, Nat.mul_add]; omega⟩
    by_cases e : C' = C
    · subst e; simp [n1]
    · simp only [List.mem_cons, e, false_or, if_false]

/-- The logs find the terms that see a height. -/
def Finds (x : Desk₀) (g : Gen) (K : ℕ) : Prop := ∀ y, (x.log.hit g y).val = g.terms.filter (fun C => decide (C.dom.Sees y)) ∧ (x.log.hit g y).cost ≤ K * ((x.log.hit g y).val.length + 1) ∧ (g.terms.filter fun C => decide (C.dom.Sees y)).length ≤ K

/-- The price of dealing one change. -/
def dealP (K p : ℕ) : ℕ := 2 * (K * (K + 1)) + 2 * (K + 1) + 2 * ((2 * p + 1) * K + 1) + 1

/-- **Every change is with the terms that it cuts.** -/
theorem dealT_spec {P : Price} {K : ℕ} (hP : TableGood Table.Is P) (hn : g.terms.Nodup) (hr : ∀ C ∈ g.terms, C.name - o ≤ m) (inj : ∀ C ∈ g.terms, ∀ C' ∈ g.terms, C.name - o = C'.name - o → C = C') (hp : ∀ C ∈ g.terms, C.dom.r₂ ≤ C.dom.c₂) {x : Desk₀} (hf : Finds x g K) :
    ∀ L : List Shift, Dealt g o m (fun C => cutting C.dom.r₁ C.dom.r₂ L) (dealT x g o m L).val ∧ (dealT x g o m L).cost ≤ dealP K (P.unit m 0) * L.length + P.unit m 0
  | [] => by
    obtain ⟨⟨s1, s2⟩, -⟩ := hP (List Shift) m 0 (m : ℤ) (Int.natCast_nonneg _) (by omega)
    exact ⟨⟨⟨_, s1, fun C _ => rfl⟩, List.nodup_nil, fun C => ⟨fun h => absurd h List.not_mem_nil, fun h => absurd rfl h.2⟩⟩, by simpa [dealT] using s2⟩
  | u :: L => by
    classical
    obtain ⟨i1, i2⟩ := dealT_spec hP hn hr inj hp hf L
    obtain ⟨a1, a2, a3⟩ := hf u.2.1
    obtain ⟨b1, b2, b3⟩ := hf (u.2.2.1 + 1)
    rw [a1] at a2; rw [b1] at b2
    set A := (g.terms.filter fun C => decide (C.dom.Sees u.2.1)).filter (cutsRow u.2.1) with eA
    set A' := (g.terms.filter fun C => decide (C.dom.Sees (u.2.2.1 + 1))).filter (fun C => cutsRow (u.2.2.1 + 1) C && !cutsRow u.2.1 C) with eA'
    have lA : A.length ≤ K := (List.length_filter_le _ _).trans a3
    have lA' : A'.length ≤ K := (List.length_filter_le _ _).trans b3
    obtain ⟨j1, j2⟩ := giveT_spec hP hr inj u A _ _ (fun C h => (List.mem_filter.1 (List.mem_filter.1 h).1).1) ((hn.filter _).filter _) i1
    obtain ⟨k1, k2⟩ := giveT_spec hP hr inj u A' _ _ (fun C h => (List.mem_filter.1 (List.mem_filter.1 h).1).1) ((hn.filter _).filter _) j1
    have e1 : (dealT x g o m (u :: L)).val = (giveT o u A' (giveT o u A (dealT x g o m L).val).val).val := by simp only [dealT, val_bind, val_filterL, a1, b1, ← eA, ← eA']
    have e2 : (dealT x g o m (u :: L)).cost = 1 + ((dealT x g o m L).cost + ((x.log.hit g u.2.1).cost + (((g.terms.filter fun C => decide (C.dom.Sees u.2.1)).length + 1) + ((x.log.hit g (u.2.2.1 + 1)).cost + (((g.terms.filter fun C => decide (C.dom.Sees (u.2.2.1 + 1))).length + 1) +
        ((giveT o u A (dealT x g o m L).val).cost + (giveT o u A' (giveT o u A (dealT x g o m L).val).val).cost)))))) := by simp only [dealT, cost_bind, cost_tick, val_bind, val_filterL, cost_filterL, a1, b1, ← eA, ← eA']
    rw [e1, e2]
    refine ⟨k1.congr fun C hC => ?_, ?_⟩
    · have m1 : C ∈ A ↔ (C.dom.r₁ < u.2.1 ∧ u.2.1 ≤ C.dom.r₂) := by
        rw [eA, List.mem_filter, List.mem_filter]
        have := hp C hC
        simp only [hC, cutsRow, decide_eq_true_eq, true_and, Box.Sees]
        omega
      have m2 : C ∈ A' ↔ (C.dom.r₁ ≤ u.2.2.1 ∧ u.2.2.1 < C.dom.r₂) ∧ ¬ (C.dom.r₁ < u.2.1 ∧ u.2.1 ≤ C.dom.r₂) := by
        rw [eA', List.mem_filter, List.mem_filter]
        have := hp C hC
        simp only [hC, cutsRow, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, true_and, Box.Sees]
        omega
      have cp : Cuts C.dom.r₁ C.dom.r₂ u → cutting C.dom.r₁ C.dom.r₂ (u :: L) = u :: cutting C.dom.r₁ C.dom.r₂ L := fun h => List.filter_cons_of_pos (decide_eq_true h)
      have cn : ¬ Cuts C.dom.r₁ C.dom.r₂ u → cutting C.dom.r₁ C.dom.r₂ (u :: L) = cutting C.dom.r₁ C.dom.r₂ L := fun h => List.filter_cons_of_neg (by simpa using h)
      by_cases c1 : C.dom.r₁ < u.2.1 ∧ u.2.1 ≤ C.dom.r₂
      · rw [cp (Or.inl c1), if_neg fun h => (m2.1 h).2 c1, if_pos (m1.2 c1)]
      · by_cases c2 : C.dom.r₁ ≤ u.2.2.1 ∧ u.2.2.1 < C.dom.r₂
        · rw [cp (Or.inr c2), if_pos (m2.2 ⟨c2, c1⟩), if_neg fun h => c1 (m1.1 h)]
        · rw [cn (fun h => h.elim c1 c2), if_neg fun h => c2 (m2.1 h).1, if_neg fun h => c1 (m1.1 h)]
    · have x1 := Nat.mul_le_mul_left K (Nat.succ_le_succ a3)
      have x2 := Nat.mul_le_mul_left K (Nat.succ_le_succ b3)
      have x3 := Nat.mul_le_mul_left (2 * P.unit m 0 + 1) lA
      have x4 := Nat.mul_le_mul_left (2 * P.unit m 0 + 1) lA'
      rw [List.length_cons, Nat.mul_add, Nat.mul_one]
      unfold dealP at i2 ⊢
      simp only [Nat.succ_eq_add_one] at *
      omega

end RangeLIS.Curve.Quest
