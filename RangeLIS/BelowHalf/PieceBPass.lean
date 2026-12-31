module

public import RangeLIS.BelowHalf.PieceBAsk

/-!
# Part 7, the names: an edit of the input, the states of the terms

The weights of a term are normalized by its first site `f`. One more on `c … d` changes them only if the term has sites on both sides of an end: `f < c ≤ h` (`Low`), then
`c … d` is changed; or `c ≤ f ≤ d < h` (`High`), then the opposite change comes to `d + 1 … h`.

* `shiftOne_does`: one term. `shiftAll_does`: a list of terms; the changes are computed from the old table, so the order is free.
* **`both_ends`**: after the two passes the table is right for the new vector.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock

variable {σs σl : Type}

/-- The state `N` of the term is right for `β` and `Z`. -/
def Right_ (K : Inner σs σl) (Q : Price) (A : Setup) (κ : ℕ) (s : Inst σs σl) (i : ℤ) (β : ℤ → ℤ) (Z : List Point) (e : Entry) (N : TermName) : Prop :=
  ∀ B, (s.birth.get e.id).val = some B → TermAt K A.q A.I A.W e.term (Q.unit A.q.n κ) Z i (fun z => β z - β (A.from i e.term)) B N

/-- The test of `shiftOne`. -/
def Hit (A : Setup) (i c y : ℤ) (e : Entry) : Prop := e.term.l ≤ y ∧ y ≤ e.term.h ∧ A.from i e.term < y ∧ (y = c ∨ c ≤ A.from i e.term)

/-- The steps for one term. -/
def shiftC (P Pt : Price) (q : Spot) (κ : ℕ) : ℕ := termC P Pt q κ + q.unit P κ + Pt.unit (tabN q) 0

/-- What a pass over the list `es` does with the table. -/
def Passes (K : Inner σs σl) (Q : Price) (A : Setup) (κ : ℕ) (s : Inst σs σl) (i : ℤ) (β : ℤ → ℤ) (Z : List Point) (S : Entry → Prop) (F F' : ℤ → Option TermName) : Prop :=
  ∀ e ∈ s.p.entries, (S e → ∃ N, F' e.id = some N ∧ Right_ K Q A κ s i β Z e N) ∧ (¬ S e → F' e.id = F e.id)

section Pass

variable {K : Inner σs σl} {A : Setup} {κ : ℕ} {s : Inst σs σl} {i : ℤ} {Q P Pt Pv : Price} {β β' : ℤ → ℤ} {Z Z' : List Point} {v : Name} {g : Geo σs σl} {e : Entry}
  {F F₁ : ℤ → Option TermName} {c d y : ℤ} {up : Bool} {Tb : Table TermName}

/-- One entry more in the table. -/
theorem Scene.put (H : Scene K A κ s i) (hA : TableGood Table.Is Pt) (ht : Table.Is s.birth.lo s.birth.hi Tb F) (he : e ∈ s.p.entries) {N : TermName}
    (hN : Right_ K Q A κ s i β Z e N) : (Tb.put e.id N).cost ≤ Pt.unit (tabN A.q) 0 ∧
      ∃ F', Table.Is s.birth.lo s.birth.hi (Tb.put e.id N).val F' ∧ Passes K Q A κ s i β Z (fun x => x = e) F F' := by
  obtain ⟨r1, r2⟩ := H.laid.range e he
  obtain ⟨-, a⟩ := (hA TermName (tabN A.q) s.birth.lo s.birth.hi H.table.1 H.table.2).2 Tb F ht e.id r1 r2
  refine ⟨(a N).2, _, (a N).1, fun x hx => ⟨?_, fun h => ?_⟩⟩
  · rintro rfl; exact ⟨N, ite_eq_left rfl, hN⟩
  · exact ite_eq_right fun h' => h (H.same hx he (by exact_mod_cast h'))

variable (T : Tools Q P Pt Pv) (H : Scene K A κ s i) (N : Now K Q A κ s i g Z β v)
include T H N

theorem shiftOne_does (hcd : c ≤ d) (hy : y = c ∨ y = d + 1) (ht : Table.Is s.birth.lo s.birth.hi Tb F) (he : e ∈ s.p.entries) :
    (shiftOne K A.q A.I s g v up c d y e Tb).cost ≤ shiftC P Pt A.q κ ∧
      ∃ F', Table.Is s.birth.lo s.birth.hi (shiftOne K A.q A.I s g v up c d y e Tb).val F' ∧
        Passes K Q A κ s i (shifted up c d β) Z (fun x => x = e ∧ Hit A i c y x) F F' := by
  have ef : max v.lo e.term.l = A.from i e.term := by rw [N.name.lo_eq]; rfl
  have test : (e.term.l ≤ y ∧ y ≤ e.term.h ∧ A.from i e.term < y ∧ (y = c ∨ c ≤ A.from i e.term)) ↔ Hit A i c y e := Iff.rfl
  by_cases hh : Hit A i c y e
  · have hl : A.W.lo i ≤ e.term.h := (le_max_left _ _ : A.W.lo i ≤ A.from i e.term).trans (hh.2.2.1.le.trans hh.2.1)
    obtain ⟨t1, -, t2⟩ := H.termOf_does T.term T.table N.name N.shows_ he
    obtain ⟨B, G, M, t3, t4, t5, t6⟩ := t2 hl
    obtain ⟨B', b1, b2, b3, b4⟩ := H.born he
    obtain rfl : B = B' := Option.some.inj (t4.symm.trans b1)
    obtain ⟨-, G', g2, g3⟩ := N.shows_ e he
    obtain rfl : G = G' := Option.some.inj (t5.symm.trans g2)
    have D := ((T.term σs σl K A.q A.I A.W e.term κ κ A.Z₀ (A.layers e) B H.good.spot.cols.1 (H.takes he) (H.layers_length he) b3 b4 i H.i0 H.i1 hl).2
      Z _ M G N.holds.sorted t6 (g3 B b1)).2.1
    -- the new state, in both cases
    have key : ∃ r : Steps TermName, (if y = c then weightTerm K A.q A.I e.term B G M up c d else weightTerm K A.q A.I e.term B G M (!up) y e.term.h) = r ∧
        r.cost ≤ A.q.unit P κ ∧ Right_ K Q A κ s i (shifted up c d β) Z e r.val := by
      refine ⟨_, rfl, ?_⟩
      have h3 := hh.2.2
      split_ifs with hc
      · obtain ⟨d1, d2⟩ := D up c d
        refine ⟨d1, fun B' hB' => ?_⟩
        obtain rfl : B = B' := Option.some.inj (b1.symm.trans hB')
        refine d2.congr b4 fun z hz => ?_
        have hz := H.ok_iff.1 hz
        simp only [shifted]
        rw [ite_eq_right (show ¬ (c ≤ A.from i e.term ∧ A.from i e.term ≤ d) by omega)]
        ring
      · obtain ⟨d1, d2⟩ := D (!up) y e.term.h
        have hy : y = d + 1 := hy.resolve_left hc
        have h4 := h3.2.resolve_left hc
        refine ⟨d1, fun B' hB' => ?_⟩
        obtain rfl : B = B' := Option.some.inj (b1.symm.trans hB')
        refine d2.congr b4 fun z hz => ?_
        have hz := H.ok_iff.1 hz
        have sg : sign (!up) = - sign up := by cases up <;> rfl
        simp only [shifted, sg]
        rw [ite_eq_left (show c ≤ A.from i e.term ∧ A.from i e.term ≤ d by omega)]
        by_cases hd : z ≤ d
        · rw [ite_eq_left (show c ≤ z ∧ z ≤ d by omega), ite_eq_right (show ¬ (y ≤ z ∧ z ≤ e.term.h) by omega)]; ring
        · rw [ite_eq_right (show ¬ (c ≤ z ∧ z ≤ d) by omega), ite_eq_left (show y ≤ z ∧ z ≤ e.term.h by omega)]; ring
    obtain ⟨r, k1, k2, k3⟩ := key
    obtain ⟨p1, F', p2, p3⟩ := H.put T.table ht he k3
    have ht' := test.2 hh
    have k0 : (if y = c then (weightTerm K A.q A.I e.term B G M up c d >>= fun N => Tb.put e.id N) else (weightTerm K A.q A.I e.term B G M (!up) y e.term.h >>=
        fun N => Tb.put e.id N)) = (r >>= fun N => Tb.put e.id N) := by rw [← k1]; split_ifs <;> rfl
    refine ⟨?_, F', ?_, fun x hx => ⟨fun hx' => (p3 x hx).1 hx'.1, fun hx' => (p3 x hx).2 fun h => hx' ⟨h, h ▸ hh⟩⟩⟩
    · simp only [shiftOne, cost_bind, ef, ite_eq_left ht', t3, k0, shiftC]; omega
    · simp only [shiftOne, val_bind, ef, ite_eq_left ht', t3, k0]; exact p2
  · have ht' := mt test.1 hh
    refine ⟨?_, F, ?_, fun x _ => ⟨fun h => absurd (h.1 ▸ h.2) hh, fun _ => rfl⟩⟩
    · simp only [shiftOne, cost_bind, ef, ite_eq_right ht', cost_pure]; exact Nat.zero_le _
    · simp only [shiftOne, val_bind, ef, ite_eq_right ht', val_pure]; exact ht

theorem shiftAll_does (hcd : c ≤ d) (hy : y = c ∨ y = d + 1) : ∀ (es : List Entry) (Tb : Table TermName) (F : ℤ → Option TermName), (∀ e ∈ es, e ∈ s.p.entries) →
    Table.Is s.birth.lo s.birth.hi Tb F → (shiftAll K A.q A.I s g v up c d y es Tb).cost ≤ (shiftC P Pt A.q κ + 1) * es.length + 1 ∧
      ∃ F', Table.Is s.birth.lo s.birth.hi (shiftAll K A.q A.I s g v up c d y es Tb).val F' ∧
        Passes K Q A κ s i (shifted up c d β) Z (fun x => x ∈ es ∧ Hit A i c y x) F F'
  | [], Tb, F, _, ht => ⟨by simp [shiftAll], F, ht, fun x _ => ⟨fun h => by simp at h, fun _ => rfl⟩⟩
  | e :: es, Tb, F, hs, ht => by
    obtain ⟨a1, F₁, a2, a3⟩ := shiftOne_does (up := up) T H N hcd hy ht (hs e List.mem_cons_self)
    obtain ⟨b1, F₂, b2, b3⟩ := shiftAll_does hcd hy es _ F₁ (fun x hx => hs x (List.mem_cons_of_mem _ hx)) a2
    refine ⟨?_, F₂, ?_, fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
    · simp only [shiftAll, cost_bind, cost_tick, List.length_cons]
      have : (shiftC P Pt A.q κ + 1) * (es.length + 1) = (shiftC P Pt A.q κ + 1) * es.length + (shiftC P Pt A.q κ + 1) := by ring
      omega
    · simp only [shiftAll, val_bind]; exact b2
    · by_cases h1 : x ∈ es ∧ Hit A i c y x
      · exact (b3 x hx).1 h1
      · rw [(b3 x hx).2 h1]
        exact (a3 x hx).1 ⟨(List.mem_cons.1 h.1).resolve_right fun h' => h1 ⟨h', h.2⟩, h.2⟩
    · rw [(b3 x hx).2 fun h' => h ⟨List.mem_cons_of_mem _ h'.1, h'.2⟩]
      exact (a3 x hx).2 fun h' => h ⟨h'.1 ▸ List.mem_cons_self, h'.2⟩

omit T N in
/-- **A term that no end meets keeps its state**; so after both passes every state is right. -/
theorem both_ends (hcd : c ≤ d) {F₀ F₁ F₂ : ℤ → Option TermName} (h₀ : ∀ e ∈ s.p.entries, Known K Q A κ s i β Z e (F₀ e.id))
    (h₁ : Passes K Q A κ s i (shifted up c d β) Z (fun x => x ∈ (nearS c s.p).val ∧ Hit A i c c x) F₀ F₁)
    (h₂ : Passes K Q A κ s i (shifted up c d β) Z (fun x => x ∈ (nearS (d + 1) s.p).val ∧ Hit A i c (d + 1) x) F₁ F₂) :
    ∀ e ∈ s.p.entries, Known K Q A κ s i (shifted up c d β) Z e (F₂ e.id) := by
  intro e he hl
  have L := H.lies he
  have near : ∀ y, e.term.l ≤ y → y ≤ e.term.h → e ∈ (nearS y s.p).val := fun y a b => H.near_has he a (b.trans L.right)
  have done : ∀ {o : Option TermName}, (∃ N, o = some N ∧ Right_ K Q A κ s i (shifted up c d β) Z e N) → Known K Q A κ s i (shifted up c d β) Z e o := by
    rintro _ ⟨N, rfl, h⟩ _; exact h
  by_cases c2 : Hit A i c (d + 1) e
  · exact done ((h₂ e he).1 ⟨near _ c2.1 c2.2.1, c2⟩) hl
  rw [(h₂ e he).2 fun h => c2 h.2]
  by_cases c1 : Hit A i c c e
  · exact done ((h₁ e he).1 ⟨near _ c1.1 c1.2.1, c1⟩) hl
  rw [(h₁ e he).2 fun h => c1 h.2]
  have f1 : e.term.l ≤ A.from i e.term := le_max_right _ _
  have same : ∀ z, A.from i e.term ≤ z → z ≤ e.term.h →
      shifted up c d β z - shifted up c d β (A.from i e.term) = β z - β (A.from i e.term) := by
    intro z z1 z2
    unfold Hit at c1 c2
    simp only [shifted]
    by_cases p : c ≤ A.from i e.term ∧ A.from i e.term ≤ d
    · rw [ite_eq_left p, ite_eq_left (show c ≤ z ∧ z ≤ d by omega)]; ring
    · rw [ite_eq_right p, ite_eq_right (show ¬ (c ≤ z ∧ z ≤ d) by omega)]; ring
  have k := h₀ e he hl
  rcases hF : F₀ e.id with _ | N <;> rw [hF] at k
  · exact ⟨fun z z1 z2 => (same z z1 z2).trans (k.1 z z1 z2), k.2⟩
  · intro B hB
    obtain ⟨B', b1, -, -, b4⟩ := H.born he
    obtain rfl : B = B' := Option.some.inj (hB.symm.trans b1)
    exact (k B hB).congr b4 fun z hz => same z (H.ok_iff.1 hz).1 (H.ok_iff.1 hz).2

end Pass

end RangeLIS.BelowHalf.Piece
