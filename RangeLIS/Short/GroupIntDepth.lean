import RangeLIS.Short.GroupIntStep

/-!
# Short proof: lem:group-intervals, the invariant

**Paper:** "Otherwise, or if the box is refused, we halve it."  `bit_step`: one depth gives right turns and keeps `BitInv`; it halves at most `ν + refN` intervals.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Ordered Screen Piece Box Turn Fits kids own cutLow cutHigh kids_length kids_pairwise mem_kids own_le_length splits_append)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Short.Pass

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ}

/-- **One depth.** -/
theorem bit_step (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (hω : 1 ≤ ω) {N ν d : ℕ} (hN : 2 * (ν + refN ω cφ (C.I.own W u D).length (C.evts W u D f)) ≤ N) {Bs : List Bit} (I : BitInv C W (X.group f) u D f n N ν (d + 1) Bs) :
    let r := bitT (stationOf n C W K X u D f) Bs
    (List.Forall₂ (Fits (BitRuns C u D f) fun _ => appendL) Bs r.val ∧ BitInv C W (X.group f) u D f n N ν d (kids r.val)) ∧
      (r.cost ≤ bitN n ω κ cφ cρ (C.I.own W u D).length (C.evts W u D f) N ν ∧ r.val.length ≤ N ∧ own r.val ≤ N) := by
  intro r
  obtain ⟨m1, m2, m3⟩ := bitT_parts A hf hω I
  change List.Forall₂ _ Bs r.val at m1
  change r.val.countP _ ≤ _ at m2
  have br := I.breaks
  have ln := I.len
  have dp := I.dep
  have ee : L n + 2 - d = L n + 2 - (d + 1) + 1 := by omega
  have cut : ∀ S ∈ Bs, ∀ r, S.a.z + 1 < S.b.z → (r.i = S.i ∧ r.z = (S.a.z + S.b.z) / 2) → RepOk C W (X.group f) D f r → Told C W (X.group f) D f ⟨S.i, (S.a.z + S.b.z) / 2, (S.a.z + S.b.z) / 2, some S.a, some S.b, S.runs⟩ r →
      BitOk C W (X.group f) D f u n (L n + 2 - d) ⟨S.i, S.a, r, cutLow r.x S.runs⟩ ∧ BitOk C W (X.group f) D f u n (L n + 2 - d) ⟨S.i, r, S.b, cutHigh r.x S.runs⟩ := fun S hS r lt r1 r2 r3 => by
    rw [ee]; exact (I.ok S hS).cut A hf (by omega) r1 r2 r3
  have split : ∀ x y c, Turn.split x y c ∈ r.val → ∃ S ∈ Bs, ∃ r, S.a.z + 1 < S.b.z ∧ r.z = (S.a.z + S.b.z) / 2 ∧ (BitOk C W (X.group f) D f u n (L n + 2 - d) ⟨S.i, S.a, r, cutLow r.x S.runs⟩ ∧ BitOk C W (X.group f) D f u n (L n + 2 - d) ⟨S.i, r, S.b, cutHigh r.x S.runs⟩) ∧
      x = ⟨S.i, S.a, r, cutLow r.x S.runs⟩ ∧ y = ⟨S.i, r, S.b, cutHigh r.x S.runs⟩ := fun x y c h => by
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 h
    have := m1.get (i := j) (by have := m1.length_eq; omega) hj
    simp only [List.get_eq_getElem] at this
    obtain ⟨hS, ⟨B, e1, -⟩ | ⟨r, lt, r1, r2, r3, e3⟩⟩ := this
    · rw [he] at e1; cases e1
    · rw [he] at e3
      obtain ⟨rfl, rfl, -⟩ := Turn.split.inj e3
      exact ⟨_, hS, r, lt, r1.2, cut _ hS r lt r1 r2 r3, rfl, rfl⟩
  refine ⟨⟨m1.imp fun {S U} h => ?_, ⟨fun w hw => ?_, by omega, fun w hw => ?_, kids_pairwise I.ord (m1.imp fun {S U} h => ?_), ?_, ?_⟩⟩, m3, ?_, ?_⟩
  · obtain ⟨hS, ⟨B, rfl, e2, -⟩ | ⟨r, lt, r1, -, -, rfl⟩⟩ := h
    · exact e2
    · intro b b' hb hb'
      have z := r1.2
      simp only [BitRuns, val_appendL] at hb hb' ⊢
      exact splits_append (m := r.z - 1) (by omega) (by omega) hb (by rw [show r.z - 1 + 1 = r.z by omega]; exact hb')
  · obtain ⟨x, y, c, h1, h2⟩ := mem_kids hw
    obtain ⟨S, hS, r, lt, -, c, rfl, rfl⟩ := split x y c h1
    rcases h2 with rfl | rfl
    exacts [c.1, c.2]
  · obtain ⟨x, y, c, h1, h2⟩ := mem_kids hw
    obtain ⟨S, hS, r, lt, z, -, rfl, rfl⟩ := split x y c h1
    have := (I.short S hS).1
    have two : (2 : ℤ) ^ (d + 1) = 2 * 2 ^ d := by ring
    have even : d = 0 ∨ (2 : ℤ) ∣ 2 ^ d := by rcases d with _ | d; exacts [Or.inl rfl, Or.inr ⟨2 ^ d, by ring⟩]
    have : d ≠ 0 := fun h => by rw [h] at two this; norm_num at this; omega
    rcases h2 with rfl | rfl <;> exact ⟨by simp only; omega, by omega⟩
  · intro x y c hU
    obtain ⟨hS, ⟨B, rfl, -⟩ | ⟨r, lt, r1, -, -, rfl⟩⟩ := h
    · cases hU
    · obtain ⟨rfl, rfl, -⟩ := Turn.split.inj hU
      have z := r1.2
      unfold Bit.Before
      exact ⟨⟨le_rfl, le_rfl⟩, fun z h => ⟨⟨h.1, h.2⟩, h.1, by simp only; omega⟩, fun z h => ⟨⟨h.1, by simp only; omega⟩, h.1, h.2⟩⟩
  · refine le_trans ?_ br
    have key : ∀ {M : List Bit} {U : List (Turn Bit (List Piece) Unit)}, List.Forall₂ (fun S U => S ∈ Bs ∧ TurnOk C W (X.group f) u D f S U) M U → bitBreaks (kids U) ≤ bitBreaks M := by
      intro M U h
      induction h with
      | nil => simp [kids]
      | @cons S u M U h _ ih =>
        obtain ⟨hS, ⟨B, rfl, -⟩ | ⟨r, lt, r1, r2, r3, rfl⟩⟩ := h
        · simp only [kids, bitBreaks, List.map_cons, List.sum_cons] at ih ⊢; omega
        · obtain ⟨p, q⟩ := cut S hS r lt r1 r2 r3
          have p1 := splits_pos p.runs (p.hull A hf)
          have q1 := splits_pos q.runs (q.hull A hf)
          have := cut_length (q := r.x) (I.ok S hS).runs
          simp only [kids, bitBreaks, List.map_cons, List.sum_cons] at ih p1 q1 ⊢; omega
    exact key m1
  · rw [kids_length]; omega
  · rw [← m1.length_eq]; exact ln
  · refine (own_le_length _ 1 fun U hU b hb => ?_).trans (by rw [← m1.length_eq, Nat.one_mul]; exact ln)
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 hU
    have := m1.get (i := j) (by have := m1.length_eq; omega) hj
    simp only [List.get_eq_getElem] at this
    rw [he, hb] at this
    obtain ⟨hS, ⟨B, e1, -, e3⟩ | ⟨r, -, -, -, -, e3⟩⟩ := this
    · rw [Turn.done.inj e1]; exact e3
    · cases e3
end

end RangeLIS.Short.Grp
