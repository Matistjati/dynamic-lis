import RangeLIS.PaperText.KTieRun
import RangeLIS.BelowHalf.PieceDRepair

/-!
# The small piece of the text: a ticket, the live maxima

"In each changed term we carry out the change of the live maxima by `lem:live`."  `repairOne_doesT`: one term, with `J_η`; `repairAllT_does`: a list; **`repairedT`**: the new version is right for the points after the event, and in the other terms nothing changes.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Piece
open RangeLIS.Steps WaveLIS RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Sel
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins Edit)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock

variable {σs σl : Type}

section Repair

variable {K : Piece.Inner σs σl} {A : Setup} {κ : ℕ} {s : Inst σs σl} {i : ℤ} {Q P Pt Pv : Price} {β : ℤ → ℤ} {Z Z' : List Point} {v : NameT} {e : Entry}
  {F : ℤ → Option TermVerT} {up : Bool} {Tb : Table TermVerT} {t : Ticket σs σl}
  (T : ToolsT Q P Pt Pv) (H : Scene K A κ s i) (hv : NameAtT K Q A κ s i β Z v) (R : Brings K A κ s t up Z Z')

include T H hv R

/-- **One touched term** that the input can use. -/
theorem repairOne_doesT (hc : Covered A.q A.Z₀ Z) (hc' : Covered A.q A.Z₀ Z') {x : Entry × TermEdit} (hx : x ∈ t.ts) (hl : A.W.lo i ≤ x.1.term.h) :
    ∃ B G G' N, (termOfT K A.q A.I s t.g v x.1).val = some ⟨B, G, N⟩ ∧ (geoAt s t.g' x.1.id).val = some G' ∧
      (repairT K A.q A.I x.1.term B G G' N t.up x.2).cost ≤ A.q.unit P κ ∧
      Right_T K Q A κ s i β Z' x.1 (repairT K A.q A.I x.1.term B G G' N t.up x.2).val.1 ∧
      Told A s i up β Z Z' (x.1, (repairT K A.q A.I x.1.term B G G' N t.up x.2).val.2) := by
  obtain ⟨he, hit⟩ := R.hit x hx
  have L := H.lies he
  obtain ⟨-, -, t2⟩ := termOfT_does H T.term T.table hv R.old he
  obtain ⟨B, G, N, t3, t4, t5, t6⟩ := t2 hl
  obtain ⟨B', b1, b2, b3, b4⟩ := H.born he
  obtain rfl : B = B' := Option.some.inj (t4.symm.trans b1)
  obtain ⟨-, G₁, g2, g3⟩ := R.old x.1 he
  obtain rfl : G = G₁ := Option.some.inj (t5.symm.trans g2)
  obtain ⟨-, G', g4, g5⟩ := R.new x.1 he
  have dir := R.dir
  obtain ⟨r1, r2, r3⟩ := ((T.term σs σl K A.q A.I A.W x.1.term κ κ A.Z₀ (A.layers x.1) B H.good.spot.cols.1 (H.takes he) (H.layers_length he) b3 b4 i H.i0 H.i1 hl).2
    Z _ N G R.holds.1.sorted t6 (g3 B b1)).2.2 up Z' G' x.2 R.holds.2.sorted (g5 B b1) (hit B b1)
  rw [← dir] at r1 r2 r3
  have told := fun V V' hV hV' => r3 _ _ (H.sured hc he) (H.sured hc' he) (term_top (V := V) L hV (β (A.from i x.1.term))) (term_top (V := V') L hV' (β (A.from i x.1.term)))
  refine ⟨B, G, G', N, t3, g4, r1, fun B' hB' => ?_, he, hl, ?_, fun V V' hV hV' y hy => ?_⟩
  · obtain rfl : B = B' := Option.some.inj (b1.symm.trans hB')
    exact r2
  · obtain ⟨V, hV⟩ := rows_exists L hl β (A.q.H Z)
    obtain ⟨V', hV'⟩ := rows_exists L hl β (A.q.H Z')
    exact (told V V' hV hV').1
  · have := (told V V' hV hV').2 y hy
    rw [← dir]
    unfold bent at this ⊢
    dsimp only at this ⊢
    linarith

/-- **A list of touched terms.** -/
theorem repairAllT_does (hc : Covered A.q A.Z₀ Z) (hc' : Covered A.q A.Z₀ Z') : ∀ (xs : List (Entry × TermEdit)) (Tb : Table TermVerT) (F : ℤ → Option TermVerT),
    (∀ x ∈ xs, x ∈ t.ts) → Table.Is s.birth.lo s.birth.hi Tb F → let r := repairAllT K A.q A.I s t v xs Tb
      r.cost ≤ repC P Pt A.q κ * xs.length + 1 ∧ r.val.2.length ≤ xs.length ∧
      (∃ F', Table.Is s.birth.lo s.birth.hi r.val.1 F' ∧ PassesT K Q A κ s i β Z' (fun e => (∃ x ∈ xs, x.1 = e) ∧ A.W.lo i ≤ e.term.h) F F') ∧
      (∀ p ∈ r.val.2, Told A s i up β Z Z' p) ∧
      ∀ x ∈ xs, A.W.lo i ≤ x.1.term.h → ∃ p ∈ r.val.2, p.1 = x.1
  | [], Tb, F, _, ht => by
    simp only [repairAllT, cost_bind, cost_tick, cost_pure, val_bind, val_pure]
    exact ⟨by simp, le_rfl, ⟨F, ht, fun e _ => ⟨fun h => by simp at h, fun _ => rfl⟩⟩, by simp, by simp⟩
  | x :: xs, Tb, F, hs, ht => by
    have hx := hs x List.mem_cons_self
    have he := (R.hit x hx).1
    obtain ⟨t1, t0, -⟩ := termOfT_does H T.term T.table hv R.old he
    have g1 := (R.new x.1 he).1
    have m : repC P Pt A.q κ * (xs.length + 1) = repC P Pt A.q κ * xs.length + repC P Pt A.q κ := by ring
    by_cases hl : A.W.lo i ≤ x.1.term.h
    · obtain ⟨B, G, G', N, a1, a2, a3, a4, a5⟩ := repairOne_doesT T H hv R hc hc' hx hl
      obtain ⟨p1, F₁, p2, p3⟩ := putT H T.table ht he a4
      obtain ⟨b1, b2, ⟨F₂, b3, b4⟩, b5, b6⟩ := repairAllT_does hc hc' xs _ F₁ (fun y hy => hs y (List.mem_cons_of_mem _ hy)) p2
      simp only [repairAllT, cost_bind, cost_tick, cost_pure, val_bind, val_pure, a1, a2, List.length_cons]
      refine ⟨by unfold repC at m b1 ⊢; omega, by omega, ⟨F₂, b3, fun e hes => ⟨fun h => ?_, fun h => ?_⟩⟩, ?_, ?_⟩
      · by_cases h1 : (∃ y ∈ xs, y.1 = e) ∧ A.W.lo i ≤ e.term.h
        · exact (b4 e hes).1 h1
        · rw [(b4 e hes).2 h1]
          obtain ⟨⟨y, hy, hye⟩, hl'⟩ := h
          rcases List.mem_cons.1 hy with rfl | hy
          · exact (p3 e hes).1 hye.symm
          · exact absurd ⟨⟨y, hy, hye⟩, hl'⟩ h1
      · rw [(b4 e hes).2 fun h' => h ⟨h'.1.imp fun y hy => ⟨List.mem_cons_of_mem _ hy.1, hy.2⟩, h'.2⟩]
        exact (p3 e hes).2 fun h' => h ⟨⟨x, List.mem_cons_self, h'.symm⟩, h' ▸ hl⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact a5
        · exact b5 p hp
      · intro y hy hyl
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨_, List.mem_cons_self, rfl⟩
        · obtain ⟨p, hp, h⟩ := b6 y hy hyl
          exact ⟨p, List.mem_cons_of_mem _ hp, h⟩
    · have a1 := t0 (not_le.1 hl)
      obtain ⟨b1, b2, ⟨F₂, b3, b4⟩, b5, b6⟩ := repairAllT_does hc hc' xs Tb F (fun y hy => hs y (List.mem_cons_of_mem _ hy)) ht
      have skip : ∀ e, ((∃ y ∈ x :: xs, y.1 = e) ∧ A.W.lo i ≤ e.term.h) ↔ ((∃ y ∈ xs, y.1 = e) ∧ A.W.lo i ≤ e.term.h) := fun e => by
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, h⟩
          rcases List.mem_cons.1 hy with rfl | hy
          · exact absurd h hl
          · exact ⟨⟨y, hy, rfl⟩, h⟩
        · rintro ⟨⟨y, hy, rfl⟩, h⟩
          exact ⟨⟨y, List.mem_cons_of_mem _ hy, rfl⟩, h⟩
      simp only [repairAllT, cost_bind, cost_tick, val_bind, a1, List.length_cons]
      refine ⟨by unfold repC at m b1 ⊢; omega, by omega, ⟨F₂, b3, fun e hes => ?_⟩, b5, ?_⟩
      · dsimp only; rw [skip e]; exact b4 e hes
      · intro y hy hyl
        rcases List.mem_cons.1 hy with rfl | hy
        · exact absurd hyl hl
        · exact b6 y hy hyl

/-- **After the repair** the input is right for `Z'`, the intervals are told, and what is not in the list rests. -/
theorem repairedT (hc : Covered A.q A.Z₀ Z) (hc' : Covered A.q A.Z₀ Z') : let r := repairAllT K A.q A.I s t v t.ts v.t
    r.cost ≤ repC P Pt A.q κ * nearC A.q.n + 1 ∧ r.val.2.length ≤ nearC A.q.n ∧ NameAtT K Q A κ s i β Z' ⟨v.i, v.lo, v.b, r.val.1⟩ ∧
      (∀ p ∈ r.val.2, Told A s i up β Z Z' p) ∧
      ∀ e ∈ s.p.entries, A.W.lo i ≤ e.term.h → (∀ p ∈ r.val.2, p.1 ≠ e) → Still A.q e.term (A.layers e) Z Z' := by
  obtain ⟨F, f1, f2⟩ := hv.tab
  obtain ⟨b1, b2, ⟨F₂, b3, b4⟩, b5, b6⟩ := repairAllT_does T H hv R hc hc' t.ts v.t F (fun _ h => h) f1
  have few : t.ts.length ≤ nearC A.q.n := R.few.trans (perNode_le H.good.spot.bins.2)
  have rest : ∀ e ∈ s.p.entries, (∀ x ∈ t.ts, x.1 ≠ e) → Still A.q e.term (A.layers e) Z Z' := fun e he h =>
    R.rest e he fun x hx hid => h x hx (H.same (R.hit x hx).1 he hid)
  refine ⟨b1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ few) 1), b2.trans few, ⟨hv.i_eq, hv.lo_eq, hv.vec, F₂, b3, fun e he hl => ?_⟩, b5, fun e he hl h => ?_⟩
  · by_cases ht : ∃ x ∈ t.ts, x.1 = e
    · obtain ⟨N, n1, n2⟩ := (b4 e he).1 ⟨ht, hl⟩
      rw [n1]; exact n2
    · rw [(b4 e he).2 fun h => ht h.1]
      have S := rest e he fun x hx h => ht ⟨x, hx, h⟩
      have k := f2 e he hl
      rcases hF : F e.id with _ | N <;> rw [hF] at k
      · exact ⟨k.1, k.2.trans S⟩
      · intro B hB
        obtain ⟨B', b1, -, -, b4⟩ := H.born he
        obtain rfl : B = B' := Option.some.inj (hB.symm.trans b1)
        exact (k B hB).still b4 S
  · refine rest e he fun x hx hxe => ?_
    obtain ⟨p, hp, h'⟩ := b6 x hx (hxe ▸ hl)
    exact h p hp (h'.trans hxe)

end Repair

end RangeLIS.PaperText.Below
