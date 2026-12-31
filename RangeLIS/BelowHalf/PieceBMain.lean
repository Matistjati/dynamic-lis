module

public import RangeLIS.BelowHalf.PieceBApply
public import RangeLIS.BelowHalf.PieceDPrice

/-!
# Part 7, chunk 3: the names of a piece are correct and cheap

**`namesGood`**: from the contract of one term (`TermGood`, the hypothesis), `NamesGood` holds for every choice of the imported programs `K`, with `V := NameAt K Q` and one price
that does not depend on `K`. The parts: `name_does` (here), `ask_does`, `shift_does`, `apply_does`, and `namesPrice`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock

variable {σs σl : Type}

/-- **The first version.** Its table is empty. -/
theorem name_does {K : Inner σs σl} {A : Setup} {κ : ℕ} {s : Inst σs σl} {i : ℤ} {Q P Pt Pv : Price} (T : Tools Q P Pt Pv) (H : Scene K A κ s i) :
    let r := name A.q A.I s i
    r.cost ≤ κ + Pv.unit A.q.n 0 + Pt.unit (tabN A.q) 0 ∧ NameAt K Q A κ s i (A.W.F i) A.Z₀ r.val := by
  intro r
  obtain ⟨a1, a2⟩ := H.good.reads.low i H.i0 H.i1
  have hgt := H.good.spot.heights
  have low := H.low
  obtain ⟨b1, b2⟩ := (T.vec A.q.n κ (A.W.lo i) A.q.b (.points (A.I.wt i)) (A.W.F i) low.2 (by omega) (H.cold ⟨i, A.W.lo i, (Vec.start (A.W.lo i) A.q.b).val,
    (Table.start s.birth.lo s.birth.hi).val⟩ rfl)).1
  obtain ⟨c1, c2⟩ := (T.table TermName (tabN A.q) s.birth.lo s.birth.hi H.table.1 H.table.2).1
  have := H.le
  constructor
  · simp only [r, name, cost_bind, cost_pure, a1]; omega
  · have ev : r.val = ⟨i, A.W.lo i, (Vec.start (A.W.lo i) A.q.b).val, (Table.start s.birth.lo s.birth.hi).val⟩ := by
      simp only [r, name, val_bind, val_pure, a1]
    rw [ev]
    exact ⟨rfl, rfl, b1 False, _, c1, fun e _ _ => ⟨fun _ _ _ => rfl, Still.refl⟩⟩

/-- **The names of a piece.** The only hypothesis is the contract of one term. -/
def namesGood {Q P : Price} (hT : TermGood Q P) :
    {R : Price // ∀ (σs σl : Type) (K : Inner σs σl), NamesGood K (fun A κ s i β Z v => NameAt K Q A κ s i β Z v) R} := by
  obtain ⟨Pt, hA⟩ := tableGood
  obtain ⟨Pv, hB⟩ := vecGood
  obtain ⟨R, hR⟩ := namesPrice P Pt Pv
  have T : Tools Q P Pt Pv := ⟨hT, hA, hB⟩
  refine ⟨R, fun σs σl K A κ s hA hκ hs => ?_⟩
  intro q I W u i i0 i1
  have H : Scene K A κ s i := ⟨hA, hκ, hs, i0, i1⟩
  obtain ⟨r1, r2, r3, r4⟩ := hR A.q κ hA.spot.bins.2
  have low := H.low
  obtain ⟨n1, n2⟩ := name_does T H
  refine ⟨⟨n2, n1.trans r1⟩, fun Z g β v hZ hg hv hc => ⟨fun j h1 h2 => ?_, fun up c d => ?_, fun t up Z' D hc' => ?_⟩⟩
  · obtain ⟨G, hG⟩ := whole_exists low.2 β (A.q.H Z)
    obtain ⟨a1, a2, a3, a4⟩ := ask_does T H ⟨hZ, hg, hv, hc⟩ hG h1 h2
    have e : {t | A.q.Wins Z (A.W.lo i) β j t} = {z | Meet.Wins (A.q.whole (A.W.lo i)) β (A.q.H Z) G z j} := Set.ext fun z => wins_iff hG h1 h2
    refine ⟨⟨(out_iff hG h1 h2).2 a2, ?_, ?_⟩, a1.trans r2⟩
    · rw [e]; exact a3
    · rw [e]; exact a4
  · obtain ⟨a1, a2⟩ := shift_does T H ⟨hZ, hg, hv, hc⟩ up c d
    exact ⟨a2, a1.trans r3⟩
  · obtain ⟨a1, a2⟩ := apply_does T H hv D hc hc'
    exact ⟨a2, a1.trans r4⟩

end RangeLIS.BelowHalf.Piece
