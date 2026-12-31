import RangeLIS.PaperText.KPass
import RangeLIS.BelowHalf.PieceBShift

/-!
# The small piece of the text: a change of the input

**`shift_doesT`**: the new version is right, and "the interval on which `g_i` changes is found by binary search with (e), in the higher one of the two versions".
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Piece
open RangeLIS.Steps WaveLIS RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Sel
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins Edit Raised)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock

variable {σs σl : Type}

section Shift

variable {K : Piece.Inner σs σl} {A : Setup} {κ : ℕ} {s : Inst σs σl} {i : ℤ} {Q P Pt Pv : Price} {β : ℤ → ℤ} {Z : List Point} {v : NameT} {g : Geo σs σl}

variable (T : ToolsT Q P Pt Pv) (H : Scene K A κ s i) (N : NowT K Q A κ s i g Z β v)

include T H N

/-- **One more or one less on `c … d`.** -/
theorem shift_doesT (up : Bool) (c d : ℤ) : let r := shiftT K A.q A.I s g v up c d
    r.cost ≤ moveC P Pt Pv A.q κ ∧ NameAtT K Q A κ s i (shifted up c d β) Z r.val.1 ∧ A.q.Moves (A.W.lo i) up Z Z β (shifted up c d β) r.val.2 := by
  intro r
  obtain ⟨l1, l2⟩ := H.low
  have hgt := H.good.spot.heights
  have hq := H.good.spot.cols.1
  have hZ := N.holds.sorted
  obtain ⟨G, hG⟩ := whole_exists l2 β (A.q.H Z)
  obtain ⟨G', hG'⟩ := whole_exists l2 (shifted up c d β) (A.q.H Z)
  by_cases hcd : c ≤ d
  swap
  · have e : r = (return (v, (1, 0))) := by simp only [r, shiftT, ite_eq_right hcd]
    rw [e, shifted_none hcd]
    refine ⟨Nat.zero_le _, N.name, moves_of hG hG (fun h => absurd h (by simp)) fun j _ _ => ?_⟩
    simp only [val_pure]
    rw [ite_eq_right (show ¬ ((1 : ℤ) ≤ j ∧ j ≤ 0) by omega), add_zero]
  obtain ⟨F₀, t1, t2⟩ := N.name.tab
  obtain ⟨a1, F₁, a2, a3⟩ := shiftAllT_does (up := up) T H N hcd (Or.inl rfl) (nearS c s.p).val v.t F₀ (near_sub c s.p) t1
  obtain ⟨b1, F₂, b2, b3⟩ := shiftAllT_does (up := up) T H N hcd (Or.inr rfl) (nearS (d + 1) s.p).val _ F₁ (near_sub _ s.p) a2
  have vv := ((T.vec A.q.n κ (A.W.lo i) A.q.b (v.cold A.I) (A.W.F i) l2 (by omega) (coldT H v N.name.i_eq)).2 False v.b β (fun h => h.elim) N.name.vec).2.1 c d (sign up)
  obtain ⟨v1, v2⟩ := vv
  -- the new version
  generalize hT₁ : (shiftAllT K A.q A.I s g v up c d c (nearS c s.p).val v.t) = R₁ at a1 a2 b1 b2
  generalize hT₂ : (shiftAllT K A.q A.I s g v up c d (d + 1) (nearS (d + 1) s.p).val R₁.val) = R₂ at b1 b2
  generalize hb : v.b.add (v.cold A.I) c d (sign up) = Rb at v1 v2
  have new : NameAtT K Q A κ s i (shifted up c d β) Z ⟨v.i, v.lo, Rb.val, R₂.val⟩ := by
    refine ⟨N.name.i_eq, N.name.lo_eq, v1.congr fun z _ _ => ?_, F₂, b2, both_endsT H hcd t2 a3 b3⟩
    simp only [shifted]; split_ifs <;> ring
  have now' : NowT K Q A κ s i g Z (shifted up c d β) ⟨v.i, v.lo, Rb.val, R₂.val⟩ := ⟨N.holds, N.shows_, new, N.sure⟩
  set v' : NameT := ⟨v.i, v.lo, Rb.val, R₂.val⟩ with hv'
  set J := gains v.lo A.q.b (fun j => do let r ← askT K A.q A.I s g (if up then v' else v) j; return r.2) fun _ => return (c, d + 1) with hJ
  have ev : r.val = (v', J.val) := by
    simp only [r, shiftT, ite_eq_left hcd, val_bind, val_pure, hT₁, hT₂, hb]
    rfl
  have ec : r.cost = (nearS c s.p).cost + (R₁.cost + ((nearS (d + 1) s.p).cost + (R₂.cost + (Rb.cost + (J.cost + 0))))) := by
    simp only [r, shiftT, ite_eq_left hcd, cost_bind, cost_pure, hT₁, hT₂, hb]
    rfl
  have fin : J.cost ≤ findC A.q (askC P Pt Pv A.q κ) ∧ A.q.Moves (A.W.lo i) up Z Z β (shifted up c d β) J.val := by
    rw [hJ, N.name.lo_eq]
    cases up with
    | true =>
      obtain ⟨g1, g2, g3⟩ := gains_does (c := c) (e := d + 1) (C := askC P Pt Pv A.q κ) (ext := fun j => do let r ← askT K A.q A.I s g v' j; return r.2) hq hZ l2
        (by omega) hG hG' (raised_up _ _ c d) fun j h1 h2 => by
          have := ask_doesT T H now' hG' h1 h2
          simp only [cost_bind, cost_pure, val_bind, val_pure]
          exact ⟨this.1, this.2.2⟩
      exact ⟨g1, moves_low hG hG' (fun _ => g2) g3⟩
    | false =>
      obtain ⟨g1, g2, g3⟩ := gains_does (c := c) (e := d + 1) (C := askC P Pt Pv A.q κ) (ext := fun j => do let r ← askT K A.q A.I s g v j; return r.2) hq hZ l2
        (by omega) hG' hG (raised_down _ _ c d) fun j h1 h2 => by
          have := ask_doesT T H N hG h1 h2
          simp only [cost_bind, cost_pure, val_bind, val_pure]
          exact ⟨this.1, this.2.2⟩
      exact ⟨g1, moves_low hG hG' (fun _ => g2) g3⟩
  rw [ev]
  refine ⟨?_, new, fin.2⟩
  have n1 := H.near_few c
  have n2 := H.near_few (d + 1)
  have n3 := H.near_cost c
  have n4 := H.near_cost (d + 1)
  have m1 : (shiftC P Pt A.q κ + 1) * (nearS c s.p).val.length ≤ (shiftC P Pt A.q κ + 1) * nearC A.q.n := Nat.mul_le_mul_left _ n1
  have m2 : (shiftC P Pt A.q κ + 1) * (nearS (d + 1) s.p).val.length ≤ (shiftC P Pt A.q κ + 1) * nearC A.q.n := Nat.mul_le_mul_left _ n2
  have := fin.1
  rw [ec, moveC]
  omega

end Shift

end RangeLIS.PaperText.Below
