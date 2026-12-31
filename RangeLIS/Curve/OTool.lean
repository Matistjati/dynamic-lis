import RangeLIS.Curve.OReadings

/-!
# The low tool, and one whole life with its bill

**Paper:** `lem:low-step`.

`lowTool`: birth, one event, the readings; a closing does nothing.  `Cell.one_le`: `1 ≤ K` holds because a group with `K = 0` would have `S = 0` (`Life.ruled`).
`life_spec`: the state after the birth and all events until `v`, and its cost `≲ S + p + S c` for `c` events: the birth pays the first opening, every complete period pays the opening at its end.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.PaperText.Below (bits)

/-- **D5 as a module.**  `pts` is asked in small triangles only. -/
def lowTool (A : Maker) : LowTool A where
  St := Cross A
  birth q := bornT A q.fx.N q.fx.sd q.fx.b q.p q.fx.I q.dom q.D q.pts
  event _ D v x := x.eventT D v
  close _ _ x := return x
  kit := { Grab := Sweep, across := Cross.across, values := Cross.valuesT, grab := Cross.grabT, mat := famReadT, pts := fun _ _ => return [], last := Cross.lastT, kept := Cross.keptT }

variable {A : Maker} {Y : Spec A} {B : ℕ} {W : Truth} {I : Ind.Place} {N : Ind.Num} {C : Box} {p u now : ℕ} {Z : List PaperText.Below.Pt} {M' : Ind.Num} {κ₀ K κ nn : ℕ}

theorem pop_le (hW : W.Ok B) (hI : I.Ok W) (t : ℕ) : (I.pop W t).card ≤ W.n := by
  have h1 := (PaperText.Below.ptsAt_run (X := W.X) (n := W.n) hW.run hW.one I.g (le_refl t)).1
  have h2 : (I.pop W t).image Prod.snd ⊆ Finset.Ioc (0 : ℤ) W.n := fun y hy => by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
    have a := (Finset.mem_filter.1 hc).2.2
    have b := hI.labels
    exact Finset.mem_Ioc.2 ⟨by omega, by omega⟩
  have h3 : (I.pop W t).card = ((I.pop W t).image Prod.snd).card := by
    refine (Finset.card_image_of_injOn fun c hc c' hc' e => ?_).symm
    exact h1 c (Finset.mem_filter.1 hc).1 c' (Finset.mem_filter.1 hc').1 (Or.inr e)
  rw [h3]; exact (Finset.card_le_card h2).trans (by simp)

theorem cap_le (hW : W.Ok B) (hI : I.Ok W) (t : ℕ) : I.cap W t ≤ W.n + W.es.length := by
  refine Nat.add_le_add (pop_le hW hI _) ?_
  unfold Ind.Place.loc Ind.Place.own
  refine (List.length_filter_le _ _).trans ?_
  unfold PaperText.Below.evsAt
  split
  · rw [List.length_map, List.length_drop, List.length_take]; omega
  · rw [List.length_drop, List.length_take]; omega

/-- **The constant of the groups is not zero.** -/
theorem Cell.one_le (h : Cell W I N C p u now Z) (f : Fit N M') {V : ℕ}
    (E : Env Y W I C (rowG W I N C p Z false) (rowG W I N C p Z true) (rowC W I N C p Z false) (rowC W I N C p Z true) M' u now V N.S κ₀ K) : 1 ≤ K := by
  obtain ⟨-, d2⟩ := h.division f.one.2.1 f.S.2
  have g1 : 0 < rowG W I N C p Z false := (d2 false).1.1
  obtain ⟨-, l, -⟩ := (d2 false).2 0 g1
  set J := seat W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u false 0 with eJ
  have ok : J.Ok W := E.seat_ok (back := false) g1
  let q : Lent := ⟨0, 0, fun _ => return 0, fun _ _ _ => return 0, fun _ _ _ => return 0⟩
  obtain ⟨F, -⟩ := Follows.born (Y := Y) (S := N.S) (κ₀ := κ₀) (φ := famOf W I C (rowG W I N C p Z false) (rowG W I N C p Z true) (rowC W I N C p Z false) (rowC W I N C p Z true) false 0) ok l q
  have cl := E.kids false 0 g1 _ rfl h.dates.1 F.right
  obtain ⟨Qs, -, -, a⟩ := cl.life.ruled
  rcases Nat.eq_zero_or_pos K with e | e
  · rw [e, Nat.zero_mul, f.S.1] at a; have := f.S.2; omega
  · exact e

/-- The constant of the bill. -/
noncomputable def billU (nn K : ℕ) : ℕ := 300 * (openU nn K + birthU nn + evU nn + 1) * (K ^ 4 + 1) * 10

theorem bill_num {c₀ c₁ w a op G H k K oU bU eU S p L c : ℕ} (hK : 1 ≤ K) (hS : 1 ≤ S) (h1 : c₀ ≤ a + op + bU * (p + G + 1)) (h2 : c₁ + a + 0 * op ≤ w + (eU + 1) * c + k * op + 1) (hw : w ≤ 168 * K ^ 2 * p + 96 * K ^ 4 * S * c)
    (ho : op ≤ 600 * oU * K ^ 4 * S * H) (ho' : op ≤ 600 * oU * K ^ 4 * p) (hk : k * H ≤ c) (hG : G + 1 ≤ 19 * L) (hL : L ≤ p) (hp : 1 ≤ p) :
    c₀ + c₁ ≤ 3000 * (oU + bU + eU + 1) * (K ^ 4 + 1) * (S + p) + 3000 * (oU + bU + eU + 1) * (K ^ 4 + 1) * S * c := by
  have k2 : K ^ 2 ≤ K ^ 4 := Nat.pow_le_pow_right hK (by norm_num)
  set T := (oU + bU + eU + 1) * (K ^ 4 + 1) with eT
  have t0 : oU * K ^ 4 ≤ T := Nat.mul_le_mul (by omega) (by omega)
  have t1 : K ^ 4 ≤ T := (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.mul_le_mul_left _ (by omega))
  have t2 : bU ≤ T := (by omega : bU ≤ oU + bU + eU + 1).trans (Nat.le_mul_of_pos_right _ (by omega))
  have t3 : eU + 1 ≤ T := (by omega : eU + 1 ≤ oU + bU + eU + 1).trans (Nat.le_mul_of_pos_right _ (by omega))
  have b1 : 168 * K ^ 2 * p ≤ 168 * (T * p) := by
    calc _ = 168 * (K ^ 2 * p) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (k2.trans t1))
  have b2 : 96 * K ^ 4 * S * c ≤ 96 * (T * S * c) := by
    calc _ = 96 * (K ^ 4 * S * c) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ t1))
  have b3 : op ≤ 600 * (T * p) := by
    refine ho'.trans ?_
    calc _ = 600 * (oU * K ^ 4 * p) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ t0)
  have b4 : k * op ≤ 600 * (T * S * c) := by
    calc k * op ≤ k * (600 * oU * K ^ 4 * S * H) := Nat.mul_le_mul_left _ ho
      _ = 600 * (oU * K ^ 4 * S * (k * H)) := by ring
      _ ≤ 600 * (T * S * c) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ t0) hk)
  have b5 : bU * (p + G + 1) ≤ 20 * (T * p) := by
    calc _ ≤ T * (20 * p) := Nat.mul_le_mul t2 (by omega)
      _ = _ := by ring
  have b6 : (eU + 1) * c ≤ T * S * c := Nat.mul_le_mul_right _ (t3.trans (Nat.le_mul_of_pos_right _ hS))
  have b7 : 1 ≤ T * p := Nat.mul_pos (by omega) hp
  have fin : 3000 * (oU + bU + eU + 1) * (K ^ 4 + 1) * (S + p) + 3000 * (oU + bU + eU + 1) * (K ^ 4 + 1) * S * c = 3000 * (T * S) + 3000 * (T * p) + 3000 * (T * S * c) := by rw [eT]; ring
  rw [fin]
  have z : 0 * op = 0 := Nat.zero_mul _
  omega

end RangeLIS.Curve.Low
