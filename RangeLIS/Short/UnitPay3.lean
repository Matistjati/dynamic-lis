import RangeLIS.Short.UnitPay2

/-!
# Short proof, units, part 24: a save and the births of units are paid

**Paper:** *Save*, lines 5 to 8: a unit that survives gets `renew`; one that is suspended is replaced by new units, built from its points at present.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock.Pay

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)
open Fixed (nowT)

variable {b u t τ D D' ω K Λ X e : ℕ} {W : Truth} {G : Given} {A : Makers} {P : Part} {fin : Prop} {κ : Kind} {cs : List (ℕ × Cmd)} {c : ℕ × Cmd} {v : Ev}

/-- **Renew**, for a unit that survives. -/
theorem renew_pay (hX : Rates ω K Λ X e) (h : Fit u W G τ D True P) (hs : P.sus = none) (hk : P.k ≠ 0) (hy : Heavy (upOf A (P.renew D) D).view) :
    ((upOf A P τ).renewT D).cost + toll (upOf A (P.renew D) D).view ((upOf A P τ).renewT D).val.2 + money A X P + e ≤ money A X (P.renew D) + credit (2 * e) 1 P := by
  have sm := hX.small
  have r : (⟨P.G, P.cs, D⟩ : Life).Right W := by have := h.right; unfold Part.stop at this; rwa [hs] at this
  have ee : P.renew D = { P with cs := P.cs ++ [(D, .renew)], k := 0 } := by unfold Part.renew; rw [ite_eq_right hk]
  rw [ee] at hy ⊢
  have still := up_none (A := A) (τ := D) (P := { P with cs := P.cs ++ [(D, .renew)], k := 0 }) hs
  have a := act_pay (A := A) (κ := P.kind) (G := P.G) (cs := P.cs) (c := (D, .renew)) (hy.still still)
  have ln : ((evs P.cs).filter fun v => decide (τ < v.1)).length = P.k := by
    rw [(cut_events (P := P) r h.birth.2.1 h.birth.2.2).2, Place.dated_len h.birth.2.2, h.k]
  have ec : ((upOf A P τ).renewT D).cost = 1 + (((A.maker P.kind).act (run (A.maker P.kind) P.G P.cs) D .renew).cost + 0 + (P.k + 1 + 0)) := by
    rw [upOf_none hs]
    unfold UPart.renewT UPart.actT
    simp only [cost_bind, cost_tick, cost_pure, cost_appendL, List.length_reverse, ln, val_bind]
  have ev : ((upOf A P τ).renewT D).val.2 = ((A.maker P.kind).act (run (A.maker P.kind) P.G P.cs) D .renew).val.2 := by rw [upOf_none hs]; rfl
  have m : money A X { P with cs := P.cs ++ [(D, .renew)], k := 0 } = money A X P + 2 * stepC A P.kind P.G P.cs (D, .renew) := by
    have ev : evs (P.cs ++ [(D, .renew)]) = evs P.cs := by rw [evs_push]; simp [Cmd.event?]
    unfold money; dsimp only; rw [hs, run_snoc, ev]; ring
  have cr : P.k + e + 5 ≤ credit (2 * e) 1 P := by
    unfold credit
    have k1 : 1 ≤ P.k := by omega
    have x1 : e * 1 ≤ e * P.k := Nat.mul_le_mul_left _ k1
    have x2 : 20 * P.k ≤ e * P.k := Nat.mul_le_mul_right _ sm
    have x3 : 2 * e * 1 * P.k = e * P.k + e * P.k := by ring
    omega
  rw [ec, ev, toll_still still, m]
  dsimp only at a ⊢
  omega

/-- **The points of a suspended unit**, when it is replaced; three walks over them are paid, too. -/
theorem points_pay {f : Fix} (hW : W.Ok b) (hΛ : Sorts W Λ) (hX : Rates ω K Λ X e) (h : Fit u W G τ D fin P) (hs : P.sus = some f) :
    ((upOf A P τ).pointsT).cost + 4 * f.points.length + money A X P + e ≤ gone A X P := by
  obtain ⟨-, o⟩ := h.old f hs
  have l := hX.large
  have lab := o.right.place.labels
  dsimp only at lab
  have few : f.G.Z.length ≤ W.n := by
    have := pts_few (J := f.G.I) (D := f.G.I.D₀) hW lab.2.1
    rw [show f.G.Z = ptsOf W f.G.I f.G.I.D₀ from o.right.list]; omega
  have le : (evs f.cs).length ≤ W.es.length := by
    rw [Right.evs o.right]
    show (f.G.I.dated W f.G.I.D₀ D).length ≤ _
    rw [Place.dated_len o.right.span.1]; exact own_es _ _ _
  have cn := now_cost (Z := f.G.Z) (log := (evs f.cs).reverse.map Prod.snd) hΛ few (by rw [List.length_map, List.length_reverse]; exact le)
  rw [List.length_map, List.length_reverse] at cn
  have ec : ((upOf A P τ).pointsT).cost = (evs f.cs).length + 1 + (nowT f.G.Z ((evs f.cs).reverse.map Prod.snd)).cost := by
    rw [upOf_some hs]; unfold UPart.pointsT
    simp only [cost_bind, cost_mapL, val_mapL, List.length_reverse]
  have pl : f.points.length ≤ f.G.Z.length + (evs f.cs).length := after_len _ _
  have b1 := birthB_one (UPart.fixOf P.kind, f.G)
  dsimp only at b1
  have m : gone A X P = money A X P + X * (evs f.cs).length + X * birthB (UPart.fixOf P.kind, f.G) := by unfold gone; rw [hs]
  rw [ec, m]
  generalize birthB (UPart.fixOf P.kind, f.G) = B at *
  generalize (evs f.cs).length = o' at *
  have m1 : Λ * (o' + f.G.Z.length + 1) ≤ Λ * (o' + B) := Nat.mul_le_mul_left _ (by omega)
  have m2 : Λ * (o' + B) = Λ * o' + Λ * B := by ring
  have m3 : (Λ + 5) * o' ≤ X * o' := Nat.mul_le_mul_right _ (by omega)
  have m4 : (Λ + 5 + e) * B ≤ X * B := Nat.mul_le_mul_right _ (by omega)
  have m5 : e * 1 ≤ e * B := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul] at m3 m4
  rw [Nat.add_mul] at m4
  omega

/-- **The birth of a unit of the height tree**, with all its names. -/
theorem new_pay (hX : Rates ω K Λ X e) {H : Given} (hκ : κ = .leaf ∨ κ = .cross) (hB : A.birth (κ, H) ≤ K * birthB (κ, H)) {V : GView} (hV : OrStill V ((A.maker κ).view ((A.maker κ).birth H).val)) (hy : Heavy V)
    (ha : V.all.cost ≤ ω * (1 + V.all.val.length)) : ((A.maker κ).birth H).cost + V.all.cost + toll V V.all.val + e * (1 + H.Z.length) ≤ money A X ⟨κ, H, [], 0, none⟩ := by
  have l := hX.large
  have eq : A.birth (κ, H) = ((A.maker κ).birth H).cost + (V.all.val.map fun j => wt (V.term j).val).sum := by
    have e1 : A.birth (κ, H) = ((A.maker κ).birth H).cost + (((A.maker κ).view ((A.maker κ).birth H).val).all.val.map fun j => wt ((((A.maker κ).view ((A.maker κ).birth H).val)).term j).val).sum := by
      rcases hκ with rfl | rfl
      · show ((A.leaf.birth H).cost + _ : ℕ) = _
        exact congrArg _ (congrArg _ (List.map_congr_left fun j _ => weight_eq _ j))
      · show ((A.cross.birth H).cost + _ : ℕ) = _
        exact congrArg _ (congrArg _ (List.map_congr_left fun j _ => weight_eq _ j))
    rw [e1, hV.all]
    exact congrArg _ (congrArg _ (List.map_congr_left fun j _ => (still_wt hV j).symm))
  have tl := toll_heavy hy V.all.val
  have ln : V.all.val.length ≤ (V.all.val.map fun j => wt (V.term j).val).sum := by unfold toll at tl; omega
  have b1 := birthB_one (κ, H)
  dsimp only at b1
  have m : money A X ⟨κ, H, [], 0, none⟩ = X * birthB (κ, H) := by
    unfold money; dsimp only; rw [run_nil]; show X * _ + 2 * 0 + X * 0 + 0 = _; ring
  rw [m]
  generalize birthB (κ, H) = B at *
  have m1 : ω * (1 + V.all.val.length) ≤ ω * (B + K * B) := Nat.mul_le_mul_left _ (by omega)
  have m2 : ω * (B + K * B) = ω * B + ω * K * B := by ring
  have m3 : (2 * K + ω + ω * K + e + 1) * B ≤ X * B := Nat.mul_le_mul_right _ (by omega)
  have m4 : (2 * K + ω + ω * K + e + 1) * B = 2 * (K * B) + ω * B + ω * K * B + e * B + B := by ring
  have m5 : e * (1 + H.Z.length) ≤ e * B := Nat.mul_le_mul_left _ b1
  omega

/-- **The birth of the starting unit.** -/
theorem start_pay (hΛ : Sorts W Λ) (hX : Rates ω K Λ X e) {H : Given} (hZ : H.Z.length ≤ W.n) (hB : A.birth (κ, H) ≤ K * birthB (κ, H)) :
    ((A.maker κ).birth H).cost + e * (1 + H.Z.length) ≤ money A X ⟨κ, H, [], 0, none⟩ := by
  have l := hX.large
  have c := maker_birth hΛ hZ hB
  have b1 := birthB_one (κ, H)
  dsimp only at b1
  have m : money A X ⟨κ, H, [], 0, none⟩ = X * birthB (κ, H) := by
    unfold money; dsimp only; rw [run_nil]; show X * _ + 2 * 0 + X * 0 + 0 = _; ring
  rw [m]
  generalize birthB (κ, H) = B at *
  have m3 : (K + Λ + e) * B ≤ X * B := Nat.mul_le_mul_right _ (by omega)
  have m5 : e * (1 + H.Z.length) ≤ e * B := Nat.mul_le_mul_left _ b1
  rw [Nat.add_mul] at m3
  omega

end RangeLIS.Short.Clock.Pay
