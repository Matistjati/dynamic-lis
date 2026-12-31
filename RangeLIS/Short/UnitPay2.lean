import RangeLIS.Short.UnitPay

/-!
# Short proof, units, part 23: *Event*, *Finish*, *Renew* and the birth of one unit are paid

The inequalities announced in `UnitPay.lean`: **`event_pay`**, **`finish_pay`**, **`renew_pay`**, **`points_pay`** (the points of a unit that is replaced), **`new_pay`**, **`start_pay`** (births).  Each leaves `e` for the steps of the walk in the tree.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock.Pay

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)
open Fixed (nowT)

variable {b u t τ D D' ω K Λ X e : ℕ} {W : Truth} {G : Given} {A : Makers} {P : Part} {fin : Prop} {κ : Kind} {cs : List (ℕ × Cmd)} {c : ℕ × Cmd} {v : Ev}

theorem Heavy.still {V V₀ : GView} (h : OrStill V V₀) (q : Heavy V) : Heavy V₀ := fun j => by rw [← still_wt h j]; exact q j

/-- **An event.** -/
theorem event_pay (hW : W.Ok b) (hΛ : Sorts W Λ) (hX : Rates ω K Λ X e) (h : Fit u W G τ D False P) (h1 : D < D') (h2 : D' ≤ W.es.length) (hv : P.G.I.dated W D D' = [(D', v)])
    (hc : Cheap A K (P.event (paper u) τ D' v)) (hy : Heavy (upOf A (P.event (paper u) τ D' v) τ).view) :
    ((upOf A P τ).eventT (paper u) τ D' v).cost + toll (upOf A (P.event (paper u) τ D' v) τ).view ((upOf A P τ).eventT (paper u) τ D' v).val.2 + money A X P + credit (2 * e) 2 (P.event (paper u) τ D' v) + e ≤
      money A X (P.event (paper u) τ D' v) + credit (2 * e) 2 P := by
  have hτ : τ < D' := lt_of_le_of_lt h.birth.2.2 h1
  have l := hX.large
  cases hs : P.sus with
  | some f =>
    obtain ⟨Q, hQ⟩ : ∃ Q : Part, Q = { P with k := P.k + 1, sus := some { f with cs := f.cs ++ [(D', .event v)] } } := ⟨_, rfl⟩
    have ee : P.event (paper u) τ D' v = Q := by rw [hQ]; unfold Part.event; rw [hs]
    rw [ee] at hc hy ⊢
    have qs : Q.sus = some { f with cs := f.cs ++ [(D', .event v)] } := by rw [hQ]
    have qk : Q.kind = P.kind := by rw [hQ]
    have still := up_some (A := A) (τ := τ) qs
    rw [qk] at still
    have a := act_pay (A := A) (κ := UPart.fixOf P.kind) (G := f.G) (cs := f.cs) (c := (D', .event v)) (hy.still still)
    rw [toll_still still]
    have ec : ((upOf A P τ).eventT (paper u) τ D' v).cost = 1 + (((A.maker (UPart.fixOf P.kind)).act (run (A.maker (UPart.fixOf P.kind)) f.G f.cs) D' (.event v)).cost + 0 + 0) := by
      rw [upOf_some hs]; rfl
    have ev : ((upOf A P τ).eventT (paper u) τ D' v).val.2 = ((A.maker (UPart.fixOf P.kind)).act (run (A.maker (UPart.fixOf P.kind)) f.G f.cs) D' (.event v)).val.2 := by
      rw [upOf_some hs]; rfl
    have m : money A X Q = money A X P + 2 * stepC A (UPart.fixOf P.kind) f.G f.cs (D', .event v) + X := by
      unfold money; rw [qs, hs, hQ]; dsimp only; rw [run_snoc, evs_event, List.length_append, List.length_singleton]; ring
    have cr : credit (2 * e) 2 Q = credit (2 * e) 2 P + 4 * e := by unfold credit; rw [hQ]; ring
    rw [ec, ev, m, cr]
    dsimp only at a ⊢
    omega
  | none =>
    obtain ⟨V, hV⟩ : ∃ V : Part, V = { P with cs := P.cs ++ [(D', .event v)], k := P.k + 1 } := ⟨_, rfl⟩
    have ee : P.event (paper u) τ D' v = if (paper u).expire V.age V.G.x then V.suspend τ D' else V := by rw [hV]; unfold Part.event; simp only [hs]
    have ne : ¬ Ended P.cs := fun q => ((h.young hs).2.2.1 q).1
    have r : (⟨V.G, V.cs, D'⟩ : Life).Right W := by
      have := h.right; unfold Part.stop at this; rw [hs] at this
      rw [hV]
      exact Right.push this h1.le h2 rfl hv (fun q => (ne q).elim) (fun q => by cases q) (fun q => by cases q)
    have hVs : V.sus = none := by rw [hV]; exact hs
    have hVG : V.G = P.G := by rw [hV]
    have hVk : V.kind = P.kind := by rw [hV]
    have age : V.age = P.age + 1 := by rw [hV]; unfold Part.age; rw [evs_push, List.length_append]; rfl
    have hD : V.G.I.D₀ ≤ τ := by rw [hVG]; exact h.birth.2.1
    have key : upOf A V τ = ⟨P.kind, P.G, false, P.G.Z, ((evs P.cs).filter fun v => decide (v.1 ≤ τ)).reverse, (D', v) :: ((evs P.cs).filter fun v => decide (τ < v.1)).reverse, P.age + 1, P.k + 1, P.kind,
        ((A.maker P.kind).act (run (A.maker P.kind) P.G P.cs) D' (.event v)).val.1⟩ := by
      rw [upOf_none hVs, age, hV]
      simp only [evs_event, List.filter_append, run_push]
      have x1 : [(D', v)].filter (fun v => decide (v.1 ≤ τ)) = [] := by simp; omega
      have x2 : [(D', v)].filter (fun v => decide (τ < v.1)) = [(D', v)] := by simp; omega
      rw [x1, x2, List.append_nil, List.reverse_append]; rfl
    have m : money A X V = money A X P + 2 * stepC A P.kind P.G P.cs (D', .event v) + X := by
      unfold money; rw [hVs, hs, hV]; dsimp only; rw [run_snoc, evs_event, List.length_append, List.length_singleton]; ring
    have cV : credit (2 * e) 2 V = credit (2 * e) 2 P + 4 * e := by unfold credit; rw [hV]; ring
    have low := act_step (A := A) (κ := P.kind) (G := P.G) (cs := P.cs) (c := (D', .event v))
    have both : ((upOf A P τ).eventT (paper u) τ D' v) = (do
        tick
        let _ ← (A.maker P.kind).act (run (A.maker P.kind) P.G P.cs) D' (.event v)
        if (paper u).expire V.age V.G.x then (upOf A V τ).soleT τ else return (upOf A V τ, ((A.maker P.kind).act (run (A.maker P.kind) P.G P.cs) D' (.event v)).val.2)) := by
      rw [key, age, hVG, upOf_none hs]
      unfold UPart.eventT UPart.actT
      simp only [true_and, Bool.false_eq_true, if_false]
      rfl
    by_cases q : (paper u).expire V.age V.G.x
    · rw [ite_eq_left q] at ee
      rw [ee] at hc hy ⊢
      have s := sole_pay (A := A) (V := (upOf A (V.suspend τ D') τ).view) hW hΛ hX hVs r hD hτ.le hc rfl _ (up_some rfl)
      have cS : credit (2 * e) 2 (V.suspend τ D') = credit (2 * e) 2 V := rfl
      have ec : ((upOf A P τ).eventT (paper u) τ D' v).cost = 1 + (((A.maker P.kind).act (run (A.maker P.kind) P.G P.cs) D' (.event v)).cost + ((upOf A V τ).soleT τ).cost) := by
        rw [both]; simp only [cost_bind, cost_tick, ite_eq_left q]
      have ev : ((upOf A P τ).eventT (paper u) τ D' v).val.2 = ((upOf A V τ).soleT τ).val.2 := by
        rw [both]; simp only [val_bind, ite_eq_left q]
      rw [ec, ev, cS, cV]
      dsimp only at low
      omega
    · rw [ite_eq_right q] at ee
      rw [ee] at hc hy ⊢
      have still := up_none (A := A) (τ := τ) hVs
      rw [hVk, hVG, show V.cs = P.cs ++ [(D', .event v)] by rw [hV]] at still
      have a := act_pay (A := A) (κ := P.kind) (G := P.G) (cs := P.cs) (c := (D', .event v)) (hy.still still)
      have ec : ((upOf A P τ).eventT (paper u) τ D' v).cost = 1 + (((A.maker P.kind).act (run (A.maker P.kind) P.G P.cs) D' (.event v)).cost + 0) := by
        rw [both]; simp only [cost_bind, cost_tick, ite_eq_right q]; rfl
      have ev : ((upOf A P τ).eventT (paper u) τ D' v).val.2 = ((A.maker P.kind).act (run (A.maker P.kind) P.G P.cs) D' (.event v)).val.2 := by
        rw [both]; simp only [val_bind, ite_eq_right q]; rfl
      rw [ec, ev, toll_still still, m, cV]
      dsimp only at a ⊢
      omega

/-- `finish` for the structure in its place. -/
theorem finish_money (Q : Part) (f : Fix) (hs : Q.sus = some f) : money A X { Q with sus := some { f with cs := f.cs ++ [(D, .finish)] } } = money A X Q + 2 * stepC A (UPart.fixOf Q.kind) f.G f.cs (D, .finish) := by
  unfold money; rw [hs]; dsimp only
  have ev : evs (f.cs ++ [(D, .finish)]) = evs f.cs := by rw [evs_push]; simp [Cmd.event?]
  rw [run_snoc, ev]; ring

/-- **The end of the period.** -/
theorem finish_pay (hW : W.Ok b) (hΛ : Sorts W Λ) (hX : Rates ω K Λ X e) (h : Fit u W G τ D False P) (hk : P.k ≠ 0)
    (hc : Cheap A K (P.finish (paper u) τ D)) (hy : Heavy (upOf A (P.finish (paper u) τ D) τ).view) :
    ((upOf A P τ).finishT (paper u) τ D).cost + toll (upOf A (P.finish (paper u) τ D) τ).view ((upOf A P τ).finishT (paper u) τ D).val.2 + money A X P + credit (2 * e) 1 (P.finish (paper u) τ D) + e ≤
      money A X (P.finish (paper u) τ D) + credit (2 * e) 2 P := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := upOf_same (A := A) (P := P) (τ := τ)
  have sm := hX.small
  have cr : ∀ Q : Part, Q.k = P.k → credit (2 * e) 1 Q + 2 * e ≤ credit (2 * e) 2 P := fun Q q => by
    unfold credit; rw [q]
    have : 2 * e * 1 ≤ 2 * e * P.k := Nat.mul_le_mul_left _ (by omega)
    have : 2 * e * 2 * P.k = 2 * e * 1 * P.k + 2 * e * P.k := by ring
    omega
  cases hs : P.sus with
  | some f =>
    have ee : P.finish (paper u) τ D = { P with sus := some { f with cs := f.cs ++ [(D, .finish)] } } := by unfold Part.finish; simp [hs]
    rw [ee] at hc hy ⊢
    have still := up_some (A := A) (τ := τ) (P := { P with sus := some { f with cs := f.cs ++ [(D, .finish)] } }) rfl
    have a := act_pay (A := A) (κ := UPart.fixOf P.kind) (G := f.G) (cs := f.cs) (c := (D, .finish)) (hy.still still)
    have both : (upOf A P τ).finishT (paper u) τ D = (do tick; (upOf A P τ).actT D .finish) := by
      unfold UPart.finishT; rw [ite_eq_right (by rw [g4, hs]; rintro ⟨q, -⟩; cases q)]
    have ec : ((upOf A P τ).finishT (paper u) τ D).cost = 1 + (((A.maker (UPart.fixOf P.kind)).act (run (A.maker (UPart.fixOf P.kind)) f.G f.cs) D .finish).cost + 0) := by rw [both, upOf_some hs]; rfl
    have ev : ((upOf A P τ).finishT (paper u) τ D).val.2 = ((A.maker (UPart.fixOf P.kind)).act (run (A.maker (UPart.fixOf P.kind)) f.G f.cs) D .finish).val.2 := by rw [both, upOf_some hs]; rfl
    have := cr { P with sus := some { f with cs := f.cs ++ [(D, .finish)] } } rfl
    rw [ec, ev, toll_still still, finish_money P f hs]
    dsimp only at a ⊢
    omega
  | none =>
    have r : (⟨P.G, P.cs, D⟩ : Life).Right W := by have := h.right; unfold Part.stop at this; rwa [hs] at this
    by_cases ht : (paper u).tired P.age P.G.x
    · obtain ⟨f, hf⟩ : ∃ f, (P.suspend τ D).sus = some f := ⟨_, rfl⟩
      have ee : P.finish (paper u) τ D = { P.suspend τ D with sus := some { f with cs := f.cs ++ [(D, .finish)] } } := by
        unfold Part.finish; rw [ite_eq_left ⟨by rw [hs]; rfl, ht⟩]; dsimp only; rw [hf]
      have m := finish_money (A := A) (X := X) (D := D) (P.suspend τ D) f hf
      have qs : (P.finish (paper u) τ D).sus = some { f with cs := f.cs ++ [(D, .finish)] } := by rw [ee]
      have qk : (P.finish (paper u) τ D).kind = P.kind := by rw [ee]; rfl
      have qn : (P.finish (paper u) τ D).k = P.k := by rw [ee]; rfl
      rw [← ee] at m
      have hc' : Cheap A K (P.suspend τ D) := ⟨by have := hc.1; rw [ee] at this; exact this, fun f' q => by rw [hf] at q; cases q; have := hc.2 _ qs; rw [qk] at this; exact this⟩
      have still := up_some (A := A) (τ := τ) qs
      rw [qk] at still
      have s := sole_pay (A := A) hW hΛ hX hs r h.birth.2.1 h.birth.2.2 hc' hf _ still
      have v0 := suspend_val (A := A) hW hs r h.birth.2.1 h.birth.2.2
      have both : (upOf A P τ).finishT (paper u) τ D = (do
          tick
          let r ← (upOf A P τ).soleT τ
          let q ← r.1.actT D .finish
          return (q.1, r.2)) := by
        unfold UPart.finishT; rw [ite_eq_left (by rw [g4, hs, g5, g1]; exact ⟨rfl, ht⟩)]
      have ac : ((upOf A (P.suspend τ D) τ).actT D .finish).cost = ((A.maker (UPart.fixOf P.kind)).act (run (A.maker (UPart.fixOf P.kind)) f.G f.cs) D .finish).cost + 0 := by rw [upOf_some hf]; rfl
      have ec : ((upOf A P τ).finishT (paper u) τ D).cost = 1 + (((upOf A P τ).soleT τ).cost + (((A.maker (UPart.fixOf P.kind)).act (run (A.maker (UPart.fixOf P.kind)) f.G f.cs) D .finish).cost + 0 + 0)) := by
        rw [both, ← ac, ← v0]; rfl
      have ev : ((upOf A P τ).finishT (paper u) τ D).val.2 = ((upOf A P τ).soleT τ).val.2 := by rw [both]; rfl
      have low := act_step (A := A) (κ := UPart.fixOf P.kind) (G := f.G) (cs := f.cs) (c := (D, .finish))
      have := cr _ qn
      have k0 : (P.suspend τ D).kind = P.kind := rfl
      rw [k0] at m
      rw [ec, ev, m]
      dsimp only at low
      omega
    · have ee : P.finish (paper u) τ D = { P with cs := P.cs ++ [(D, .finish)] } := by
        unfold Part.finish; rw [ite_eq_right (by rintro ⟨-, q⟩; exact ht q)]; simp [hs, hk]
      rw [ee] at hc hy ⊢
      have still := up_none (A := A) (τ := τ) (P := { P with cs := P.cs ++ [(D, .finish)] }) hs
      have a := act_pay (A := A) (κ := P.kind) (G := P.G) (cs := P.cs) (c := (D, .finish)) (hy.still still)
      have both : (upOf A P τ).finishT (paper u) τ D = (do tick; (upOf A P τ).actT D .finish) := by
        unfold UPart.finishT; rw [ite_eq_right (by rw [g5, g1]; exact fun q => ht q.2)]
      have ec : ((upOf A P τ).finishT (paper u) τ D).cost = 1 + (((A.maker P.kind).act (run (A.maker P.kind) P.G P.cs) D .finish).cost + 0) := by rw [both, upOf_none hs]; rfl
      have ev : ((upOf A P τ).finishT (paper u) τ D).val.2 = ((A.maker P.kind).act (run (A.maker P.kind) P.G P.cs) D .finish).val.2 := by rw [both, upOf_none hs]; rfl
      have m : money A X { P with cs := P.cs ++ [(D, .finish)] } = money A X P + 2 * stepC A P.kind P.G P.cs (D, .finish) := by
        have ev : evs (P.cs ++ [(D, .finish)]) = evs P.cs := by rw [evs_push]; simp [Cmd.event?]
        unfold money; dsimp only; rw [hs, run_snoc, ev]; ring
      have := cr { P with cs := P.cs ++ [(D, .finish)] } rfl
      rw [ec, ev, toll_still still, m]
      dsimp only at a ⊢
      omega

end RangeLIS.Short.Clock.Pay
