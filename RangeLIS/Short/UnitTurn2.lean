import RangeLIS.Short.UnitTurn

/-!
# Short proof, units, part 8: *Save* for one unit, and new units
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

variable {b u τ τ' D D' ω K cF cR : ℕ} {W : Truth} {G : Given} {A : Makers} {P : Part} {fin : Prop} {v : Ev}

theorem keep_finish (R : Rule) (U : Part) : (U.finish R τ D).G = U.G ∧ (U.finish R τ D).kind = U.kind := finish_keep R τ D U

/-- *Save*, lines 1 to 4. -/
theorem finish_turn (hW : W.Ok b) (h : Fit u W G τ D False P) (hk : P.k ≠ 0) (F : Fine A W (P.finish (paper u) τ D) τ D ω K) :
    Turn (New W P.G.I τ False) (upOf A P τ) (upOf A (P.finish (paper u) τ D) τ) ((upOf A P τ).finishT (paper u) τ D).val.2 := by
  have k := keep_finish (τ := τ) (D := D) (paper u) P
  have dat := (h.finish hW).dates
  obtain ⟨g1, g2, g3, g4, g5⟩ := upOf_same (A := A) (P := P) (τ := τ)
  cases hs : P.sus with
  | some f =>
    have e : P.finish (paper u) τ D = { P with sus := some { f with cs := f.cs ++ [(D, .finish)] } } := by unfold Part.finish; simp [hs]
    have en : ((upOf A P τ).finishT (paper u) τ D).val.2 = ((A.maker (UPart.fixOf P.kind)).act (run (A.maker (UPart.fixOf P.kind)) f.G f.cs) D .finish).val.2 := by
      unfold UPart.finishT
      rw [val_bind, ite_eq_right (by rw [g4, hs]; rintro ⟨q, -⟩; cases q), upOf_some hs]
      rfl
    rw [en]
    exact go_turn hW (by exact fun q => q.elim) k dat F (by rw [e]; rfl) (by rw [e]; rfl) (by rw [← Part.shows_some (D := D) hs]; exact up_still) (by rw [e, hs]; rfl)
  | none =>
    have r : (⟨P.G, P.cs, D⟩ : Life).Right W := by have := h.right; unfold Part.stop at this; rwa [hs] at this
    by_cases ht : (paper u).tired P.age P.G.x
    · obtain ⟨f, hf⟩ : ∃ f, (P.suspend τ D).sus = some f := ⟨_, rfl⟩
      have e : P.finish (paper u) τ D = { P.suspend τ D with sus := some { f with cs := f.cs ++ [(D, .finish)] } } := by
        unfold Part.finish; rw [ite_eq_left ⟨by rw [hs]; rfl, ht⟩]; dsimp only; rw [hf]
      have en : ((upOf A P τ).finishT (paper u) τ D).val.2 = [0] := by
        unfold UPart.finishT
        rw [val_bind, ite_eq_left (by rw [g4, hs, g5, g1]; exact ⟨rfl, ht⟩)]
        show ((upOf A P τ).suspendT τ).val.view.all.val = [0]
        rw [suspend_val hW hs r h.birth.2.1 h.birth.2.2, (up_still (D := D)).all, Part.shows_some hf]
        have kd : UPart.fixOf (P.suspend τ D).kind = .fixTrans ∨ UPart.fixOf (P.suspend τ D).kind = .fixLeg := by unfold UPart.fixOf; split <;> simp
        rcases kd with kd | kd
        · rw [kd]
          show ((soleG A.fixTrans).view _).all.val = [0]; rfl
        · exfalso
          have := (F.sole _ (by rw [e])).1
          rw [Part.shows_some (f := { f with cs := f.cs ++ [(D, .finish)] }) (by rw [e])] at this
          rw [show (P.finish (paper u) τ D).kind = (P.suspend τ D).kind from k.2, kd] at this
          exact absurd this (by show ([] : List ℕ) ≠ [0]; simp)
      rw [en]
      exact fix_turn k hs (by rw [e]) F
    · have e : P.finish (paper u) τ D = { P with cs := P.cs ++ [(D, .finish)] } := by
        unfold Part.finish; rw [ite_eq_right (by rintro ⟨-, q⟩; exact ht q)]; simp [hs, hk]
      have en : ((upOf A P τ).finishT (paper u) τ D).val.2 = ((A.maker P.kind).act (run (A.maker P.kind) P.G P.cs) D .finish).val.2 := by
        unfold UPart.finishT
        rw [val_bind, ite_eq_right (by rw [g5, g1]; exact fun q => ht q.2), upOf_none hs]
        rfl
      rw [en]
      exact go_turn hW (by exact fun q => q.elim) k dat F (by rw [e]; unfold Part.does; dsimp only; rw [hs]) (by rw [e]; unfold Part.work; dsimp only; rw [hs]) (by rw [← Part.shows_none (D := D) hs]; exact up_still) (by rw [e])

/-- *Save*, lines 6 and 7. -/
theorem renew_turn (hW : W.Ok b) (h : Fit u W G τ D True P) (hs : P.sus = none) (hk : P.k ≠ 0) (F : Fine A W (P.renew D) D D ω K) :
    Turn (New W P.G.I D False) (upOf A P τ) (upOf A (P.renew D) D) ((upOf A P τ).renewT D).val.2 := by
  have dat := (h.renew hs).dates
  have e : P.renew D = { P with cs := P.cs ++ [(D, .renew)], k := 0 } := by unfold Part.renew; rw [ite_eq_right hk]
  have en : ((upOf A P τ).renewT D).val.2 = ((A.maker P.kind).act (run (A.maker P.kind) P.G P.cs) D .renew).val.2 := by rw [upOf_none hs]; rfl
  rw [en]
  exact go_turn hW (by exact fun q => q.elim) (by rw [e]; exact ⟨rfl, rfl⟩) dat F (by rw [e]; unfold Part.does; dsimp only; rw [hs]) (by rw [e]; unfold Part.work; dsimp only; rw [hs]) (by rw [← Part.shows_none (D := D) hs]; exact up_still) (by rw [e])

/-- **A new unit**: all its terms are new. -/
theorem born_names (hW : W.Ok b) {κ : Kind} {H : Given} (h : Fit u W G D D False ⟨κ, H, [], 0, none⟩) (hD : H.I.D₀ = D) (hω : 1 ≤ ω) (hK : 1 ≤ K) (F : Fine A W ⟨κ, H, [], 0, none⟩ D D ω K) :
    let U := upOf A ⟨κ, H, [], 0, none⟩ D
    U.view.all.val.Nodup ∧ ∀ i σ, (U.view.term i).val = some σ → i ∈ U.view.all.val ∧ New W H.I D False σ := by
  intro U
  have V := unit_view hW h F.served hω hK
  refine ⟨V.all.1, fun i σ q => ⟨(V.term i).2.1.2 (by rw [q]; simp), ?_⟩⟩
  obtain ⟨σ₀, q0, q1⟩ := (up_still (D := D)).term q
  have f := F.served.first i σ₀ (by exact q0)
  have n : New W H.I D False σ₀ := ⟨by rw [← hD]; exact f, fun q => q.elim⟩
  rcases q1 with rfl | rfl
  · exact n
  · exact n.still

end RangeLIS.Short.Clock
