import RangeLIS.Short.AdvanceLast

/-!
# Short proof: the desk reads the state

`Inv`: what is true between two saves.  `desk_good`: then the desk is right for all terms that are prepared (first clause of `LegKit.Ok`).  A live maximum of a term is read as follows: find the term in the present view (`≲ 1`), find its record by its key (`≲ 1`), and ask the cell of the name; the constant is the profile at the first site.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf (Dual.Roots)
open DynLIS.CubeOuter (Price lg)
open OldRow (Old)
open Pass (mx)

theorem mx_add {a b c : ℤ} (hab : a ≤ b) (f : ℤ → ℤ) : mx a b (fun x => f x + c) = mx a b f + c := by
  refine le_antisymm (Pass.mx_le hab fun y y1 y2 => by have := Pass.le_mx (f := f) y1 y2; omega) ?_
  have : mx a b f ≤ mx a b (fun x => f x + c) - c := Pass.mx_le hab fun y y1 y2 => by have := Pass.le_mx (f := fun x => f x + c) y1 y2; omega
  omega

/-- The sum of all prices of a read: `r` for a profile, `ω` for a view, `κ` for a record. -/
theorem layer_desk : ∃ P : Price, ∀ (n κ a : ℕ) (R : LRec) (l : LayerView) (t : Pass.Term) (i₀ i₁ : ℤ) (F A C : Mat) (f : Entry), t.X₀ ≤ t.X₁ → t.X₁ - t.X₀ ≤ n → t.C₁ - t.C₀ ≤ n → l.W ≤ n → 1 ≤ l.W →
    (∀ i, i₀ ≤ i → i ≤ i₁ → R.At κ a t l.W i (fun x => F i x - F i t.X₀) A C) → f.Reads (full i₀ i₁ t.X₀ t.X₁) F κ → l.fst.old.Reads (full t.X₀ t.X₁ 1 l.W) A κ → l.snd.old.Reads (full 1 l.W t.C₀ t.C₁) C κ →
    (∃ I, (R.siteOld l t.X₀ f).Good t.X₀ t.X₁ 1 l.W i₀ i₁ F A I (P.unit n κ)) ∧ ∃ I, (R.pivotOld l t.X₀ f).Good 1 l.W t.C₀ t.C₁ i₀ i₁ (fun i p => mx t.X₀ t.X₁ fun x => F i x + A x p) C I (P.unit n κ) := by
  obtain ⟨P₁, h₁⟩ := cel_old
  obtain ⟨P, hP⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => P₁.unit n κ + P₁.unit n (2 * P₁.unit n κ + κ) := by cheap
  refine ⟨P, fun n κ a R l t i₀ i₁ F A C f hX n1 n2 n3 w1 hR hf ha hc => ?_⟩
  have pr := hP n κ
  beta_reduce at pr
  have rows : ∀ i, i₀ ≤ i → i ≤ i₁ → (f i t.X₀).val = F i t.X₀ ∧ (f i t.X₀).cost ≤ κ := fun i a b => hf i t.X₀ (feas_full.2 ⟨⟨a, b⟩, le_rfl, hX⟩)
  obtain ⟨I, hI⟩ := h₁ n κ a R.one t.X₀ t.X₁ 1 l.W i₀ i₁ t.X₀ (fun i x => F i x - F i t.X₀) F A (fun i => F i t.X₀) f f l.fst.old n1 (by omega) (fun i a b => (hR i a b).1) (fun i p _ _ _ _ => by ring) rows hf ha
  refine ⟨⟨I, OldRow.Old.Good.mono hI (by omega)⟩, ?_⟩
  have fm : (firstMaxT (R.siteOld l t.X₀ f)).Reads (full i₀ i₁ 1 l.W) (fun i p => mx t.X₀ t.X₁ fun x => F i x + A x p) (2 * P₁.unit n κ + κ) := fun i p fe => by
    obtain ⟨⟨a, b⟩, p1, p2⟩ := feas_full.1 fe
    have s := hI.start i a b
    have q := (hI.live i a b).ask _ _ _ s.1 (top_mx hX _ _) p (col_full.2 ⟨p1, p2⟩)
    simp only [firstMaxT, val_bind, cost_bind, val_pure, cost_pure]
    exact ⟨q.1, by have := q.2.2.2; have := s.2; unfold LRec.siteOld at *; omega⟩
  obtain ⟨I', hI'⟩ := h₁ n (2 * P₁.unit n κ + κ) a R.two 1 l.W t.C₀ t.C₁ i₀ i₁ t.X₀ (fun i p => mx t.X₀ t.X₁ fun x => (F i x - F i t.X₀) + A x p) (fun i p => mx t.X₀ t.X₁ fun x => F i x + A x p) C (fun i => F i t.X₀) f
    (firstMaxT (R.siteOld l t.X₀ f)) l.snd.old (by omega) n2 (fun i a b => (hR i a b).2.mono (by omega)) (fun i p _ _ _ _ => by
      rw [← mx_add hX]; exact Pass.mx_congr hX fun x _ _ => by ring) (fun i a b => ⟨(rows i a b).1, (rows i a b).2.trans (by omega)⟩) fm fun p z fe => (hc p z fe).imp id fun x => x.trans (by omega)
  exact ⟨I', OldRow.Old.Good.mono hI' (by omega)⟩

/-! ### Finding a term -/

section
variable {s : ASt} {G : GView} {f j ω : ℕ} {τ : TermView} {r : TRec}

theorem find_spec (hG : (G.term j).cost ≤ ω) (e : (G.term j).val = some τ) (h : s.Has s.terms f τ.box r) : (s.findT G f j).val = some (τ, r) ∧ (s.findT G f j).cost ≤ ω + 3 * s.d + 1 := by
  have c := Dic.getT_cost (3 * s.d) (s.termKey f τ.box) s.terms
  unfold ASt.Has at h
  simp only [ASt.findT, ASt.getTerm, val_bind, cost_bind, e, h, val_pure, cost_pure, Option.map_some]
  exact ⟨trivial, by omega⟩

theorem lay_spec {q : ℕ} {ls : List LayerView} {Rs : List LRec} {l : LayerView} {R : LRec} (hG : (G.term j).cost ≤ ω) (e : (G.term j).val = some τ) (b : τ.body = .high ls) (h : s.Has s.terms f τ.box (.high Rs))
    (hl : ls[q]? = some l) (hR : Rs[q]? = some R) (few : ls.length ≤ ω) : (s.layT G f j q).val = some (τ.box, l, R) ∧ (s.layT G f j q).cost ≤ 3 * ω + 3 * s.d + 1 := by
  obtain ⟨a1, a2⟩ := find_spec hG e h
  have ql : q < ls.length := (List.getElem?_eq_some_iff.1 hl).1
  have d1 : ls.drop q = l :: ls.drop (q + 1) := by rw [List.drop_eq_getElem_cons ql, (List.getElem?_eq_some_iff.1 hl).2]
  obtain ⟨qR, eR⟩ := List.getElem?_eq_some_iff.1 hR
  have d2 : Rs.drop q = R :: Rs.drop (q + 1) := by rw [List.drop_eq_getElem_cons qR, eR]
  simp only [ASt.layT, val_bind, cost_bind, a1, b, val_dropL, cost_dropL, d1, d2, val_pure, cost_pure]
  exact ⟨trivial, by omega⟩
end

end RangeLIS.Short
