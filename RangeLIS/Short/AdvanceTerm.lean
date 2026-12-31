import RangeLIS.Short.AdvanceLayer

/-!
# Short proof: one name in a whole term

**Paper:** `lem:advance`.  `rec_move`: the program `recT` for the name `i`; the scores go from the date `D₁` to the date `D₂`, the weights change by the sum of `ws`.  Everything about the other names, and (D3), stays.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open RangeLIS.Curve.Ind (Truth)
open DynLIS.CubeOuter (Price lg)

/-- The readers and screens of a term, for the scores of `D₁` and `D₂`. -/
def TermMode (b : Bool) (τ : TermView) (W : Truth) (I : Ind.Place) (D₁ D₂ k κ φ ρ : ℕ) : Prop := match τ.body with
  | .ord s => ModeOk (s.mode b) (full τ.box.X₀ τ.box.X₁ τ.box.C₀ τ.box.C₁) (transAt W I D₁) (transAt W I D₂) k κ φ ρ
  | .high ls => ls.length ≤ κ ∧ ∀ l ∈ ls, ModeOk (l.fst.mode b) (full τ.box.X₀ τ.box.X₁ 1 l.W) (l.at_ W I D₁).fl (l.at_ W I D₂).fl k κ φ ρ ∧ ModeOk (l.snd.mode b) (full 1 l.W τ.box.C₀ τ.box.C₁) (l.at_ W I D₁).sl (l.at_ W I D₂).sl k κ φ ρ

section
variable {W : Truth} {I : Ind.Place} {D₁ D₂ : ℕ} {t : Pass.Term} {n κ a φ ρ k : ℕ} {b : Bool} {i i₀ i₁ : ℤ} {N : ℤ → ℤ} {ws : List (Bool × ℤ × ℤ)}

/-- What holds for the records `Rs` of the layers `ls`. -/
def LayersFit (n κ a : ℕ) (t : Pass.Term) (i₀ i₁ : ℤ) (ls : List LayerView) (Rs : List LRec) : Prop := List.Forall₂ (fun (l : LayerView) R => R.Sz a i₁ ∧ (1 ≤ l.ps.size → LRec.Fits R n κ a t l.W i₀ i₁)) ls Rs
def LayersAt (κ a : ℕ) (t : Pass.Term) (W : Truth) (I : Ind.Place) (D : ℕ) (i : ℤ) (N : ℤ → ℤ) (ls : List LayerView) (Rs : List LRec) : Prop :=
  List.Forall₂ (fun (l : LayerView) R => 1 ≤ l.ps.size → LRec.At R κ a t l.W i N (l.at_ W I D).fl (l.at_ W I D).sl) ls Rs
def LayersCols (κ : ℕ) (t : Pass.Term) (W : Truth) (I : Ind.Place) (D : ℕ) (ls : List LayerView) (Rs : List LRec) : Prop :=
  List.Forall₂ (fun (l : LayerView) R => 1 ≤ l.ps.size → LRec.Cols R κ t l.W (l.at_ W I D).fl (l.at_ W I D).sl) ls Rs

/-- The keys keep their number of digits. -/
theorem move_digits (b : Bool) (i : ℤ) (ws : List (Bool × ℤ × ℤ)) (l : LayerView) (R : LRec) : (moveLayerT b i ws l R).val.one.d = R.one.d ∧ (moveLayerT b i ws l R).val.two.d = R.two.d := by
  unfold moveLayerT; split_ifs <;> exact ⟨rfl, rfl⟩

theorem layers_move {P : Price} (h : ∀ (R : LRec) (l : LayerView) (A A' C C' : BelowHalf.Meet.Mat), 1 ≤ l.ps.size →
      R.Fits n κ a t l.W i₀ i₁ → R.At κ a t l.W i N A C → ModeOk (l.fst.mode b) (full t.X₀ t.X₁ 1 l.W) A A' k κ φ ρ → ModeOk (l.snd.mode b) (full 1 l.W t.C₀ t.C₁) C C' k κ φ ρ →
      let r := moveLayerT b i ws l R
      r.val.Fits n κ (a + 4 * (k + ws.length + 1)) t l.W i₀ i₁ ∧ r.val.At κ (a + 4 * (k + ws.length + 1)) t l.W i (fun x => N x + total ws x) A' C' ∧ (∀ a' j N' A₁ C₁, i₀ ≤ j → j ≤ i₁ → j ≠ i → R.At κ a' t l.W j N' A₁ C₁ → r.val.At κ a' t l.W j N' A₁ C₁) ∧
        (r.val.lo = R.lo ∧ r.val.hi = R.hi) ∧ r.cost ≤ P.unit n κ * (k + ws.length + φ + ρ + 1)) :
    ∀ (ls : List LayerView) (Rs : List LRec), LayersFit n κ a t i₀ i₁ ls Rs → LayersAt κ a t W I D₁ i N ls Rs →
      (∀ l ∈ ls, ModeOk (l.fst.mode b) (full t.X₀ t.X₁ 1 l.W) (l.at_ W I D₁).fl (l.at_ W I D₂).fl k κ φ ρ ∧ ModeOk (l.snd.mode b) (full 1 l.W t.C₀ t.C₁) (l.at_ W I D₁).sl (l.at_ W I D₂).sl k κ φ ρ) →
      let r := layersT b i ws ls Rs
      LayersFit n κ (a + 4 * (k + ws.length + 1)) t i₀ i₁ ls r.val ∧ LayersAt κ (a + 4 * (k + ws.length + 1)) t W I D₂ i (fun x => N x + total ws x) ls r.val ∧
        (∀ a' j N' D, i₀ ≤ j → j ≤ i₁ → j ≠ i → LayersAt κ a' t W I D j N' ls Rs → LayersAt κ a' t W I D j N' ls r.val) ∧
        (∀ κ' D, LayersCols κ' t W I D ls Rs → LayersCols κ' t W I D ls r.val) ∧ r.cost ≤ ls.length * (P.unit n κ * (k + ws.length + φ + ρ + 1) + 2) + 1
  | [], [], _, _, _ => ⟨.nil, .nil, fun _ _ _ _ _ _ _ _ => .nil, fun _ _ _ => .nil, by simp [layersT]⟩
  | [], _ :: _, a, _, _ => nomatch a
  | _ :: _, [], a, _, _ => nomatch a
  | l :: ls, R :: Rs, .cons f as, .cons c cs, m => by
    have ih := layers_move h ls Rs as cs fun l' q => m l' (List.mem_cons_of_mem _ q)
    dsimp only at ih ⊢
    have m := m l List.mem_cons_self
    simp only [layersT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, add_zero, List.length_cons]
    generalize layersT b i ws ls Rs = r at ih
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    have ec : (ls.length + 1) * (P.unit n κ * (k + ws.length + φ + ρ + 1) + 2) = ls.length * (P.unit n κ * (k + ws.length + φ + ρ + 1) + 2) + (P.unit n κ * (k + ws.length + φ + ρ + 1) + 2) := by ring
    by_cases s : 1 ≤ l.ps.size
    · have q := h R l _ _ _ _ s (f.2 s) (c s) m.1 m.2
      dsimp only at q
      generalize er : moveLayerT b i ws l R = r' at q
      obtain ⟨q1, q2, q3, ⟨q4, q5⟩, q6⟩ := q
      have sz : r'.val.Sz (a + 4 * (k + ws.length + 1)) i₁ := by
        have dg := move_digits b i ws l R
        rw [show moveLayerT b i ws l R = r' from er] at dg
        have f1 := (f.2 s)
        exact ⟨⟨by rw [q1.one.2, ← f1.one.2]; exact (f.1.1.later (Nat.le_add_right _ _)).first, by rw [dg.1]; exact (f.1.1.later (Nat.le_add_right _ _)).digits, q1.one.1.small⟩,
          by rw [q1.two.2, ← f1.two.2]; exact (f.1.2.later (Nat.le_add_right _ _)).first, by rw [dg.2]; exact (f.1.2.later (Nat.le_add_right _ _)).digits, q1.two.1.small⟩
      refine ⟨.cons ⟨sz, fun _ => q1⟩ i1, .cons (fun _ => q2) i2, fun a' j N' D j0 j1 ne hj => ?_, fun κ' D hj => ?_, by omega⟩
      · cases hj with | cons x xs => exact .cons (fun s => q3 _ _ _ _ _ j0 j1 ne (x s)) (i3 a' j N' D j0 j1 ne xs)
      · cases hj with | cons x xs => exact .cons (fun s y hy => by have := x s y hy; unfold LRec.Cols at x; rw [q4, q5]; exact this) (i4 κ' D xs)
    · have e : moveLayerT b i ws l R = (do tick; return R) := by unfold moveLayerT; exact if_pos (by omega)
      rw [e]
      simp only [val_bind, cost_bind, cost_tick, val_pure, cost_pure]
      refine ⟨.cons ⟨f.1.later (Nat.le_add_right _ _), fun x => (s x).elim⟩ i1, .cons (fun x => (s x).elim) i2, fun a' j N' D j0 j1 ne hj => ?_, fun κ' D hj => ?_, by omega⟩
      · cases hj with | cons x xs => exact .cons x (i3 a' j N' D j0 j1 ne xs)
      · cases hj with | cons x xs => exact .cons x (i4 κ' D xs)
end

/-- **One name in one term.** -/
theorem rec_move : ∃ P : Price, ∀ (n κ a φ ρ k : ℕ) (b : Bool) (r : TRec) (τ : TermView) (W : Truth) (I : Ind.Place) (D₁ D₂ : ℕ) (i i₀ i₁ : ℤ) (N : ℤ → ℤ) (ws : List (Bool × ℤ × ℤ)), TermMode b τ W I D₁ D₂ k κ φ ρ →
    r.Fits n κ a τ i₀ i₁ → i₀ ≤ i → i ≤ i₁ → r.At κ a τ W I D₁ i N →
    let r' := recT b i ws τ r
    r'.val.Fits n κ (a + 4 * (k + ws.length + 1)) τ i₀ i₁ ∧ r'.val.At κ (a + 4 * (k + ws.length + 1)) τ W I D₂ i (fun x => N x + total ws x) ∧ (∀ a' j N' D, i₀ ≤ j → j ≤ i₁ → j ≠ i → r.At κ a' τ W I D j N' → r'.val.At κ a' τ W I D j N') ∧
      (∀ κ' D, r.Cols κ' τ W I D → r'.val.Cols κ' τ W I D) ∧ r'.cost ≤ (κ + 1) * P.unit n κ * (k + ws.length + φ + ρ + 1) := by
  obtain ⟨P₁, h₁⟩ := cel_move
  obtain ⟨P₂, h₂⟩ := layer_move
  obtain ⟨P, hP⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => P₁.unit n κ + P₂.unit n κ + 3 := by cheap
  refine ⟨P, fun n κ a φ ρ k b r τ W I D₁ D₂ i i₀ i₁ N ws hm hf i0 i1 ha => ?_⟩
  have pr := hP n κ
  beta_reduce at pr
  unfold TermMode at hm
  unfold TRec.Fits at hf ⊢
  unfold TRec.At at ha ⊢
  unfold TRec.Cols
  dsimp only
  cases hb : τ.body with
  | ord s =>
    rw [hb] at hm hf ha
    cases r with
    | high => exact hf.elim
    | ord K =>
      dsimp only at hm hf ha
      have dg : (K.renewT i (s.mode b).1 (s.mode b).2 ws).val.1.d = K.d := rfl
      have q := h₁ n κ a φ ρ k K _ _ _ _ i i₁ N _ _ (s.mode b) ws hf.1.1 (by rw [hf.1.2]; exact i0) i1 ha hm
      dsimp only at q
      simp only [recT, hb, val_bind, cost_bind, val_pure, cost_pure, add_zero]
      generalize K.renewT i (s.mode b).1 (s.mode b).2 ws = r at q dg
      obtain ⟨a1, a2, a3, a4, -, -, a7⟩ := q
      have l1 : a + (k + ws.length + 1) ≤ a + 4 * (k + ws.length + 1) := by omega
      refine ⟨⟨⟨a1.later l1, a2.trans hf.1.2⟩, by rw [a2]; exact (hf.2.later (Nat.le_add_right _ _)).first, by rw [dg]; exact (hf.2.later (Nat.le_add_right _ _)).digits, (a1.later l1).small⟩, a3.later l1, fun a' j N' D j0 j1 ne hj => a4 _ _ _ _ _ _ _ _ _ (by rw [hf.1.2]; exact j0) j1 ne hj, fun _ _ _ => trivial, a7.trans (Nat.mul_le_mul_right _ ((show P₁.unit n κ ≤ P.unit n κ by omega).trans (Nat.le_mul_of_pos_left _ (by omega))))⟩
  | high ls =>
    rw [hb] at hm hf ha
    cases r with
    | ord => exact hf.elim
    | high Rs =>
      dsimp only at hm hf ha
      have q := layers_move (P := P₂) (W := W) (I := I) (D₁ := D₁) (D₂ := D₂) (fun R l A A' C C' s f x m m' => h₂ n κ a φ ρ k b R τ.box l i i₀ i₁ N A A' C C' ws s f i0 i1 x m m') ls Rs hf ha hm.2
      dsimp only at q
      simp only [recT, hb, val_bind, cost_bind, val_pure, cost_pure, add_zero]
      generalize layersT b i ws ls Rs = r at q
      obtain ⟨a1, a2, a3, a4, a5⟩ := q
      refine ⟨a1, a2, a3, a4, a5.trans ?_⟩
      set X := k + ws.length + φ + ρ + 1 with eX
      have X1 : 1 ≤ X := by omega
      calc _ ≤ κ * (P₂.unit n κ * X + 2) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hm.1) _
        _ ≤ κ * (P₂.unit n κ * X + 2 * X) + X := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) X1
        _ = (κ * (P₂.unit n κ + 2) + 1) * X := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)

end RangeLIS.Short
