import RangeLIS.Short.CalcTurn

/-!
# Short proof, thm:calc: all paths of an ordered list

**Paper:** `sec:calc-helper`, "*Points*": "After `≲ 1` depths all pairs are solved."

`ways_spec`: `waysT` gives every pair its path and `ΔF^t_i(z)`; between two neighbours of the list few layers are lost (`Linked`), which is what the boxes need.  Time: `dep + 3` depths.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Calcul

open RangeLIS.Steps
open RangeLIS.Curve (Turn kids batchT joinT batch_ok kidsT_spec tot)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {T : Trio τ} {dep : ℕ}

local notation "EE" => envOf T n C W K X u D dep

/-- The time of the joins. -/
theorem join_cost {α δ : Type} : ∀ (R : List (Turn α (List δ) δ)) (A : List (List δ)), (joinT (fun w b b' => appendL b (w :: b')) R A).cost ≤ 2 * R.length + 1 + tot A
  | [], A => by simp [joinT]
  | .done b :: R, A => by
    have h := join_cost R A
    simp only [joinT, cost_bind, cost_pure, cost_tick, List.length_cons]; omega
  | .split x y g :: R, b :: b' :: A => by
    have h := join_cost R A
    simp only [joinT, val_bind, cost_bind, cost_pure, cost_tick, cost_appendL, List.length_cons, tot, List.map_cons, List.sum_cons] at h ⊢; omega
  | .split x y g :: R, [b] => by simp only [joinT, cost_bind, cost_tick, cost_pure]; omega
  | .split x y g :: R, [] => by simp only [joinT, cost_bind, cost_tick, cost_pure]; omega

theorem ans_tot {Ψ : ℕ} {gs : List Gap} {A : List (List (Way × ℤ))} (ok : ∀ g ∈ gs, g.len = g.pts.length) (h : List.Forall₂ (Ans C W X u D Ψ) gs A) : tot A = (gs.map Gap.len).sum := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    have := congrArg List.length h.same
    rw [List.length_map] at this
    have e := ok _ List.mem_cons_self
    have ih := ih fun g hg => ok g (List.mem_cons_of_mem _ hg)
    simp only [tot, List.map_cons, List.sum_cons] at ih ⊢; omega

/-- **All depths.** -/
theorem batch_all {Ψ P M : ℕ} (A : At b n ω κ cφ cρ C W K X u D src) (hT : TrioOk n κ cφ cρ C W K X u D T M) (hd : 4 * n + 4 ≤ 2 ^ dep) (d1 : 1 ≤ dep) (hM : 1 ≤ M) (hP : P ≤ n ^ 2) (few : 4 * Ψ ≤ L W.n ^ 3) :
    ∀ d ≤ Ψ, ∀ gs, GapsOk C W X D Ψ P d gs → List.Forall₂ (Ans C W X u D Ψ) gs (batchT (turnT EE) (fun w b b' => appendL b (w :: b')) d gs).val ∧
      (batchT (turnT EE) (fun w b b' => appendL b (w :: b')) d gs).cost ≤ d * (118 * M * dep ^ 2 * allLoad κ cφ cρ C W u D P + 40 * (P + 1)) + 1 := by
  intro d
  induction d with
  | zero =>
    intro _ gs H
    have : gs = [] := List.eq_nil_iff_forall_not_mem.2 fun g hg => by have := H.deep g hg; omega
    subst this
    exact ⟨.nil, by simp [batchT]⟩
  | succ d ih =>
    intro hΨ gs H
    cases gs with
    | nil => exact ⟨.nil, by simp [batchT]⟩
    | cons g gs =>
      obtain ⟨t1, t2⟩ := turn_ok (T := T) (dep := dep) A hT hd d1 hM hP few H
      have H' := gaps_next hΨ H t1
      obtain ⟨a1, a2⟩ := ih (by omega) _ H'
      obtain ⟨k1, k2⟩ := kidsT_spec (turnT EE (g :: gs)).val
      have fits := (RangeLIS.Curve.forall₂_mem t1).imp fun g' t h => fits_ok (show Ψ - (d + 1) < Ψ by omega) (H.ok g' h.1) h.2
      have j := join_cost (turnT EE (g :: gs)).val (batchT (turnT EE) (fun w b b' => appendL b (w :: b')) d (kids (turnT EE (g :: gs)).val)).val
      have t := ans_tot (fun g hg => (H'.ok g hg).len) a1
      have l := t1.length_eq
      have h1 := H'.sum
      have h2 := H.num
      simp only [batchT, val_bind, cost_bind, cost_tick, k1, k2]
      refine ⟨RangeLIS.Curve.joinT_ok fits a1, ?_⟩
      rw [Nat.succ_mul]
      rw [← l] at j
      rw [t] at j
      omega

variable (C) in
/-- An ordered list of pairs of the shape. -/
structure PairsOk (ps : List (ℤ × ℤ)) : Prop where
  pts : ∀ p ∈ ps, (C.fst C.t ≤ p.1 ∧ p.1 ≤ C.i₁) ∧ C.I.d ≤ p.2 ∧ p.2 ≤ C.I.e
  ord : ps.Pairwise Le

/-- **All paths of an ordered list of pairs.** -/
theorem ways_spec {M : ℕ} (A : At b n ω κ cφ cρ C W K X u D src) (hT : TrioOk n κ cφ cρ C W K X u D T M) (hd : 4 * n + 4 ≤ 2 ^ dep) (d1 : 1 ≤ dep) (hM : 1 ≤ M) (few : 4 * (dep + 3) ≤ L W.n ^ 3)
    {ps : List (ℤ × ℤ)} (H : PairsOk C ps) (h2 : ps.length ≤ n ^ 2) (h3 : ps.length + 1 ≤ 2 ^ (dep + 2)) :
    Ans C W X u D (dep + 3) ⟨none, none, ps, ps.length⟩ (waysT EE ps).val ∧ (waysT EE ps).cost ≤ (dep + 3) * (118 * M * dep ^ 2 * allLoad κ cφ cρ C W u D ps.length + 41 * (ps.length + 1)) := by
  have G : GapsOk C W X D (dep + 3) ps.length (dep + 3) [⟨none, none, ps, ps.length⟩] := by
    refine ⟨fun g hg => ?_, List.pairwise_singleton _ _, fun g hg => ?_, by simp, by simp⟩
    · cases List.mem_singleton.1 hg
      refine ⟨rfl, H.pts, H.ord, fun w hw => (by cases hw), fun w hw => (by cases hw), fun c hc j σ ls e e' => ?_⟩
      refine le_trans (le_of_eq ?_) (Nat.zero_le _)
      rw [mul_eq_zero]
      classical
      exact Or.inr (List.countP_eq_zero.2 fun x _ h => (of_decide_eq_true h) ⟨fun r hr => (by cases hr), fun r hr => (by cases hr)⟩)
    · cases List.mem_singleton.1 hg
      have : 2 ^ (dep + 3) = 2 * 2 ^ (dep + 2) := by ring
      show 2 * ps.length + 2 ≤ _; omega
  obtain ⟨b1, b2⟩ := batch_all (T := T) (dep := dep) A hT hd d1 hM h2 few (dep + 3) le_rfl _ G
  unfold waysT
  simp only [val_bind, cost_bind, val_lenL, cost_lenL, val_pure, cost_pure]
  constructor
  · change Ans _ _ _ _ _ _ _ (List.headD (batchT (turnT EE) _ (dep + 3) _).val [])
    generalize (batchT (turnT EE) (fun w b b' => appendL b (w :: b')) (dep + 3) [⟨none, none, ps, ps.length⟩]).val = B at b1
    cases b1 with
    | cons h _ => exact h
  · refine le_trans (Nat.add_le_add_left (Nat.add_le_add_right b2 0) _) ?_
    have e : (dep + 3) * (118 * M * dep ^ 2 * allLoad κ cφ cρ C W u D ps.length + 41 * (ps.length + 1)) = (dep + 3) * (118 * M * dep ^ 2 * allLoad κ cφ cρ C W u D ps.length + 40 * (ps.length + 1)) + (dep + 3) * (ps.length + 1) := by ring
    have : 3 * (ps.length + 1) ≤ (dep + 3) * (ps.length + 1) := Nat.mul_le_mul_right _ (by omega)
    omega

end

end RangeLIS.Short.Calcul
