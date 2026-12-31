import RangeLIS.Short.UnitCostDefs

/-!
# Short proof, the costs of a group, part 2: *Build* and the walks of *Save*

**Paper:** `lem:units` (c), (d); the procedure *Save* of `sec:periods`.

**`finish_cost`** (lines 1 to 4), **`build_cost`** (lists of `1 + m` for each unit built), **`renew_cost`** (lines 5 to 8): paid by `money`, by the `credit` of the period, and by what was kept in a suspended unit (`gone`).
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock.Pay

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

variable {b u t τ D D' ω K Λ X e₀ : ℕ} {W : Truth} {G : Given} {A : Makers} {P : Part} {fin : Prop} {v : Ev} {F : ℕ → ℕ} {d e : ℤ} {T : Tree}

theorem root_calm (h : T.Ok u W G τ D fin d e) (q : T.root.k = 0) : ∀ P ∈ T.parts, P.k = 0 := by
  refine h.calm ?_
  have : T.root.k = ((part G.I d e).own W τ D).length := by
    cases T with
    | leaf P => exact own_unit h.2.1 h.1
    | cross P lo hi => exact own_unit h.2.1 h.1
  exact List.length_eq_zero_iff.1 (by rw [← this, q])

/-- **Lines 1 to 4.** -/
theorem finish_cost (hW : W.Ok b) (hΛ : Sorts W Λ) (hX : Rates ω K Λ X e₀) : ∀ {T : Tree} {d e : ℤ} (acc : List ℕ), T.Ok u W G τ D False d e → (∀ P ∈ (T.finish (paper u) τ D).parts, Fair A ω K F τ P) →
    ((upT A τ T).finishT (paper u) τ D acc).cost + fsum F ((upT A τ T).finishT (paper u) τ D acc).val.2 + T.sum (money A X) + (T.finish (paper u) τ D).sum (credit (2 * e₀) 1) ≤
      (T.finish (paper u) τ D).sum (money A X) + T.sum (credit (2 * e₀) 2) + fsum F acc + if T.root.k = 0 then 1 else 0 := by
  have sm := hX.small
  have calm : ∀ {T : Tree} {d e : ℤ}, T.Ok u W G τ D False d e → T.root.k = 0 → (T.finish (paper u) τ D).sum (money A X) = T.sum (money A X) ∧ (T.finish (paper u) τ D).sum (credit (2 * e₀) 1) ≤ T.sum (credit (2 * e₀) 2) := fun {T d e} h q => by
    have z := root_calm h q
    rw [finish_same (paper u) fun P hP => finish_calm (h.good P hP).1 (z P hP)]
    exact ⟨rfl, sum_le fun P _ => Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))⟩
  have unit : ∀ {P : Part}, Fit u W G τ D False P → P.k ≠ 0 → Fair A ω K F τ (P.finish (paper u) τ D) → ((upOf A P τ).finishT (paper u) τ D).val.1 = upOf A (P.finish (paper u) τ D) τ ∧
      ∀ acc, ((upOf A P τ).finishT (paper u) τ D).cost + ((upOf A (P.finish (paper u) τ D) τ).namesT ((upOf A P τ).finishT (paper u) τ D).val.2 acc).cost +
        fsum F ((upOf A (P.finish (paper u) τ D) τ).namesT ((upOf A P τ).finishT (paper u) τ D).val.2 acc).val + money A X P + credit (2 * e₀) 1 (P.finish (paper u) τ D) + e₀ ≤
          money A X (P.finish (paper u) τ D) + credit (2 * e₀) 2 P + fsum F acc := by
    intro P f q w
    refine ⟨finish_val hW f q, fun acc => ?_⟩
    have p := finish_pay hW hΛ hX f q w.cheap w.heavy
    have n := names_toll w ((upOf A P τ).finishT (paper u) τ D).val.2 acc
    omega
  intro T
  induction T with
  | leaf P =>
    intro d e acc h H
    by_cases q : P.k = 0
    · obtain ⟨c1, c2⟩ := calm h q
      rw [c1, show (Tree.leaf P).root = P from rfl, ite_eq_left q]
      unfold upT UTree.finishT
      rw [cost_bind, val_bind, ite_eq_left ((up_k P τ).trans q)]
      simp only [cost_pure, val_pure, cost_tick]
      omega
    · obtain ⟨r, f, -⟩ := h
      obtain ⟨n1, n2⟩ := unit f q (H _ (List.mem_singleton_self _))
      have n2 := n2 acc
      unfold Tree.finish upT UTree.finishT Tree.root
      rw [cost_bind, val_bind, ite_eq_right (fun w => q ((up_k P τ).symm.trans w)), ite_eq_right q, Tree.sum_leaf, Tree.sum_leaf, Tree.sum_leaf, Tree.sum_leaf]
      simp only [cost_bind, val_bind, cost_pure, val_pure, cost_tick, n1]
      omega
  | cross P lo hi ih ih' =>
    intro d e acc h H
    by_cases q : P.k = 0
    · obtain ⟨c1, c2⟩ := calm h q
      rw [c1, show (Tree.cross P lo hi).root = P from rfl, ite_eq_left q]
      unfold upT UTree.finishT
      rw [cost_bind, val_bind, ite_eq_left ((up_k P τ).trans q)]
      simp only [cost_pure, val_pure, cost_tick]
      omega
    · obtain ⟨r, f, x, y, a, a'⟩ := h
      obtain ⟨H1, H2, H3⟩ := parts_lo H
      obtain ⟨n1, n2⟩ := unit f q H1
      have n2 := n2 acc
      unfold Tree.finish upT UTree.finishT Tree.root
      rw [cost_bind, val_bind, ite_eq_right (fun w => q ((up_k P τ).symm.trans w)), ite_eq_right q]
      simp only [Tree.sum_cross, cost_bind, val_bind, cost_pure, val_pure, cost_tick, n1]
      have i1 := ih ((upOf A (P.finish (paper u) τ D) τ).namesT ((upOf A P τ).finishT (paper u) τ D).val.2 acc).val a H2
      have i2 := ih' ((upT A τ lo).finishT (paper u) τ D ((upOf A (P.finish (paper u) τ D) τ).namesT ((upOf A P τ).finishT (paper u) τ D).val.2 acc).val).val.2 a' H3
      have o : ∀ T : Tree, (if T.root.k = 0 then 1 else 0) ≤ 1 := fun T => by split_ifs <;> omega
      have o1 := o lo; have o2 := o hi
      omega

/-! ### Build -/

/-- One new unit. -/
theorem new_cost (hX : Rates ω K Λ X e₀) {κ : Kind} {H : Given} (hκ : κ = .leaf ∨ κ = .cross) (hP : P = ⟨κ, H, [], 0, none⟩) (w : Fair A ω K F D P) (acc : List ℕ) :
    (newT (A := A) κ H acc).cost + fsum F (newT (A := A) κ H acc).val.2 + e₀ * (1 + H.Z.length) ≤ money A X P + fsum F acc := by
  subst hP
  have p := new_pay (H := H) (κ := κ) hX hκ w.cheap.1 (up_none (A := A) (τ := D) (P := ⟨κ, H, [], 0, none⟩) rfl) w.heavy w.all
  have n := names_toll w (upOf A ⟨κ, H, [], 0, none⟩ D).view.all.val acc
  have ec : (newT (A := A) κ H acc).cost = ((A.maker κ).birth H).cost + ((upOf A ⟨κ, H, [], 0, none⟩ D).view.all.cost + ((upOf A ⟨κ, H, [], 0, none⟩ D).namesT (upOf A ⟨κ, H, [], 0, none⟩ D).view.all.val acc).cost) := rfl
  have ev : (newT (A := A) κ H acc).val.2 = ((upOf A ⟨κ, H, [], 0, none⟩ D).namesT (upOf A ⟨κ, H, [], 0, none⟩ D).view.all.val acc).val := rfl
  rw [ec, ev]; omega

theorem build_cost (hX : Rates ω K Λ X e₀) : ∀ (f : ℕ) {d e : ℤ} {Z : List PaperText.Below.Pt} (acc : List ℕ), (∀ P ∈ (build G D f d e Z).parts, Fair A ω K F D P) →
    (buildT (A := A) G D f d e Z acc).cost + fsum F (buildT (A := A) G D f d e Z acc).val.2 ≤ (build G D f d e Z).sum (money A X) + fsum F acc := by
  have sm := hX.small
  have few : ∀ m : ℕ, 20 * (1 + m) ≤ e₀ * (1 + m) := fun m => Nat.mul_le_mul_right _ sm
  intro f
  induction f with
  | zero =>
    intro d e Z acc H
    have n := new_cost (κ := .leaf) (P := (treePart G D .leaf d e 1 0 Z)) (H := (treePart G D .leaf d e 1 0 Z).G) hX (Or.inl rfl) rfl (H _ (List.mem_singleton_self _)) acc
    have := few Z.length
    unfold build buildT
    rw [Tree.sum_leaf]
    simp only [cost_bind, val_bind, cost_pure, val_pure, cost_tick]
    change _ + e₀ * (1 + Z.length) ≤ _ at n
    omega
  | succ f ih =>
    intro d e Z acc H
    have fw := few Z.length
    unfold build at H ⊢
    unfold buildT
    rw [cost_bind, val_bind, val_lenL, cost_lenL]
    by_cases q : Z.length ≤ G.N.S ^ 2 ∨ e ≤ d + 1
    · rw [ite_eq_left q] at H
      simp only [ite_eq_left q]
      have n := new_cost (κ := .leaf) (P := (treePart G D .leaf d e 1 0 Z)) (H := (treePart G D .leaf d e 1 0 Z).G) hX (Or.inl rfl) rfl (H _ (List.mem_singleton_self _)) acc
      rw [Tree.sum_leaf]
      simp only [cost_bind, val_bind, cost_pure, val_pure]
      change _ + e₀ * (1 + Z.length) ≤ _ at n
      omega
    · rw [ite_eq_right q] at H
      simp only [ite_eq_right q]
      obtain ⟨H1, H2, H3⟩ := parts_lo H
      have n := new_cost (κ := .cross) (P := (treePart G D .cross d e (sizeOf G.N.S Z.length) ((d + e + 1) / 2) Z)) (H := (treePart G D .cross d e (sizeOf G.N.S Z.length) ((d + e + 1) / 2) Z).G) hX (Or.inr rfl) rfl H1 acc
      change _ + e₀ * (1 + Z.length) ≤ _ at n
      rw [Tree.sum_cross]
      simp only [cost_bind, val_bind, cost_pure, val_pure, cost_filterL, val_filterL]
      have i1 := ih (newT (A := A) .cross (treePart G D .cross d e (sizeOf G.N.S Z.length) ((d + e + 1) / 2) Z).G acc).val.2 H2
      have i2 := ih (buildT (A := A) G D f d ((d + e + 1) / 2 - 1) (Z.filter fun c => decide (d < c.2 ∧ c.2 ≤ (d + e + 1) / 2 - 1)) (newT (A := A) .cross (treePart G D .cross d e (sizeOf G.N.S Z.length) ((d + e + 1) / 2) Z).G acc).val.2).val.2 H3
      omega

/-! ### Lines 5 to 8 -/

theorem renew_calm : ∀ {T : Tree}, (∀ P ∈ T.parts, P.k = 0 ∧ P.sus = none) → T.renew D G = T
  | .leaf P, h => by obtain ⟨a, c⟩ := h P (List.mem_singleton_self _); unfold Tree.renew; rw [c]; unfold Part.renew; rw [ite_eq_left a]
  | .cross P lo hi, h => by
    obtain ⟨⟨a, c⟩, h2, h3⟩ := parts_lo h
    unfold Tree.renew
    rw [renew_calm h2, renew_calm h3]; unfold Tree.recross; rw [c]; unfold Part.renew; rw [ite_eq_left a]

theorem renew_cost (hW : W.Ok b) (hΛ : Sorts W Λ) (hX : Rates ω K Λ X e₀) : ∀ {T : Tree} {d e : ℤ} (acc : List ℕ), T.Ok u W G τ D True d e → (∀ P ∈ (T.renew D G).parts, Fair A ω K F D P) →
    ((upT A τ T).renewT D G acc).cost + fsum F ((upT A τ T).renewT D G acc).val.2 + T.sum (money A X) ≤
      (T.renew D G).sum (money A X) + T.sum (credit (2 * e₀) 1) + T.sum (gone A X) + fsum F acc + if T.root.k = 0 then 1 else 0 := by
  have sm := hX.small
  have calm : ∀ {T : Tree} {d e : ℤ}, T.Ok u W G τ D True d e → T.root.k = 0 → T.renew D G = T := fun {T d e} h q =>
    renew_calm fun P hP => ⟨root_calm h q P hP, calm_none (h.good P hP).1 (root_calm h q P hP)⟩
  have unit : ∀ {P : Part}, Fit u W G τ D True P → P.sus = none → P.k ≠ 0 → Fair A ω K F D (P.renew D) → ((upOf A P τ).renewT D).val.1 = upOf A (P.renew D) D ∧
      ∀ acc, ((upOf A P τ).renewT D).cost + ((upOf A (P.renew D) D).namesT ((upOf A P τ).renewT D).val.2 acc).cost + fsum F ((upOf A (P.renew D) D).namesT ((upOf A P τ).renewT D).val.2 acc).val + money A X P + e₀ ≤
          money A X (P.renew D) + credit (2 * e₀) 1 P + fsum F acc := by
    intro P f hs q w
    refine ⟨renew_val f hs q, fun acc => ?_⟩
    have p := renew_pay (A := A) hX f hs q w.heavy
    have n := names_toll w ((upOf A P τ).renewT D).val.2 acc
    omega
  intro T
  induction T with
  | leaf P =>
    intro d e acc h H
    by_cases q : P.k = 0
    · rw [calm h q, show (Tree.leaf P).root = P from rfl, ite_eq_left q]
      unfold upT UTree.renewT
      rw [cost_bind, val_bind, ite_eq_left ((up_k P τ).trans q)]
      simp only [cost_pure, val_pure, cost_tick]
      omega
    · obtain ⟨r, f, -⟩ := h
      obtain ⟨g1, g2, g3, g4, g5⟩ := upOf_same (A := A) (P := P) (τ := τ)
      unfold Tree.renew at H ⊢
      unfold upT UTree.renewT Tree.root
      rw [cost_bind, val_bind, ite_eq_right (fun w => q ((up_k P τ).symm.trans w)), ite_eq_right q, Tree.sum_leaf, Tree.sum_leaf, Tree.sum_leaf]
      cases hs : P.sus with
      | none =>
        rw [hs] at H
        obtain ⟨n1, n2⟩ := unit f hs q (H _ (List.mem_singleton_self _))
        have n2 := n2 acc
        rw [ite_eq_right (by rw [g4, hs]; simp)]
        dsimp only
        rw [Tree.sum_leaf]
        simp only [cost_bind, val_bind, cost_pure, val_pure, cost_tick, n1]
        omega
      | some f' =>
        rw [hs] at H
        have p := points_pay (A := A) hW hΛ hX f hs
        have m := build_cost (A := A) (F := F) (G := G) (D := D) hX (P.G.I.e - P.G.I.d).toNat acc H
        rw [ite_eq_left (by rw [g4, hs]; rfl)]
        dsimp only
        rw [cost_bind, val_bind, points_val hW f hs, g1]
        simp only [cost_tick]
        omega
  | cross P lo hi ih ih' =>
    intro d e acc h H
    by_cases q : P.k = 0
    · rw [calm h q, show (Tree.cross P lo hi).root = P from rfl, ite_eq_left q]
      unfold upT UTree.renewT
      rw [cost_bind, val_bind, ite_eq_left ((up_k P τ).trans q)]
      simp only [cost_pure, val_pure, cost_tick]
      omega
    · obtain ⟨r, f, x, y, a, a'⟩ := h
      obtain ⟨g1, g2, g3, g4, g5⟩ := upOf_same (A := A) (P := P) (τ := τ)
      have o : ∀ T : Tree, (if T.root.k = 0 then 1 else 0) ≤ 1 := fun T => by split_ifs <;> omega
      have o1 := o lo; have o2 := o hi
      unfold Tree.renew at H ⊢
      unfold upT UTree.renewT Tree.root
      obtain ⟨H1, H2, H3⟩ := parts_lo H
      rw [cost_bind, val_bind, ite_eq_right (fun w => q ((up_k P τ).symm.trans w)), ite_eq_right q]
      unfold Tree.recross at H1 ⊢
      cases hs : P.sus with
      | none =>
        rw [hs] at H1
        obtain ⟨n1, n2⟩ := unit f hs q H1
        have n2 := n2 acc
        rw [ite_eq_right (by rw [g4, hs]; simp)]
        dsimp only
        simp only [Tree.sum_cross, cost_bind, val_bind, cost_pure, val_pure, cost_tick, n1]
        have i1 := ih ((upOf A (P.renew D) D).namesT ((upOf A P τ).renewT D).val.2 acc).val a H2
        have i2 := ih' ((upT A τ lo).renewT D G ((upOf A (P.renew D) D).namesT ((upOf A P τ).renewT D).val.2 acc).val).val.2 a' H3
        omega
      | some f' =>
        rw [hs] at H1
        have p := points_pay (A := A) hW hΛ hX f hs
        have n := new_cost (κ := .cross) (P := (treePart G D .cross P.G.I.d P.G.I.e (sizeOf G.N.S f'.points.length) P.G.mid f'.points)) (H := (treePart G D .cross P.G.I.d P.G.I.e (sizeOf G.N.S f'.points.length) P.G.mid f'.points).G) hX (Or.inr rfl) rfl H1 acc
        rw [ite_eq_left (by rw [g4, hs]; rfl)]
        dsimp only
        simp only [Tree.sum_cross, cost_bind, val_bind, cost_pure, val_pure, cost_tick, points_val hW f hs, g1, cost_lenL, val_lenL]
        generalize newT (A := A) .cross (treePart G D .cross P.G.I.d P.G.I.e (sizeOf G.N.S f'.points.length) P.G.mid f'.points).G acc = nw at n ⊢
        have i1 := ih nw.val.2 a H2
        have i2 := ih' ((upT A τ lo).renewT D G nw.val.2).val.2 a' H3
        omega

end RangeLIS.Short.Clock.Pay
