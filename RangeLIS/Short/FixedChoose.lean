import RangeLIS.Short.FixedClaims
import RangeLIS.Short.FixedFew

/-!
# lem:fixed, part 10: one of two structures

`FC`: the claims of the contract for this lemma.  **`choose_ok`**: they hold for `choose`, if they hold for both structures in their cases.  `idle_ok`: "a structure without … a source costs nothing".
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)

variable {W : Truth} {r : Life} {leg : Bool} {E : Env} {ω K K' : ℕ} {A A' : SMaker} {P P' : Truth → Life → Prop}

/-- **The claims of lem:fixed** for the lives with `P`. -/
def FC (E : Env) (ω K : ℕ) (leg : Bool) (A : SMaker) (P : Truth → Life → Prop) : Prop :=
  SideClaims E ω K A P massOf (fun _ _ => 0) massOf (shapeOf leg) (matOf leg) (fun r => r.G.N.g) (fun r => r.G.N.g ^ 2)

theorem FC.mono (h : FC E ω K leg A P) (hK : K ≤ K') (hP : ∀ W r, r.Ok W E → P' W r → P W r) : FC E ω K' leg A P' := by
  refine ⟨fun W r hr p => (h.birth W r hr (hP W r hr p)).trans (Nat.mul_le_mul_right _ hK), fun W r hr p k hk => (h.run W r hr (hP W r hr p) k hk).trans (Nat.mul_le_mul_right _ hK), fun W r hr p k hk => ?_⟩
  refine (h.side W r hr (hP W r hr p) k hk).mono le_rfl (by split_ifs <;> omega) (Nat.mul_le_mul_right _ ?_) (Nat.mul_le_mul_right _ ?_)
  · split_ifs
    · exact le_rfl
    · exact Nat.mul_le_mul_right _ hK
  · split_ifs
    · exact le_rfl
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hK hK)

section
variable {p : Given → Steps Bool}

theorem choose_left (h : (p r.G).val = true) : ∀ k, r.splay (choose p A A') k = .inl (r.splay A k)
  | 0 => by
    change (do let b ← p r.G; if b then do let s ← A.birth r.G; return .inl s else do let s ← A'.birth r.G; return .inr s : Steps (A.State ⊕ A'.State)).val = _
    simp only [val_bind, h, if_true, val_pure]; rfl
  | k + 1 => by
    have ih := choose_left h k
    unfold Life.splay
    cases r.cs[k]? with
    | none => exact ih
    | some c => dsimp only; rw [ih]; rfl

theorem choose_right (h : (p r.G).val = false) : ∀ k, r.splay (choose p A A') k = .inr (r.splay A' k)
  | 0 => by
    change (do let b ← p r.G; if b then do let s ← A.birth r.G; return .inl s else do let s ← A'.birth r.G; return .inr s : Steps (A.State ⊕ A'.State)).val = _
    simp only [val_bind, h, Bool.false_eq_true, if_false, val_pure]; rfl
  | k + 1 => by
    have ih := choose_right h k
    unfold Life.splay
    cases r.cs[k]? with
    | none => exact ih
    | some c => dsimp only; rw [ih]; rfl

theorem price_left (h : (p r.G).val = true) (k : ℕ) : r.sprice (choose p A A') k = r.sprice A k := by
  unfold Life.sprice
  cases r.cs[k]? with
  | none => rfl
  | some c => dsimp only; rw [choose_left h k]; simp only [choose, cost_bind, cost_pure, Nat.add_zero]

theorem price_right (h : (p r.G).val = false) (k : ℕ) : r.sprice (choose p A A') k = r.sprice A' k := by
  unfold Life.sprice
  cases r.cs[k]? with
  | none => rfl
  | some c => dsimp only; rw [choose_right h k]; simp only [choose, cost_bind, cost_pure, Nat.add_zero]

theorem birth_left {G : Given} (h : (p G).val = true) : ((choose p A A').birth G).cost = (p G).cost + (A.birth G).cost := by
  simp only [choose, cost_bind, h, if_true, cost_pure, Nat.add_zero]
theorem birth_right {G : Given} (h : (p G).val = false) : ((choose p A A').birth G).cost = (p G).cost + (A'.birth G).cost := by
  simp only [choose, cost_bind, h, Bool.false_eq_true, if_false, cost_pure, Nat.add_zero]

/-- **One of two structures.** -/
theorem choose_ok {Q : Given → Prop} (hp : ∀ G, ((p G).val = true ↔ Q G) ∧ (p G).cost ≤ 1 + G.Z.length + G.src.length)
    (h : FC E ω K leg A fun W r => P W r ∧ Q r.G) (h' : FC E ω K leg A' fun W r => P W r ∧ ¬ Q r.G) (hK : K + 1 ≤ K') : FC E ω K' leg (choose p A A') P := by
  have h := h.mono (show K ≤ K' - 1 by omega) (P' := fun W r => P W r ∧ Q r.G) fun _ _ _ x => x
  have h' := h'.mono (show K ≤ K' - 1 by omega) (P' := fun W r => P W r ∧ ¬ Q r.G) fun _ _ _ x => x
  have e : ∀ x, K' * x = (K' - 1) * x + x := fun x => by
    obtain ⟨j, rfl⟩ : ∃ j, K' = j + 1 := ⟨K' - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  have t := h.mono (show K' - 1 ≤ K' by omega) (P' := fun W r => P W r ∧ Q r.G) fun _ _ _ x => x
  have t' := h'.mono (show K' - 1 ≤ K' by omega) (P' := fun W r => P W r ∧ ¬ Q r.G) fun _ _ _ x => x
  refine ⟨fun W r hr q => ?_, fun W r hr q k hk => ?_, fun W r hr q k hk => ?_⟩ <;> obtain ⟨p1, p2⟩ := hp r.G <;> rcases hb : (p r.G).val with _ | _
  · have n : ¬ Q r.G := fun c => by rw [p1.2 c] at hb; cases hb
    rw [birth_right hb, e]
    have := h'.birth W r hr ⟨q, n⟩; unfold massOf at *; omega
  · rw [birth_left hb, e]
    have := h.birth W r hr ⟨q, p1.1 hb⟩; unfold massOf at *; omega
  · have n : ¬ Q r.G := fun c => by rw [p1.2 c] at hb; cases hb
    simp only [price_right hb]; exact t'.run W r hr ⟨q, n⟩ k hk
  · simp only [price_left hb]; exact t.run W r hr ⟨q, p1.1 hb⟩ k hk
  · have n : ¬ Q r.G := fun c => by rw [p1.2 c] at hb; cases hb
    rw [choose_right hb]; exact t'.side W r hr ⟨q, n⟩ k hk
  · rw [choose_left hb]; exact t.side W r hr ⟨q, p1.1 hb⟩ k hk
end

/-- Without sources there is nothing to do. -/
theorem idle_ok (hω : 1 ≤ ω) (hK : 1 ≤ K) : FC E ω K true idleS fun _ r => r.G.src = [] := by
  refine ⟨fun W r _ _ => Nat.zero_le _, fun W r hr hs k _ => ?_, fun W r hr hs k hk => ?_⟩
  · rw [Finset.sum_eq_zero fun i _ => ?_]
    · exact Nat.zero_le _
    · unfold Life.sprice; split <;> rfl
  · have R := hr.right
    refine idle_good (fun i z f => ?_) (Bottom.legs_path hr.truth R.place R.srcs (R.saved_le k).2).near (by split_ifs <;> omega)
    have := (feas_full.1 f).1
    simp only [r₀Of, r₁Of, if_true, show r.G.src = [] from hs, List.length_nil, Nat.cast_zero] at this; omega

theorem no_source (leg : Bool) (G : Given) : ((noSourceT leg G).val = true ↔ leg = true ∧ G.src = []) ∧ (noSourceT leg G).cost ≤ 1 + G.Z.length + G.src.length := by
  constructor
  · simp [noSourceT]
  · simp only [noSourceT, cost_bind, cost_tick, cost_pure]; omega

theorem few_test (G : Given) : ((fewT G).val = true ↔ G.Z.length ≤ G.N.S) ∧ (fewT G).cost ≤ 1 + G.Z.length + G.src.length := by
  constructor
  · change decide (G.Z.length ≤ G.N.S) = true ↔ _; exact decide_eq_true_iff
  · simp only [fewT, cost_bind, cost_lenL, cost_pure]; omega

end RangeLIS.Short.Fixed
