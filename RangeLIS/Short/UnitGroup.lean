import RangeLIS.Short.UnitClaims
import RangeLIS.Short.LeafSide

/-!
# Short proof, units, part 25: `GroupOk` for the program of a group, from the bound of its costs

`GroupCost q`: the clauses `birth` and `run`, with a factor `ω L^(q + b)`.  **`group_ok_of`**: with it `groupOf` satisfies the contract `GroupOk`; the exponent of `ω` does not depend on `K`, and that of `K` is chosen last.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.BelowHalf.Meet (Mat Shape)

variable {E : Env} {ω ω' K K' : ℕ}

open Classical in
/-- The claims with a larger `ω`. -/
theorem ViewClaims.wider {A : GMaker} {P : Curve.Ind.Truth → Life → Prop} {B : Life → ℕ} {y : Life → ℕ → ℕ} {Dom : Given → ℤ → ℤ → Prop} {cF cR : Life → ℕ}
    (H : ViewClaims E ω K A P B y Dom cF cR) (h : ω ≤ ω') : ViewClaims E ω' K A P B y Dom cF cR where
  birth := H.birth
  run := H.run
  view W r ok p k hk := by
    refine (H.view W r ok p k hk).larger h ?_ ?_ ?_ <;> split_ifs <;> first | exact h | exact le_rfl
  first := H.first
  fresh := H.fresh
  plain := H.plain
  narrow W r ok p k hk j τ ls a c l hl := (H.narrow W r ok p k hk j τ ls a c l hl).trans (Nat.mul_le_mul_right _ h)
  size := H.size

open Classical in
theorem SideClaims.wider {A : SMaker} {P : Curve.Ind.Truth → Life → Prop} {B : Life → ℕ} {y : Life → ℕ → ℕ} {y' : Life → ℕ} {Sh : Given → Shape} {M : Curve.Ind.Truth → Given → ℕ → Mat} {cF cR : Life → ℕ}
    (H : SideClaims E ω K A P B y y' Sh M cF cR) (h : ω ≤ ω') : SideClaims E ω' K A P B y y' Sh M cF cR where
  birth := H.birth
  run := H.run
  side W r ok p k hk := by
    refine (H.side W r ok p k hk).mono h ?_ (Nat.mul_le_mul_right _ ?_) (Nat.mul_le_mul_right _ ?_) <;> split_ifs <;> first | exact h | exact le_rfl

namespace Clock

open RangeLIS.Curve.Ind (Truth)
open RangeLIS.Curve.Text (L six_le pow_mono)

/-- **What the group costs.** -/
def GroupCost (q : ℕ) : Prop := ∀ (A : Makers) (W : Truth) (E : Env) (ω K h : ℕ) (r : Life), Ready A W E ω K h r →
  r.gbirth (groupWith ruleOf A) ≤ K * ω * L E.n ^ (q + E.b) * (1 + r.G.Z.length + r.G.N.g * r.G.src.length) ∧
  ∀ k ≤ r.cs.length, ∑ i ∈ Finset.range k, r.gprice (groupWith ruleOf A) i ≤ K * ω * L E.n ^ (q + E.b) * runB r k (mass r k)

/-- The claims of the group. -/
theorem group_claims {q : ℕ} (C : GroupCost q) {A : Makers} {E : Env} {ω K K' Ω h : ℕ} (H : A.Good E ω K h) (h1 : 1 ≤ ω) (h2 : 1 ≤ K)
    (c1 : K * ω * L E.n ^ (q + E.b) ≤ K') (c2 : 2 * K * (4 * (L E.n + 1)) ≤ K') (c3 : (L E.n + 1) * (2 * ω * (2 * ω) + 2 * (2 * ω) + 3) + 2 * ω ≤ Ω) :
    GroupClaims E Ω K' h (groupWith ruleOf A) := by
  have rd : ∀ W r, r.Ok W E → (∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → Cap r.G.N.g r.G.N.S h (r.G.I.pop W D).card) → Ready A W E ω K h r := fun W r ok cap => ⟨H, ⟨h1, h2⟩, ok, cap⟩
  have c4 : 2 * K ≤ K' := le_trans (Nat.le_mul_of_pos_right _ (by omega)) c2
  have c5 : 2 * ω ≤ Ω := (Nat.le_add_left _ _).trans c3
  exact
  { birth := fun W r ok cap => ((C A W E ω K h r (rd W r ok cap)).1).trans (Nat.mul_le_mul_right _ c1)
    run := fun W r ok cap k hk => ((C A W E ω K h r (rd W r ok cap)).2 k hk).trans (Nat.mul_le_mul_right _ c1)
    view := fun W r ok cap k hk => ready_view (rd W r ok cap) hk (by rw [ok.size]; exact c3) c4
    first := fun W r ok cap j σ w => ready_first (rd W r ok cap) j σ w
    fresh := fun W r ok cap k c hc => ⟨(ready_fresh (rd W r ok cap) hc).1, fun j σ w => by
      have := (ready_fresh (rd W r ok cap) hc).2 j σ w
      split_ifs at this ⊢
      · exact ⟨this.1.1, this.2⟩
      · exact this⟩
    plain := fun W r ok cap k D v hc j hj σ w => by
      have := (ready_fresh (rd W r ok cap) hc).2 j σ w
      rw [ite_eq_left hj] at this
      exact this.1.2 rfl
    narrow := fun W r ok cap k hk j σ ls w e => ready_narrow (rd W r ok cap) hk c5 j σ ls w e
    size := fun W r ok cap k hk => ready_size (rd W r ok cap) hk (by rw [ok.size]; exact c2) }

/-- **`GroupOk`**, from the bound of the costs. -/
theorem group_ok_of {q : ℕ} (C : GroupCost q) : GroupOk groupOf := by
  intro b a₁ a₂ a₃ a₄ a₅
  obtain ⟨a, ha⟩ : ∃ a, a = a₁ + a₂ + a₃ + a₄ + a₅ := ⟨_, rfl⟩
  refine ⟨2 * a + 3, a + q + b + 3, fun n H h K K' _ hK hK' leaf cross leg bottom fixLeg fixTrans hl hi hb hf => ?_⟩
  have L6 : 6 ≤ L n := six_le n
  have pos : ∀ m, 1 ≤ L n ^ m := fun m => Nat.one_le_pow _ _ (by omega)
  have up : ∀ {x}, x ≤ a → L n ^ x ≤ L n ^ a := fun h => Nat.pow_le_pow_right (by omega) h
  have G : (⟨leaf, cross, leg, bottom, fixLeg, fixTrans⟩ : Makers).Good ⟨b, n, H⟩ (L n ^ a) K h :=
    ⟨hl.wider (up (x := a₁) (by omega)), fun h' e => ⟨(hi h' e).1.wider (up (x := a₂) (by omega)), (hi h' e).2.wider (up (x := a₃) (by omega))⟩, hb.wider (up (x := a₄) (by omega)), hf.1.wider (up (x := a₅) (by omega)), hf.2.wider (up (x := a₅) (by omega))⟩
  have cube : L n ^ 3 = L n * L n * L n := by ring
  have c36 : 36 * L n ≤ L n ^ 3 := by rw [cube]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul L6 L6)
  refine group_claims C G (pos a) hK (le_trans ?_ hK') (le_trans ?_ hK') ?_
  · rw [Nat.mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by show a + (q + b) ≤ _; omega))
  · have : L n ^ 3 ≤ L n ^ (a + q + b + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    calc 2 * K * (4 * (L n + 1)) = K * (8 * L n + 8) := by ring
      _ ≤ K * L n ^ (a + q + b + 3) := Nat.mul_le_mul_left _ (by omega)
  · show (L n + 1) * (2 * L n ^ a * (2 * L n ^ a) + 2 * (2 * L n ^ a) + 3) + 2 * L n ^ a ≤ L n ^ (2 * a + 3)
    have e : L n ^ (2 * a + 3) = L n ^ 3 * (L n ^ a * L n ^ a) := by ring
    rw [e]
    have w1 := pos a
    generalize L n ^ a = w at w1 ⊢
    have w2 : w ≤ w * w := Nat.le_mul_of_pos_left _ w1
    have x1 : 2 * w * (2 * w) + 2 * (2 * w) + 3 ≤ 11 * (w * w) := by
      have : 2 * w * (2 * w) = 4 * (w * w) := by ring
      omega
    calc _ ≤ (2 * L n) * (11 * (w * w)) + 2 * (w * w) := Nat.add_le_add (Nat.mul_le_mul (by omega) x1) (Nat.mul_le_mul_left _ w2)
      _ = (22 * L n + 2) * (w * w) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end Clock

end RangeLIS.Short
