import RangeLIS.Short.FixedMain

/-!
# lem:fixed, the last part: the statement of the contract

**`fixed_ok : FixedOk fixLeg fixTrans`**.  A place has at most `n ≤ g^H` points (eq:sizes), so `H` levels are enough.  `thm_calc` is used as a statement.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L pow_mono six_le)

variable {leg : Bool} {E : Env} {ω K : ℕ} {r : Life} {V : Solvers}

theorem fixed_play : ∀ k, r.splay (fixed V leg) k = ⟨r.G.N.h, r.splay (fixS V r.G.N.h leg) k⟩
  | 0 => rfl
  | k + 1 => by
    have ih := fixed_play k
    unfold Life.splay
    cases r.cs[k]? with
    | none => exact ih
    | some c => dsimp only; rw [ih]; rfl

theorem fixed_price (k : ℕ) : r.sprice (fixed V leg) k = r.sprice (fixS V r.G.N.h leg) k := by
  unfold Life.sprice
  cases r.cs[k]? with
  | none => rfl
  | some c => dsimp only; rw [fixed_play k]; simp only [fixed, cost_bind, cost_pure, Nat.add_zero]

theorem fixed_all (H : FC E ω K leg (fixS V E.H leg) (Lv E.H leg)) : FC E ω K leg (fixed V leg) fun _ r => Once r ∧ (leg = false → r.G.src = []) := by
  have lv : ∀ W r, r.Ok W E → (Once r ∧ (leg = false → r.G.src = [])) → r.G.N.h = E.H ∧ Lv E.H leg W r := fun W r hr p => by
    refine ⟨hr.nums.1, p.1, p.2, ?_⟩
    have x := pts_le hr.truth hr.right.place r.G.I.D₀
    rw [← hr.right.list, hr.size] at x
    exact x.trans ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans hr.nums.2.deep)
  refine ⟨fun W r hr p => ?_, fun W r hr p k hk => ?_, fun W r hr p k hk => ?_⟩
  · obtain ⟨e, l⟩ := lv W r hr p
    have x := H.birth W r hr l
    rw [← e] at x
    simpa only [fixed, cost_bind, cost_pure, Nat.add_zero] using x
  · obtain ⟨e, l⟩ := lv W r hr p
    have x := H.run W r hr l k hk
    rw [← e] at x
    simpa only [fixed_price] using x
  · obtain ⟨e, l⟩ := lv W r hr p
    have x := H.side W r hr l k hk
    rw [← e] at x
    rw [fixed_play]
    exact x

/-- **lem:fixed.** -/
theorem fixed_ok : FixedOk fixLeg fixTrans := fun b => by
  obtain ⟨a, κ, h⟩ := levels b
  refine ⟨a, κ, fun n H K hn hK => ⟨?_, ?_⟩⟩
  · exact ((fixed_all (E := ⟨b, n, H⟩) (h n H hn H true)).mono hK (P' := fun _ r => Once r) fun _ _ _ o => ⟨o, fun q => by cases q⟩)
  · have x := (fixed_all (E := ⟨b, n, H⟩) (h n H hn H false)).mono hK (P' := fun _ r => Once r ∧ r.G.src = []) fun _ _ _ o => ⟨o.1, fun _ => o.2⟩
    have m : ∀ r : Life, r.G.src = [] → massOf r = 1 + r.G.Z.length := fun r e => by unfold massOf; rw [e]; rfl
    exact ⟨fun W r hr p => by rw [← m r p.2]; exact x.birth W r hr p, fun W r hr p k hk => by rw [← m r p.2]; exact x.run W r hr p k hk, x.side⟩

end RangeLIS.Short.Fixed
