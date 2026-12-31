import RangeLIS.Short.SweepRunDefs

/-!
# Short proof: line 2 of the sweep

**Paper:** `lem:sweep`: "The profile of `x₁` grows by `0` or `1`, at most `V'` times … So its places are found with `≲ 1 + V'` reads"; here for the divider profile, read from the divider to lower starts.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Low (Ver Block Stair divider Divider)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open DynLIS.CubeOuter (Price lg)
open Pass (Term)

variable {b : ℕ} {W : Truth} {I J : Place} {u D ω κ cφ cρ : ℕ} {fin : Prop} {V : GView} {src : List PaperText.Below.Pt} {i₀ : ℤ}

/-! ### Line 2 -/

/-- **Line 2**: the inputs `ω_i(x) = min(0, dv(i) - dv(x))` as a family: no rise, and the drops of `dv`. -/
theorem drops_of {d μ e : ℤ} (hμ : d < μ ∧ μ ≤ e) {q : ℤ → ℤ} (hq : Divider q) (q0 : q μ = 0) {dv : ℤ → Steps ℤ} {ω n V : ℕ} (hdv : ∀ x, d ≤ x → x ≤ μ → (dv x).val = q x ∧ (dv x).cost ≤ ω) (hn : μ - d ≤ n) (hV : q d ≤ V) :
    (dropsOfT d μ dv).val.Is d μ d e (fun i => q i ≠ q (i - 1)) (PaperText.Below.art q) ∧ (dropsOfT d μ dv).cost ≤ (V + 1) * (lg n * (ω + 1) + 4) := by
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := Low.climb_spec (e := μ - d) (g := fun y => dv (μ - y)) (G := fun y => q (μ - y)) (c := ω) (n := n) (μ - d).toNat 0 0 (by omega) (by omega) (by omega)
    (fun x h1 h2 => hdv _ (by omega) (by omega)) (fun x h1 h2 => by
      have := hq.unit (μ - (x + 1)); have := hq.anti (μ - (x + 1)) (μ - x) (by omega)
      rw [show μ - (x + 1) + 1 = μ - x by ring] at *
      constructor <;> omega) (by simpa using q0)
  set R := Low.climbT (μ - d) (fun y => dv (μ - y)) (μ - d).toNat 0 0 with eR
  have hS : (⟨0, R.val, []⟩ : Stair).Is 0 0 0 (μ - d) (fun _ => False) fun _ y => q (μ - y) :=
    { rises := ⟨c1, c2⟩, drops := ⟨by simp, by simp⟩, names := fun i => by simp, val := fun i x _ _ x1 x2 => by
        rw [c3 x x1 x2]; simp [Stair.val] }
  obtain ⟨e1, e2⟩ := Low.turned_entry_spec hq hμ.1 hμ.2 hS fun x _ _ => by simp
  have few : R.val.length ≤ V := by
    have := c3 (μ - d) (by omega) le_rfl
    rw [List.countP_eq_length.2 fun y hy => by simpa using (c2 y hy).2] at this
    rw [show μ - (μ - d) = d by ring] at this; omega
  have ec : (dropsOfT d μ dv).cost = R.cost + (Low.entryT μ ⟨0, R.val, []⟩).cost := rfl
  refine ⟨e1, ?_⟩
  rw [ec, e2]
  dsimp only
  have := Nat.mul_le_mul_right (lg n * (ω + 1) + 3) (show R.val.length + 1 ≤ V + 1 by omega)
  have e3 : (V + 1) * (lg n * (ω + 1) + 4) = (V + 1) * (lg n * (ω + 1) + 3) + (V + 1) := by ring
  rw [e3]; omega

end RangeLIS.Short
