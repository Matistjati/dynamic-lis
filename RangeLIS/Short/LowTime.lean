import RangeLIS.Short.LowMain

/-!
# Short proof, low calculations, 10: the sums

**Paper:** `lem:prices` for a low rectangle: "`≲ N S + q g² S x`" for `N` events and `q` saves; `eq:sweep`.

`LowClaims'`, `LowOk'`: the contract with `1 ≤ x` (for `x = 0` it is false; the paper has `x ≥ 1`).
`low_birth_le`, `low_run_le`: birth and all commands in the numbers of the contract.
-/

set_option autoImplicit false

namespace RangeLIS.Short.LowT

open Steps
open RangeLIS.Curve (full)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

/-- `LowClaims` for units of a size `x ≥ 1`. -/
def LowClaims' (E : Env) (ω K h : ℕ) (A : SMaker) : Prop :=
  SideClaims E ω K A (fun W r => r.G.src = [] ∧ (r.G.I.d < r.G.mid ∧ r.G.mid ≤ r.G.I.e) ∧ InUnit h W r ∧ (1 ≤ r.G.x ∧ r.G.Z.length ≤ r.G.N.S ^ 2 * r.G.x) ∧
      ∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → transAt W r.G.I D r.G.I.d r.G.I.e ≤ (5 * Curve.Sample.bins W.n * r.G.N.S * r.G.N.g * r.G.x : ℕ))
    (fun r => 1 + r.G.Z.length + r.G.N.g ^ 2 * r.G.N.S * r.G.x) (fun r _ => r.G.x) (fun _ => 0) (fun G => full G.I.d (G.mid - 1) G.mid G.I.e)
    (fun W G => transAt W G.I) (fun r => r.G.N.g) (fun r => r.G.N.g ^ 2)

/-- `LowOk` with `LowClaims'`. -/
def LowOk' (low : GMaker → SMaker → SMaker) : Prop := ∀ b, ∃ a', ∀ a a₁, ∃ κ, ∀ n H h K K', 2 ≤ n → 1 ≤ K → K * L n ^ κ ≤ K' → ∀ (A : GMaker) (D : SMaker),
  GroupClaims ⟨b, n, H⟩ (L n ^ a) K h A → LegClaims ⟨b, n, H⟩ (L n ^ a₁) K h D → LowClaims' ⟨b, n, H⟩ (L n ^ a') K' h (low A D)

variable {W : Truth} {r : Life} {E : Env} {A : GMaker} {Dv : SMaker} {K h k m b a₀ a a' a₂ : ℕ} {kit : LowKit} {Inv : Calc → Truth → ℕ → (ℕ → GView) → (ℕ → ℕ → Prop) → kit.St → Prop}

/-- The numbers of one sweep, `G = g² S x`. -/
theorem sweep_nums {t g S x M V c ω K q : ℕ} (ht : t ≤ g) (g1 : 1 ≤ g) (S1 : 1 ≤ S) (x1 : 1 ≤ x) (M1 : 1 ≤ M) (K1 : 1 ≤ K) (hV : V ≤ 5 * M * S * g * x) (hq : q ≤ 2 * (S * x)) : g ≤ g ^ 2 * S * x ∧
    c * (K * (t + q) + (1 + t) * (1 + V)) + ω * (1 + V) ≤ (15 * c * M + 6 * ω * M) * (K * (g ^ 2 * S * x)) := by
  obtain ⟨G, hG⟩ : ∃ G, G = g ^ 2 * S * x := ⟨_, rfl⟩
  have e0 : G = g * (g * (S * x)) := by rw [hG]; ring
  have y1 : 1 ≤ S * x := Nat.mul_pos S1 x1
  have y2 : S * x ≤ g * (S * x) := Nat.le_mul_of_pos_left _ g1
  have y3 : g * (S * x) ≤ G := by rw [e0]; exact Nat.le_mul_of_pos_left _ g1
  have g2 : g ≤ G := le_trans (Nat.le_mul_of_pos_right _ y1) y3
  have v1 : 1 + V ≤ 6 * M * (g * (S * x)) := by
    have : 1 ≤ M * (g * (S * x)) := Nat.mul_pos M1 (y1.trans y2)
    calc 1 + V ≤ M * (g * (S * x)) + 5 * M * S * g * x := Nat.add_le_add this hV
      _ = _ := by ring
  have G1 : 1 ≤ G := by omega
  have k1 : G ≤ K * G := Nat.le_mul_of_pos_left _ K1
  have v2 : (1 + t) * (1 + V) ≤ 12 * M * (K * G) := by
    calc _ ≤ (2 * g) * (6 * M * (g * (S * x))) := Nat.mul_le_mul (by omega) v1
      _ = 12 * M * G := by rw [e0]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ k1
  have v3 : 1 + V ≤ 6 * M * (K * G) := v1.trans (Nat.mul_le_mul_left _ (y3.trans k1))
  have v4 : K * (t + q) ≤ 3 * M * (K * G) := by
    calc _ ≤ K * (3 * G) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * 1 * (K * G) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ M1)
  rw [← hG]
  refine ⟨g2, ?_⟩
  calc _ ≤ c * (3 * M * (K * G) + 12 * M * (K * G)) + ω * (6 * M * (K * G)) := by gcongr
    _ = _ := by ring

section
variable (Y : LowCtx kit Inv b a₀ a a' W r E A Dv K h) (x1 : 1 ≤ r.G.x)
include Y x1

/-- Few events in a lifetime. -/
theorem events_few (hk : k ≤ r.cs.length) : r.events k ≤ r.G.N.S * r.G.x := by
  have R := Y.room.ok.right
  rw [events_own R hk]
  obtain ⟨d1, d2⟩ := Clock.date_now R hk
  exact ((own_mono W r.G.I d1 d2).trans Y.room.unit.1).trans (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))

theorem sweep_le (hk : k ≤ r.cs.length) : sweepPay W r K a' a₂ k ≤ (15 * L W.n ^ a' * Curve.Sample.bins W.n + 6 * L W.n ^ a₂ * Curve.Sample.bins W.n) * (K * (r.G.N.g ^ 2 * r.G.N.S * r.G.x)) := by
  obtain ⟨g1, g2, -⟩ := Y.room.sizes
  have S1 : 1 ≤ r.G.N.S := by omega
  have ev := events_few Y x1 hk
  refine (sweep_nums Y.X.H.few (by show 1 ≤ r.G.N.g; omega) S1 x1 (Curve.Sample.bins_pos _) Y.X.K1 (Nat.min_le_left _ _) ?_).2
  refine Nat.div_le_of_le_mul ?_
  have h1 : r.G.N.S * r.G.x ≤ r.G.N.S ^ 2 * r.G.x := Nat.mul_le_mul_right _ (by nlinarith)
  calc _ ≤ r.G.N.S ^ 2 * r.G.x + r.G.N.S ^ 2 * r.G.x := Nat.add_le_add Y.small (ev.trans h1)
    _ = _ := by ring

theorem low_birth_le : (lowBirth kit A Dv r.G).cost ≤ (37 + 4 * L W.n ^ a + 15 * L W.n ^ a' * Curve.Sample.bins W.n) * (K * (1 + r.G.Z.length + r.G.N.g ^ 2 * r.G.N.S * r.G.x)) := by
  have B := (low_born (a₂ := 0) Y).2
  obtain ⟨g1, g2, -⟩ := Y.room.sizes
  have S1 : 1 ≤ r.G.N.S := by omega
  have few : (lowCut W r).1.t ≤ r.G.N.g := Y.X.H.few
  obtain ⟨n1, n2⟩ := sweep_nums (c := L W.n ^ a') (ω := 0) (q := r.G.Z.length / r.G.N.S) (V := lowV W r) few (by omega) S1 x1 (Curve.Sample.bins_pos W.n) Y.X.K1 (Nat.min_le_left _ _) (by
    refine Nat.div_le_of_le_mul ?_
    have := Y.small
    calc _ ≤ r.G.N.S ^ 2 * r.G.x := this
      _ ≤ 2 * (r.G.N.S ^ 2 * r.G.x) := by omega
      _ = _ := by ring)
  obtain ⟨G, hG⟩ : ∃ G, G = r.G.N.g ^ 2 * r.G.N.S * r.G.x := ⟨_, rfl⟩
  rw [← hG] at n1 n2 ⊢
  simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at n2
  obtain ⟨X, hX⟩ : ∃ X, X = K * (1 + r.G.Z.length + G) := ⟨_, rfl⟩
  have K1 := Y.X.K1
  have x0 : 1 + r.G.Z.length + G ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_left _ K1
  have x2 : (10 + 4 * L W.n ^ a) * (K * (1 + r.G.Z.length + r.G.N.g)) ≤ (10 + 4 * L W.n ^ a) * X := by rw [hX]; gcongr
  have x3 : K * (1 + r.G.Z.length + r.G.N.g * 2) ≤ 2 * X := by
    rw [hX, show 2 * (K * (1 + r.G.Z.length + G)) = K * (2 * (1 + r.G.Z.length + G)) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have x4 : 15 * L W.n ^ a' * Curve.Sample.bins W.n * (K * G) ≤ 15 * L W.n ^ a' * Curve.Sample.bins W.n * X := by rw [hX]; gcongr; omega
  rw [← hX]
  have e : (37 + 4 * L W.n ^ a + 15 * L W.n ^ a' * Curve.Sample.bins W.n) * X = 27 * X + (10 + 4 * L W.n ^ a) * X + 15 * L W.n ^ a' * Curve.Sample.bins W.n * X := by ring
  rw [e]
  omega
end

end RangeLIS.Short.LowT
