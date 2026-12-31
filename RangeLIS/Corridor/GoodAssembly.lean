module

public import RangeLIS.Corridor.CostAssembly
public import RangeLIS.Corridor.Val

/-!
# Deterministic range-LIS by corridors: the snapshot structure is exact and costs `(n + 1) Φ` and `(1 + e) Φ` (last assembly)

`Φ = Phi 149 n = 2 ^ (149 ⌊√(lg n · lg (lg n))⌋)`. The cost parts are hypotheses here; `Good.lean` puts their proofs in.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

open Steps

theorem unit_le_fS {D : ℕ} (W j : ℕ) (hD : 12 ≤ D) : D ^ 2 * W ≤ fS D W (j + 1) := by
  have h : 8 * W * 2 ≤ fS D W j + 8 * W * aS (j + 1) := (Nat.mul_le_mul_left _ (two_le_aS _)).trans (Nat.le_add_left _ _)
  calc D ^ 2 * W ≤ 12 * D ^ 2 * (8 * W * 2) := by nlinarith [Nat.zero_le (D ^ 2 * W)]
    _ ≤ _ := Nat.mul_le_mul_left _ h

/-- The sum for preprocessing: a pass, the fan-out, the tree. `s`: one read; `V = D ^ 2 * (U * K)`; `F = fS (J + 1)`. -/
theorem build_arith {n s V F P l f b : ℕ} (hl : l ≤ n + 1) (hf : f ≤ s * (n + 1)) (hb : b ≤ (n + 1) * V) (hs : 2 + s ≤ V) (hV : V ≤ F)
    (hP : 2 * F ≤ P) : 1 + (l + (f + b)) ≤ (n + 1) * P := by
  have h1 : (n + 1) * (2 + s) ≤ (n + 1) * F := Nat.mul_le_mul_left _ (hs.trans hV)
  have h2 : (n + 1) * V ≤ (n + 1) * F := Nat.mul_le_mul_left _ hV
  have h3 : (n + 1) * (2 * F) ≤ (n + 1) * P := Nat.mul_le_mul_left _ hP
  have e1 : (n + 1) * (2 + s) = 2 * (n + 1) + s * (n + 1) := by ring
  have e2 : (n + 1) * (2 * F) = (n + 1) * F + (n + 1) * F := by ring
  omega

theorem sig_le_unit {n D K : ℕ} (hD : 12 ≤ D) (hK : 1 ≤ K) : 2 + sig n ≤ D ^ 2 * (unitU n D * K) := by
  have h1 : 1 ≤ sig n := Nat.mul_pos (by decide) (Nat.pow_pos (by have := two_le_lg n; omega))
  have h2 : 1 ≤ D ^ 2 := Nat.pow_pos (by omega)
  unfold unitU
  generalize sig n = s at h1 ⊢
  generalize D ^ 2 = E at h2 ⊢
  have h3 : 4 * s ≤ 4 * E * s := by nlinarith
  have h4 : 4 * E * s ≤ 4 * E * s * K := Nat.le_mul_of_pos_right _ hK
  have h5 : 4 * E * s * K ≤ E * (4 * E * s * K) := Nat.le_mul_of_pos_left _ h2
  omega

theorem goodStmt_of (hR : RootPathsStmt) (hA : AskCostStmt) (hB : BuildCostStmt) (hH : HeightStmt) (hF : FanoutStmt) :
    corridor.Good (Phi 149) := by
  intro a
  obtain ⟨n, hn⟩ : ∃ n, n = a.length := ⟨_, rfl⟩
  obtain ⟨f1, f2⟩ := hF n
  obtain ⟨K, hK⟩ : ∃ K, K = (fanout n).val := ⟨_, rfl⟩
  have hK' : K = 2 ^ (Nat.sqrt (lg n * lg (lg n) - 1) + 1) := hK.trans f1
  have hK2 : 2 ≤ K := by rw [hK', pow_succ]; have := Nat.one_le_two_pow (n := Nat.sqrt (lg n * lg (lg n) - 1)); omega
  have hj := hH K a hK2
  rw [← hn] at hj
  obtain ⟨hp, h2, h3⟩ := fits (n := n) (K := K) (D := 6 * lg n) hK' rfl hj (2 * n)
  have hr := rate (n := n) (K := K) (D := 6 * lg n) hK' rfl hj
  have hs : (corridor.build a).val = (buildK K a).val := by rw [hK, hn]; simp only [corridor, Alg.build, val_bind, val_lenL]
  refine ⟨?_, fun ch h h' l r => ⟨corridor_exact a ch h h' l r, ?_⟩⟩
  · have hb := hB K a (6 * lg n) hK2 (hn ▸ hp) h2
    have hc : (corridor.build a).cost = 1 + ((lenL a).cost + ((fanout n).cost + (buildK K a).cost)) := by
      rw [hK, hn]; simp only [corridor, Alg.build, cost_bind, cost_tick, val_lenL, val_bind, val_tick]
    have hu := unit_le_fS (unitU n (6 * lg n) * K) (buildK K a).val.j hp.D12
    have hl : (lenL a).cost ≤ n + 1 := by rw [hn, cost_lenL]
    rw [← hn] at hb ⊢
    rw [hc]
    refine build_arith hl f2 (hb.trans_eq ?_) (sig_le_unit hp.D12 hp.K1) hu hr
    ring
  · have hq : 2 * (4 * aC (buildK K a).val.j + 8) * (2 * n) ≤ 2 ^ (6 * lg n - 2) := by
      refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 ?_)) h3
      cases (buildK K a).val.j with
      | zero => simp [aC, aS]
      | succ j => simp only [aC, aS]; omega
    have hc := hA K a ch (6 * lg n) hK2 h h' (hn ▸ hp) h2 (hn ▸ hR n K (2 * n) (6 * lg n) hp _ hq) l r
    rw [hs]
    change (ask (buildK K a).val ch l r).cost ≤ _
    rw [← hn] at hc ⊢
    exact hc.trans (Nat.mul_le_mul_left _ hr)

end RangeLIS.Corridor.Alg
