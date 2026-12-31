import RangeLIS.Short.LowTime

/-!
# Short proof, low calculations, 11: all commands

**`low_run_le`**: "`≲ N S + q g² S x`".
-/

set_option autoImplicit false

namespace RangeLIS.Short.LowT

open Steps
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

variable {W : Truth} {r : Life} {E : Env} {A : GMaker} {Dv : SMaker} {K h k m b a₀ a a' a₂ : ℕ} {kit : LowKit} {Inv : Calc → Truth → ℕ → (ℕ → GView) → (ℕ → ℕ → Prop) → kit.St → Prop}

theorem pos_mono (r : Life) (k : ℕ) : pos r k ≤ pos r (k + 1) := by
  cases hc : r.cs[k]? with
  | none =>
    have : r.cs.take (k + 1) = r.cs.take k := by rw [List.take_add_one, hc]; simp
    unfold pos; rw [this]
  | some c => unfold pos; rw [ahead_succ hc, List.length_append]; omega

theorem sum_blocks (r : Life) (φ : ℕ → ℕ) : ∀ k, ∑ i ∈ Finset.range k, ∑ m ∈ Finset.Ico (pos r i) (pos r (i + 1)), φ m = ∑ m ∈ Finset.range (pos r k), φ m
  | 0 => rfl
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_blocks r φ k, Finset.range_eq_Ico, Finset.sum_Ico_consecutive _ (Nat.zero_le _) (pos_mono r k), ← Finset.range_eq_Ico]

open Classical in
theorem sum_saves (r : Life) (s : ℕ → ℕ) (B : ℕ) : ∀ k ≤ r.cs.length, (∀ i < k, s (i + 1) ≤ B) → ∑ i ∈ Finset.range k, (if r.fin (i + 1) then s (i + 1) else 0) ≤ r.finishes k * B
  | 0, _, _ => by simp
  | k + 1, hk, h => by
    obtain ⟨c, hc⟩ : ∃ c, r.cs[k]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have ih := sum_saves r s B k (by omega) fun i hi => h i (by omega)
    rw [Finset.sum_range_succ, Clock.finishes_succ hc]
    have fs := Clock.fin_succ hc
    obtain ⟨D, c⟩ := c
    cases c with
    | event v => rw [if_neg fun f => by cases fs.1 f]; exact ih
    | renew => rw [if_neg fun f => by cases fs.1 f]; exact ih
    | finish =>
      rw [if_pos (fs.2 rfl)]
      show _ ≤ (r.finishes k + 1) * B
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add ih (h k (by omega))

section
variable (Y : LowCtx kit Inv b a₀ a a' W r E A Dv K h) (x1 : 1 ≤ r.G.x) (hk : k ≤ r.cs.length)
include Y x1 hk

/-- The parts have the size `2 x`. -/
theorem mass_le {z e : ℕ} (hz : z ≤ r.G.Z.length) (he : e ≤ r.events k) : (z + e) / r.G.N.S ^ 2 ≤ 2 * r.G.x := by
  have S1 : 1 ≤ r.G.N.S := by have := Y.room.sizes; omega
  have ev := events_few Y x1 hk
  refine Nat.div_le_of_le_mul ?_
  have h1 : r.G.N.S * r.G.x ≤ r.G.N.S ^ 2 * r.G.x := Nat.mul_le_mul_right _ (by nlinarith)
  calc _ ≤ r.G.N.S ^ 2 * r.G.x + r.G.N.S ^ 2 * r.G.x := Nat.add_le_add (hz.trans Y.small) (he.trans (ev.trans h1))
    _ = _ := by ring

/-- What the parts cost. -/
theorem parts_total : ∑ m ∈ Finset.range (pos r k), partPay A Dv W r a a' m ≤ (3 + 3 * stepQ W.n a a') * (K * runB r k r.G.x) := by
  have R := Y.room.ok.right
  obtain ⟨g16, gS, -⟩ := Y.room.sizes
  obtain ⟨-, -, -, d4, d5⟩ := early_dates R hk
  have P := pos_le r k
  have K1 := Y.X.K1
  obtain ⟨B, hB⟩ : ∃ B, B = runB r k r.G.x := ⟨_, rfl⟩
  have two : ∀ X, X ≤ 2 * r.G.x → runB (early r) (pos r k) X ≤ 2 * B := fun X hX => by
    rw [hB]; unfold runB; rw [d4, d5]
    show r.events k * r.G.N.S + r.finishes k * (r.G.N.g ^ 2 * r.G.N.S * X) ≤ _
    have : r.finishes k * (r.G.N.g ^ 2 * r.G.N.S * X) ≤ r.finishes k * (r.G.N.g ^ 2 * r.G.N.S * (2 * r.G.x)) := by gcongr
    have e : r.finishes k * (r.G.N.g ^ 2 * r.G.N.S * (2 * r.G.x)) = 2 * (r.finishes k * (r.G.N.g ^ 2 * r.G.N.S * r.G.x)) := by ring
    omega
  have NB : r.events k * r.G.N.S ≤ B := by rw [hB]; exact Nat.le_add_right _ _
  have p5 : pos r k ≤ 5 * r.events k := by have := cmds_few (early_right R) P; rwa [d4] at this
  have kb : B ≤ K * B := Nat.le_mul_of_pos_left _ K1
  have few : (lowCut W r).1.t ≤ r.G.N.g := Y.X.H.few
  have pB : (lowCut W r).1.t * pos r k ≤ B := by
    calc _ ≤ r.G.N.g * (5 * r.events k) := Nat.mul_le_mul few p5
      _ = r.events k * (5 * r.G.N.g) := by ring
      _ ≤ r.events k * r.G.N.S := Nat.mul_le_mul_left _ (by omega)
      _ ≤ B := NB
  have pB' : pos r k ≤ B := by
    calc _ ≤ r.events k * 5 := by omega
      _ ≤ r.events k * r.G.N.S := Nat.mul_le_mul_left _ (by omega)
      _ ≤ B := NB
  have T1 := fan_total (r := early r) Y.X.A Y.X.R Y.X.H Y.X.I P
  have M1 : mass (early r) (pos r k) ≤ 2 * r.G.x := by unfold mass; rw [d4]; exact mass_le Y x1 hk le_rfl le_rfl
  have T1 := T1.trans (Nat.add_le_add pB (Nat.mul_le_mul_left K (two _ M1)))
  have T2 := part_run (r := early r) Y.legs (div_sits (early_room Y.room)) P (X := 2 * r.G.x) (by
    show ((divG r.G).Z.length + _) / r.G.N.S ^ 2 ≤ _
    refine mass_le Y x1 hk (div_len r.G) ?_
    rw [← d4]
    unfold Life.events
    show (List.take _ (partCs W (early r) (divG r.G) (pos r k))).countP _ ≤ _
    exact ((List.take_sublist _ _).countP_le).trans (cross_thin_ev _ _ _))
  have T2 := T2.trans (Nat.add_le_add pB' (Nat.mul_le_mul_left K (two _ le_rfl)))
  rw [← hB]
  unfold partPay
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : B + K * (2 * B) ≤ 3 * (K * B) := by have : K * (2 * B) = 2 * (K * B) := by ring
                                                omega
  have T3 := Nat.mul_le_mul_left (stepQ W.n a a') (T1.trans h1)
  have T4 := T2.trans h1
  have e : (3 + 3 * stepQ W.n a a') * (K * B) = 3 * (K * B) + stepQ W.n a a' * (3 * (K * B)) := by ring
  rw [e]
  first | exact Nat.add_le_add T4 T3 | exact (Nat.add_comm _ _).trans_le (Nat.add_le_add T4 T3)

variable (hov : OverOk a₂) (V : Solvers)
include hov

theorem low_run_le : ∑ i ∈ Finset.range k, r.sprice (lowWith V kit A Dv) i ≤ (5 + 3 * stepQ W.n a a' + (15 * L W.n ^ a' * Curve.Sample.bins W.n + 6 * L W.n ^ a₂ * Curve.Sample.bins W.n)) * (K * runB r k r.G.x) := by
  classical
  have R := Y.room.ok.right
  obtain ⟨g16, gS, -⟩ := Y.room.sizes
  have K1 := Y.X.K1
  have few : (lowCut W r).1.t ≤ r.G.N.g := Y.X.H.few
  obtain ⟨c, hc⟩ : ∃ c, c = 15 * L W.n ^ a' * Curve.Sample.bins W.n + 6 * L W.n ^ a₂ * Curve.Sample.bins W.n := ⟨_, rfl⟩
  have s0 : ∑ i ∈ Finset.range k, r.sprice (lowWith V kit A Dv) i ≤ ∑ i ∈ Finset.range k, lowB A Dv W r K a a' a₂ i := Finset.sum_le_sum fun i hi => low_price Y hov V (by have := Finset.mem_range.1 hi; omega)
  refine s0.trans ?_
  unfold lowB
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, sum_blocks r (partPay A Dv W r a a')]
  have T := parts_total Y x1 hk
  have S := sum_saves r (sweepPay W r K a' a₂) (c * (K * (r.G.N.g ^ 2 * r.G.N.S * r.G.x))) k hk fun i hi => by rw [hc]; exact sweep_le Y x1 (by omega)
  have k5 := cmds_few R hk
  obtain ⟨B, hB⟩ : ∃ B, B = runB r k r.G.x := ⟨_, rfl⟩
  have NB : r.events k * r.G.N.S ≤ B := by rw [hB]; exact Nat.le_add_right _ _
  have kb : B ≤ K * B := Nat.le_mul_of_pos_left _ K1
  have a1 : k * (4 * (lowCut W r).1.t + 10) ≤ 2 * (K * B) := by
    calc _ ≤ (5 * r.events k) * (5 * r.G.N.g) := Nat.mul_le_mul k5 (by omega)
      _ = r.events k * (25 * r.G.N.g) := by ring
      _ ≤ r.events k * (2 * r.G.N.S) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (r.events k * r.G.N.S) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (NB.trans kb)
  have a2 : r.finishes k * (c * (K * (r.G.N.g ^ 2 * r.G.N.S * r.G.x))) ≤ c * (K * B) := by
    calc _ = c * (K * (r.finishes k * (r.G.N.g ^ 2 * r.G.N.S * r.G.x))) := by ring
      _ ≤ _ := by rw [hB]; unfold runB; gcongr; exact Nat.le_add_left _ _
  rw [← hB] at T ⊢
  rw [← hc]
  have e : (5 + 3 * stepQ W.n a a' + c) * (K * B) = 3 * (K * B) + 2 * (K * B) + (3 * stepQ W.n a a') * (K * B) + c * (K * B) := by ring
  have e' : (3 + 3 * stepQ W.n a a') * (K * B) = 3 * (K * B) + (3 * stepQ W.n a a') * (K * B) := by ring
  rw [e]
  rw [e'] at T
  omega
end

end RangeLIS.Short.LowT
