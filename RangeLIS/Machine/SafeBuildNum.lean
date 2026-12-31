import RangeLIS.Machine.SafeKer
import RangeLIS.Corridor.SizeClosed

/-!
# Word-size conditions (4): the parameters that preprocessing computes

The period (`Wrap.rootPer`), the factor `Φ = Phi 149 n` (`Worst.phiS`), the fan-out (`Alg.fanout`), the share of a job that each assignment pays (`Worst.share`).
What they need, with `L` the word length:

| Function | Bound that must be at most `2 ^ (L - 1)` |
|---|---|
| `rootPer_safe` | `(n + 1)²` (only if the period is computed, `perOf_safe`) |
| `phiS_safe`, `fanout_safe` | `n + 2` and `Φ`: the squares in the search for the root are at most `Φ` (`root_room`) |
| `share_safe` | `(n + 1) (Φ + 2) + 5` |

`fanout_le`: the fan-out is at most `Φ`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps RangeLIS.Corridor C.RangeLIS C.RangeLIS.Corridor C.RangeLIS.Corridor.Alg C.RangeLIS.Corridor.Worst

variable {σ : Setting} {n : ℕ}

/-! ### Room for the root of `lg n · lg (lg n)` -/

theorem root_room (n : ℕ) : (lg n * lg (lg n) + 1) * (lg n * lg (lg n) + 1) ≤ Phi 149 n := by
  have h1 : lg n * lg (lg n) + 1 ≤ (rt n + 1) * (rt n + 1) := Nat.lt_succ_sqrt _
  have h2 : (rt n + 1) * (rt n + 1) ≤ 2 ^ (2 * rt n) := by
    rw [Nat.mul_comm 2, pow_mul, sq]
    exact Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self
  calc _ ≤ 2 ^ (2 * rt n) * 2 ^ (2 * rt n) := Nat.mul_le_mul (h1.trans h2) (h1.trans h2)
    _ = 2 ^ (4 * rt n) := by rw [← pow_add]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide))

/-- `lg n + 2`, `lg (lg n)` and their product are at most `Φ`. -/
theorem lg_room (n : ℕ) : lg n + 2 ≤ Phi 149 n ∧ lg (lg n) ≤ Phi 149 n ∧ lg n * lg (lg n) ≤ Phi 149 n := by
  have h1 := two_le_lg n
  have h2 := two_le_lg (lg n)
  have h3 := root_room n
  have h4 := Nat.mul_le_mul h1 (le_refl (lg (lg n)))
  have h5 := Nat.mul_le_mul (le_refl (lg n)) h2
  have h6 : lg n * lg (lg n) ≤ (lg n * lg (lg n) + 1) * (lg n * lg (lg n) + 1) := by nlinarith
  exact ⟨by omega, by omega, by omega⟩

theorem lg_eq (n : ℕ) : (log2S (n + 2)).val + 1 = lg n := by rw [(SqrtAlg.log2S_spec _).1]; rfl

/-! ### Powers -/

theorem pow2S_safe {k : ℕ} (h : 2 ^ k ≤ 2 ^ (σ.L - 1)) : pow2S.Safe σ k := by
  refine ⟨fun k => 2 ^ k ≤ 2 ^ (σ.L - 1), h, fun k h => ⟨?_, ?_⟩⟩
  · rintro i rfl; exact (Nat.pow_le_pow_right (by decide) (Nat.le_succ i)).trans h
  · rintro i rfl _ rfl
    rw [(Worst.pow2S_spec i).1, ← pow_succ']
    exact Setting.nat h

theorem twoS_safe {k : ℕ} (h : 2 ^ k ≤ 2 ^ (σ.L - 1)) : twoS.Safe σ k := by
  refine ⟨fun k => 2 ^ k ≤ 2 ^ (σ.L - 1), h, fun k h => ⟨?_, ?_⟩⟩
  · rintro i rfl; exact (Nat.pow_le_pow_right (by decide) (Nat.le_succ i)).trans h
  · rintro i rfl _ rfl
    rw [(Alg.W8.cost_twoS i).1, ← pow_succ']
    exact Setting.nat h

/-! ### `Φ` and the fan-out -/

theorem phiS_safe (hn : n + 2 ≤ 2 ^ (σ.L - 1)) (h : Phi 149 n ≤ 2 ^ (σ.L - 1)) : phiS.Safe σ 149 n := by
  obtain ⟨h1, h2, h3⟩ := lg_room n
  have h4 : 149 * rt n < Phi 149 n := Nat.lt_two_pow_self
  have e (x : ℕ) (hx : x = (SqrtAlg.rootS (lg n * lg (lg n))).val) : x = rt n := hx.trans (SqrtAlg.rootS_val _)
  refine ⟨Setting.nat hn, log2S_safe hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl; rw [lg_eq]; exact Setting.nat (by omega)
  · rintro _ rfl; rw [lg_eq]; exact Setting.nat (by omega)
  · rintro _ rfl; rw [lg_eq]; exact log2S_safe (by omega)
  · rintro _ rfl; rw [lg_eq]; exact Setting.nat (by omega)
  · rintro _ rfl _ rfl; rw [lg_eq, lg_eq]; exact Setting.nat (by omega)
  · rintro _ rfl _ rfl; rw [lg_eq, lg_eq]; exact Setting.nat (by omega)
  · rintro _ rfl _ rfl; rw [lg_eq, lg_eq]; exact rootS_safe ((root_room n).trans h)
  · rintro _ rfl _ rfl s hs; rw [lg_eq, lg_eq] at hs; rw [e s hs]; exact Setting.nat (by omega)
  · rintro _ rfl _ rfl s hs; rw [lg_eq, lg_eq] at hs; rw [e s hs]; exact pow2S_safe h

/-- The exponent of the fan-out. -/
theorem fan_room (n : ℕ) : 2 ^ (Nat.sqrt (lg n * lg (lg n) - 1) + 1) ≤ Phi 149 n := by
  have h1 : Nat.sqrt (lg n * lg (lg n) - 1) ≤ rt n := Nat.sqrt_le_sqrt (Nat.sub_le _ _)
  have h2 := one_le_rt n
  rw [phi_eq]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem fanout_le (n : ℕ) : (Alg.fanout n).val ≤ Phi 149 n := (Alg.fanoutStmt n).1.trans_le (fan_room n)

theorem fanout_safe (hn : n + 2 ≤ 2 ^ (σ.L - 1)) (h : Phi 149 n ≤ 2 ^ (σ.L - 1)) : fanout.Safe σ n := by
  obtain ⟨h1, h2, h3⟩ := lg_room n
  have h4 := (fan_room n).trans h
  have h5 : Nat.sqrt (lg n * lg (lg n) - 1) + 1 < 2 ^ (Nat.sqrt (lg n * lg (lg n) - 1) + 1) := Nat.lt_two_pow_self
  have e (x : ℕ) (hx : x = (SqrtAlg.rootS (lg n * lg (lg n) - 1)).val) : x = Nat.sqrt (lg n * lg (lg n) - 1) := hx.trans (SqrtAlg.rootS_val _)
  refine ⟨Setting.nat hn, log2S_safe hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl; rw [lg_eq]; exact Setting.nat (by omega)
  · rintro _ rfl; rw [lg_eq]; exact Setting.nat (by omega)
  · rintro _ rfl; rw [lg_eq]; exact log2S_safe (by omega)
  · rintro _ rfl; rw [lg_eq]; exact Setting.nat (by omega)
  · rintro _ rfl _ rfl; rw [lg_eq, lg_eq]; exact Setting.nat (by omega)
  · rintro _ rfl _ rfl; rw [lg_eq, lg_eq]; exact Setting.nat (by omega)
  · rintro _ rfl _ rfl; rw [lg_eq, lg_eq]
    exact rootS_safe ((Nat.mul_le_mul (by omega) (by omega)).trans ((root_room n).trans h))
  · rintro _ rfl _ rfl s hs; rw [lg_eq, lg_eq] at hs; rw [e s hs]; exact Setting.nat (by omega)
  · rintro _ rfl _ rfl s hs; rw [lg_eq, lg_eq] at hs; rw [e s hs]; exact twoS_safe h4

/-! ### The period and the share -/

theorem rootPer_safe (h : (n + 1) * (n + 1) ≤ 2 ^ (σ.L - 1)) : C.RangeLIS.Corridor.Wrap.rootPer.Safe σ n := by
  refine ⟨rootS_safe h, ?_⟩
  rintro _ rfl
  rw [SqrtAlg.rootS_val]
  have := Nat.sqrt_le_self n
  exact Setting.nat (by nlinarith)

/-- The square is needed only if the period is computed. -/
theorem perOf_safe {o : Option ℕ} (h : o = none → (n + 1) * (n + 1) ≤ 2 ^ (σ.L - 1)) : C.RangeLIS.Machine.perOf.Safe σ o n := fun e => rootPer_safe (h e)

theorem share_safe {E f : ℕ} (h : (n + 1) * (f + 2) + 5 ≤ 2 ^ (σ.L - 1)) : share.Safe σ n E f := by
  have h1 := Nat.div_le_self ((n + 1) * (f + 2)) E
  have h2 := Nat.le_mul_of_pos_right (n + 1) (show 0 < f + 2 by omega)
  have h3 := Nat.le_mul_of_pos_left (f + 2) (show 0 < n + 1 by omega)
  exact ⟨Setting.nat (by omega), Setting.nat (by omega), Setting.nat (by omega), Setting.nat (by omega)⟩

end RangeLIS.Machine
