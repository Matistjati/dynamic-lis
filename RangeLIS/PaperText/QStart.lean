import RangeLIS.PaperText.QAccount

/-!
# Preprocessing of the frame, and the limits on every tape

* `rootS_spec`: the integer root by bisection.
* `startQ_val`, `startQ_le`: what preprocessing makes and what it costs, for any epochs `O`, on every tape.
* **`indexQ_cheap`**: for any epochs `O`, right or wrong: an event costs at most `3 u S + 4` on average, with the credit as potential, and a query at most `u (R⁴ + √(n/S)) + 2`, for `u = K lg^e n`.
* `start_bound`, `space_bound`, `phase_bound`, `query_bound`: the constants of the final bounds.
-/

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps
open RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Frame (Env EpochOps Frame renewS pushF askF powS_spec copy_spec size_lg push_cheap ask_cheap)
open RangeLIS.BelowHalf.Guard (stopS stopS_le)
open RangeLIS.BelowHalf.Odds (drawS numDraws wordBits)
open RangeLIS.BelowHalf.Account (two_le_lg small draws_bound bigC)
open RangeLIS.PivotAlg (lg)

theorem rootS_spec (m : ℕ) : ∀ f b r : ℕ, (∀ g, f = g + 1 → b = 2 ^ g) → r * r ≤ m → m < (r + 2 ^ f) * (r + 2 ^ f) → (rootS f b r m).val = Nat.sqrt m ∧ (rootS f b r m).cost = f + 1
  | 0, b, r, _, h1, h2 => ⟨Nat.eq_sqrt.2 ⟨h1, h2⟩, rfl⟩
  | f + 1, b, r, hb, h1, h2 => by
    have e := hb f rfl
    subst e
    have half : ∀ g, f = g + 1 → 2 ^ f / 2 = 2 ^ g := fun g hg => by rw [hg, pow_succ]; exact Nat.mul_div_cancel _ (by norm_num)
    have two : 2 ^ (f + 1) = 2 ^ f + 2 ^ f := by ring
    simp only [rootS, val_bind, cost_bind, cost_tick, val_ite, cost_ite]
    split_ifs with h
    · obtain ⟨a, b⟩ := rootS_spec m f (2 ^ f / 2) (r + 2 ^ f) half h (by rw [two, ← Nat.add_assoc] at h2; exact h2)
      exact ⟨a, by omega⟩
    · obtain ⟨a, b⟩ := rootS_spec m f (2 ^ f / 2) r half h1 (not_le.1 h)
      exact ⟨a, by omega⟩

/-- The root that preprocessing needs. -/
theorem root_start (n S : ℕ) : (rootS (lg n + 1) (2 ^ lg n) 0 (n / S)).val = Nat.sqrt (n / S) ∧ (rootS (lg n + 1) (2 ^ lg n) 0 (n / S)).cost = lg n + 2 := by
  have h : n + 2 < 2 ^ lg n := Nat.lt_pow_succ_log_self (by norm_num) _
  refine rootS_spec _ _ _ _ (fun g hg => by rw [Nat.succ.inj hg]) (Nat.zero_le _) ?_
  have a : n / S ≤ n := Nat.div_le_self _ _
  have b : 2 ^ (lg n + 1) = 2 * 2 ^ lg n := by ring
  have c : 1 ≤ 2 ^ (lg n + 1) := Nat.one_le_two_pow
  calc n / S < 2 ^ (lg n + 1) := by omega
    _ ≤ 2 ^ (lg n + 1) * 2 ^ (lg n + 1) := Nat.le_mul_of_pos_left _ c
    _ = _ := by rw [Nat.zero_add]

variable (O : EpochOps)

/-- **What preprocessing makes.** -/
theorem startQ_val (K e a c S : ℕ) (bits : List Bool) (n : ℕ) (own : Array (Option ℕ)) :
    let env := envQ n S (2 * own.size) (drawS a c n bits).val
    (startQ O K e a c S bits n own).val = ⟨env, capU K e n S, capA K e n S, own, 0, 0, (stopS (K * lg n ^ e * (S * sizeE n S)) (renewS O env own)).val⟩ := by
  simp only [startQ, val_bind, val_pure, (SqrtIndel.digitsS_spec _).1, size_lg, (powS_spec _ _).1, (copy_spec own).1, (root_start n S).1]
  rfl

/-- **Preprocessing on every tape.** -/
theorem startQ_le (K e a c S : ℕ) (bits : List Bool) (n : ℕ) (own : Array (Option ℕ)) :
    (startQ O K e a c S bits n own).cost ≤ K * lg n ^ e * (S * sizeE n S) + (numDraws a c n * (wordBits n + 2) + wordBits n) + 3 * lg n + 2 * own.size + e + 20 := by
  have h1 := Odds.drawS_cost a c n bits
  have h2 := (root_start n S).2
  have h3 := (copy_spec own).2
  have h4 := stopS_le (K * lg n ^ e * (S * sizeE n S)) (renewS O (envQ n S (2 * own.size) (drawS a c n bits).val) own)
  simp only [startQ, cost_bind, cost_tick, cost_pure, (SqrtIndel.digitsS_spec _).1, (SqrtIndel.digitsS_spec _).2, size_lg, (powS_spec _ _).1, (powS_spec _ _).2, (copy_spec own).1]
  change _ + (_ + (_ + (_ + (_ + (_ + (_ + (_ + ((stopS (K * lg n ^ e * (S * sizeE n S)) (renewS O (envQ n S (2 * own.size) (drawS a c n bits).val) own)).cost + 0)))))))) ≤ _
  omega

/-- **The index is cheap on every tape.** -/
theorem indexQ_cheap (K e a c S : ℕ) (bits : List Bool) (n : ℕ) : (indexQ O K e a c S).Cheap bits n (3 * capU K e n S + 4) (capA K e n S + 2)
    (fun _ F => Frame.U F = capU K e n S ∧ Frame.Q F = capA K e n S) (fun F => 3 * Frame.credit F) where
  build M _ _ := by
    change ((startQ O K e a c S bits n M).val.U = _ ∧ (startQ O K e a c S bits n M).val.Q = _) ∧ 3 * (startQ O K e a c S bits n M).val.credit = 0
    rw [startQ_val]; exact ⟨⟨rfl, rfl⟩, rfl⟩
  push f F z h _ _ := by
    obtain ⟨h1, h2, h3⟩ := push_cheap O F z
    refine ⟨⟨h1.trans h.1, h2.trans h.2⟩, ?_⟩
    rw [h.1] at h3; exact h3
  ask f F l r h _ _ := by have := ask_cheap O F (2 * l) (2 * r + 2); rw [h.2] at this; exact this

/-! ### The constants -/

variable {K e a c n S : ℕ}

theorem start_bound (hn : 1 ≤ n) {m x M : ℕ} (hm : m ≤ 12 * n) (hM : M ≤ 2 * n)
    (hx : x ≤ K * lg n ^ e * M + (numDraws a c n * (wordBits n + 2) + wordBits n) + 3 * lg n + 2 * m + e + 20) :
    x ≤ (2 ^ 9 * K + 160 * (2 * a + c + 12) + e + 80) * (n * lg n ^ (e + 2)) := by
  obtain ⟨m1, m2, m3, -, -, m6, m7⟩ := small (e := e) hn
  have h1 : K * lg n ^ e * M ≤ 2 ^ 9 * K * (n * lg n ^ (e + 2)) := by
    calc _ ≤ K * lg n ^ e * (2 ^ 9 * n) := Nat.mul_le_mul_left _ (hM.trans (Nat.mul_le_mul_right _ (by norm_num)))
      _ = 2 ^ 9 * K * (n * lg n ^ e) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ m6
  have h2 := (draws_bound a c n).2
  have h3 : 160 * ((2 * a + c + 12) * lg n ^ 2) ≤ 160 * (2 * a + c + 12) * (n * lg n ^ (e + 2)) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ m2)
  have h4 : e ≤ e * (n * lg n ^ (e + 2)) := Nat.le_mul_of_pos_right _ m7
  have e1 : (2 ^ 9 * K + 160 * (2 * a + c + 12) + e + 80) * (n * lg n ^ (e + 2)) =
      2 ^ 9 * K * (n * lg n ^ (e + 2)) + 160 * (2 * a + c + 12) * (n * lg n ^ (e + 2)) + e * (n * lg n ^ (e + 2)) + 80 * (n * lg n ^ (e + 2)) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  rw [e1]
  omega

/-- A query works on `O(n)` words. -/
theorem sizeA_le (h : Sized n S) : sizeA n S ≤ 17 * n := by
  have S2 := h.S_two
  have Sn := h.S_le
  have t := h.tight
  have RS : sizeR n S * S ≤ 2 * n := by
    by_cases hh : S ^ 2 ≤ n
    · have : sizeR n S * S ≤ sizeR n S * S ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) S)
      omega
    · have r1 : sizeR n S < 2 := by
        by_contra hr
        have := Nat.mul_le_mul_right (S ^ 2) (not_lt.1 hr)
        omega
      have := Nat.mul_le_mul_right S (Nat.le_of_lt_succ r1)
      omega
  have c := Nat.mul_le_mul_left (sizeR n S) h.R_cube
  have r : Nat.sqrt (n / S) ≤ n := (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
  have e1 : sizeR n S * sizeR n S * (sizeR n S * sizeR n S) = sizeR n S * sizeR n S ^ 3 := by ring
  have e2 : sizeR n S * (8 * S) = 8 * (sizeR n S * S) := by ring
  unfold sizeA
  omega

/-- **The memory.** -/
theorem space_bound (hn : 1 ≤ n) (hK : 2 ^ 28 ≤ K) (h : Sized n S) {x : ℕ} (hx : x ≤ (2 ^ 9 * K + 160 * (2 * a + c + 12) + e + 80) * (n * lg n ^ (e + 2))) :
    87 * n + numDraws a c n + (2 * x + 4 * (sizeE n S * (3 * capU K e n S + 4))) + capA K e n S + 328 * n * lg n ^ 2 ≤ bigC K e a c * lg n ^ (e + 2) * n := by
  obtain ⟨m1, m2, m3, -, m5, m6, -⟩ := small (e := e) hn
  have h1 : sizeE n S * capU K e n S ≤ 2 ^ 9 * K * (n * lg n ^ (e + 2)) := by
    calc _ = K * lg n ^ e * (S * sizeE n S) := by unfold capU; ring
      _ ≤ K * lg n ^ e * (2 ^ 9 * n) := Nat.mul_le_mul_left _ (h.epoch'.trans (Nat.mul_le_mul_right _ (by norm_num)))
      _ = 2 ^ 9 * K * (n * lg n ^ e) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ m6
  have h2 : sizeE n S ≤ 2 ^ 9 * (n * lg n ^ (e + 2)) := by
    have : sizeE n S ≤ S * sizeE n S := Nat.le_mul_of_pos_left _ (by have := h.S_two; omega)
    have := h.epoch'
    omega
  have h5 : capA K e n S ≤ 2 ^ 9 * K * (n * lg n ^ (e + 2)) := by
    calc _ ≤ K * lg n ^ e * (2 ^ 9 * n) := Nat.mul_le_mul_left _ ((sizeA_le h).trans (Nat.mul_le_mul_right _ (by norm_num)))
      _ = 2 ^ 9 * K * (n * lg n ^ e) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ m6
  have h3 := (draws_bound a c n).1
  have h4 : 32 * ((2 * a + c + 12) * lg n) ≤ 32 * (2 * a + c + 12) * (n * lg n ^ (e + 2)) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ m3)
  have e1 : bigC K e a c * lg n ^ (e + 2) * n = bigC K e a c * (n * lg n ^ (e + 2)) := by ring
  have e2 : sizeE n S * (3 * capU K e n S + 4) = 3 * (sizeE n S * capU K e n S) + 4 * sizeE n S := by ring
  rw [e1, e2, Nat.mul_assoc 328]
  generalize n * lg n ^ (e + 2) = M at *
  calc _ ≤ (87 + 32 * (2 * a + c + 12) + 2 * (2 ^ 9 * K + 160 * (2 * a + c + 12) + e + 80) + 13 * (2 ^ 9 * K) + 16 * 2 ^ 9 + 328) * M := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc] at hx h1 h2 h3 h4 h5 ⊢; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold bigC; omega)

/-- **One assignment**, by the number of its events (`service_within`). -/
theorem phase_bound (hK : 2 ^ 28 ≤ K) (S1 : 1 ≤ S) : 20 * lg n ^ 2 * (3 * capU K e n S + 4 + 1) + 240 * lg n ^ 2 + 1 ≤ bigC K e a c * lg n ^ (e + 2) * S := by
  have L2 := two_le_lg n
  have c1 : 2 ^ 28 ≤ capU K e n S := by
    unfold capU
    calc _ ≤ K * 1 * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))) S1
  have h1 : 1 ≤ lg n ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : lg n ^ 2 * 2 ^ 28 ≤ lg n ^ 2 * capU K e n S := Nat.mul_le_mul_left _ c1
  calc _ = 60 * (lg n ^ 2 * capU K e n S) + 340 * lg n ^ 2 + 1 := by ring
    _ ≤ 61 * (lg n ^ 2 * capU K e n S) := by omega
    _ = 61 * K * lg n ^ (e + 2) * S := by unfold capU; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold bigC; omega))

/-- **One query.** -/
theorem query_bound (hK : 2 ^ 28 ≤ K) (A1 : 1 ≤ sizeA n S) : capA K e n S + 2 + 1 ≤ bigC K e a c * lg n ^ (e + 2) * sizeA n S := by
  have h := phase_bound (n := n) (e := e) (a := a) (c := c) (S := sizeA n S) hK A1
  have h1 : 1 ≤ lg n ^ 2 := Nat.one_le_pow _ _ (by have := two_le_lg n; omega)
  have h2 : 3 * capU K e n (sizeA n S) + 4 + 1 ≤ 20 * lg n ^ 2 * (3 * capU K e n (sizeA n S) + 4 + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : capA K e n S = capU K e n (sizeA n S) := rfl
  omega

end RangeLIS.PaperText.Below.Trade
