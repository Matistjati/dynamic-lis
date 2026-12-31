import RangeLIS.Curve.EProofSides
import RangeLIS.Curve.EProofQuery
import RangeLIS.Curve.EProofEpoch

/-!
# E1–E5: from the table of D1 to the three bounds

**Paper:** `lem:query`, `lem:assignments`, `sec:limits`, `sec:numbers`, `def:contract`, `lem:pick`.

* `records_le`: the records at a date of the epoch; `outer_of`: the three bounds from the facts of one plan, for any run for which the claims of D1 hold.
* `plan_exists`: the choice of the rational numbers, E5.
* **`Proved.outer`**.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Rates

open DynLIS.CubeOuter (lg)

/-- "At most one new record arises at an incident event." -/
theorem records_le {G : History} {S Qs : ℕ} {rec : ℕ → Finset ℤ} (h : Ruled G S Qs rec) (t : ℕ) : (rec t).card ≤ (rec 0).card + t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact (Finset.card_le_card (h.add t)).trans ((Finset.card_insert_le _ _).trans (by omega))

/-- The query of a run, for the numbers of a plan. -/
theorem run_query {P : Plan} {A : Run} {x C : ℝ} {M n : ℕ} (F : Fact P x C M n) (hE : A.E = P.E M n) (hA : A.Claims n (P.S n) (P.J n) (P.Ep n) (P.q n) M) (N : ℕ) (a b : ℤ) :
    let e := A.epoch (N / A.E); e.G.d ≤ a → a ≤ b → b ≤ e.G.e → (A.ask N a b).val = e.G.T (N % A.E) a b ∧
      (A.ask N a b).cost ≤ 40 * (M + 1) ^ 4 * (1 + P.q n + P.S n / P.J n + P.Ep n * (2 * sR P.α n)) := by
  intro e h1 h2 h3
  have he := hA.epochs (N / A.E)
  have ht : N % A.E ≤ A.E := (Nat.mod_lt N (by rw [hE]; exact F.E1)).le
  have hd := he.door _ ht
  refine ⟨Proved.query_right hd h1 h2 h3, ?_⟩
  obtain ⟨w, hw⟩ := he.good
  obtain ⟨Qs, hr, -⟩ := he.ruled
  refine Proved.query_price_at F.S1 F.J1 hd he.priced (fun g hg => ?_) h1 h2 h3
  have c1 := records_le hr g.birth
  have c2 := he.start
  have c3 : g.birth ≤ _ := hw.birth_le hg
  have hn : 1 ≤ n ∨ n = 0 := by omega
  have c4 : n ≤ P.S n ^ 2 * sR P.α n := by
    rcases hn with hn | hn
    · exact n_le hn
    · rw [hn]; exact Nat.zero_le _
  have c5 : A.E ≤ P.S n ^ 2 * sR P.α n := by
    rw [hE]
    refine F.room.trans (Nat.mul_le_mul_right _ ?_)
    calc P.S n = P.S n * 1 := (Nat.mul_one _).symm
      _ ≤ P.S n * P.S n := Nat.mul_le_mul_left _ F.S1
      _ = _ := by ring
  calc _ ≤ P.S n ^ 2 * sR P.α n + P.S n ^ 2 * sR P.α n := by omega
    _ = _ := by ring

/-- **The three bounds for one plan.** -/
theorem outer_of {P : Plan} {a ε x : ℝ} (h0 : 0 < (P.α : ℝ)) (h1 : (P.α : ℝ) < a) (h2 : a ≤ 1) (hε : 0 < ε) (hx : 0 ≤ x) (hx' : x + ε / 2 ≤ curve a + ε) {c k : ℕ} (hc : 1 ≤ c)
    {D : ℝ} (hD : 1 ≤ D) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (F : ∀ n, m₀ ≤ n → Fact P x D (c * lg n ^ k) n) : ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ n, n₀ ≤ n →
    ∀ A : Run, A.E = P.E (c * lg n ^ k) n → A.Claims n (P.S n) (P.J n) (P.Ep n) (P.q n) (c * lg n ^ k) →
    (∀ m : ℕ, (((A.epoch 0).build + A.assign m : ℕ) : ℝ) ≤ C * ((n : ℝ) ^ (1 + ε) + m * (n : ℝ) ^ a)) ∧
    (∀ (N : ℕ) (x j : ℤ), let e := A.epoch (N / A.E); e.G.d ≤ x → x ≤ j → j ≤ e.G.e → (A.ask N x j).val = e.G.T (N % A.E) x j ∧ ((A.ask N x j).cost : ℝ) ≤ C * (n : ℝ) ^ (curve a + ε)) ∧
    ∀ i, (((A.epoch i).build + ∑ t ∈ Finset.range A.E, (A.epoch i).event t : ℕ) : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) := by
  -- the logarithms: `(K + 1)^6 ≤ L n^γ`
  set γ := min (a - P.α) (ε / 2) with hγ
  have γ0 : 0 < γ := lt_min (by linarith) (by linarith)
  have γ1 : γ ≤ a - P.α := min_le_left _ _
  have γ2 : γ ≤ ε / 2 := min_le_right _ _
  obtain ⟨L₀, l0, l1⟩ := lg_small (k * 6) γ0
  set L := (2 * c : ℝ) ^ 6 * L₀ with hL
  have L0 : 0 < L := by have : (0 : ℝ) < c := by exact_mod_cast hc
                        positivity
  refine ⟨400 * L * (2 + 5 * D), m₀, by positivity, fun n hn A hE hA => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have n0 := cast_pos' hn1
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have f := F n hn
  set K := c * lg n ^ k with hK
  have K1 : 1 ≤ K := Nat.mul_pos hc (Nat.pow_pos (Nat.succ_pos _))
  have big : (((K + 1) ^ 6 : ℕ) : ℝ) ≤ L * (n : ℝ) ^ γ := by
    have : (K + 1) ^ 6 ≤ (2 * c) ^ 6 * lg n ^ (k * 6) := by
      calc (K + 1) ^ 6 ≤ (2 * K) ^ 6 := Nat.pow_le_pow_left (by omega) 6
        _ = _ := by rw [hK, pow_mul]; ring
    calc (((K + 1) ^ 6 : ℕ) : ℝ) ≤ (((2 * c) ^ 6 * lg n ^ (k * 6) : ℕ) : ℝ) := by exact_mod_cast this
      _ = (2 * c : ℝ) ^ 6 * (lg n : ℝ) ^ (k * 6) := by push_cast; ring
      _ ≤ (2 * c : ℝ) ^ 6 * (L₀ * (n : ℝ) ^ γ) := mul_le_mul_of_nonneg_left (l1 n hn1) (by positivity)
      _ = _ := by rw [hL]; ring
  -- `n^γ` times a power
  have shift : ∀ u v : ℝ, u + γ ≤ v → (n : ℝ) ^ γ * (n : ℝ) ^ u ≤ (n : ℝ) ^ v := fun u v h => by
    rw [← Real.rpow_add n0]; exact Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
  have Sn : (P.S n : ℝ) ≤ D * n := f.S.trans (mul_le_mul_of_nonneg_left (by
    calc (n : ℝ) ^ (P.α : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
      _ = n := Real.rpow_one _) (by linarith))
  have p1 : (n : ℝ) ^ γ * n ≤ (n : ℝ) ^ (1 + ε) := by have := shift 1 (1 + ε) (by linarith); rwa [Real.rpow_one] at this
  have p2 : (n : ℝ) ^ γ * (n : ℝ) ^ (P.α : ℝ) ≤ (n : ℝ) ^ a := shift _ _ (by linarith)
  have p3 : (n : ℝ) ^ γ * (n : ℝ) ^ x ≤ (n : ℝ) ^ (curve a + ε) := shift _ _ (by linarith)
  have g0 : (0 : ℝ) ≤ (n : ℝ) ^ γ := by positivity
  have e0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by positivity
  have a0 : (0 : ℝ) ≤ (n : ℝ) ^ a := by positivity
  have c0 : (0 : ℝ) ≤ (n : ℝ) ^ (curve a + ε) := by positivity
  refine ⟨fun m => ?_, fun N y z => ?_, fun i => ?_⟩
  · -- the assignments
    have h := Proved.run_price hA (by rw [hE]; exact f.E1) (by rw [hE]; exact f.full) m
    have h' : (A.epoch 0).build + A.assign m ≤ 400 * (K + 1) ^ 6 * (n + P.S n + P.S n * m) := by
      refine h.trans (Nat.mul_le_mul_right _ ?_)
      calc 100 * (4 * K + 1) * (K + 1) ^ 5 ≤ 400 * (K + 1) * (K + 1) ^ 5 := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have t1 : (n : ℝ) + P.S n + P.S n * m ≤ (1 + D) * n + D * m * (n : ℝ) ^ (P.α : ℝ) := by
      have := mul_le_mul_of_nonneg_right f.S m0
      linarith
    calc (((A.epoch 0).build + A.assign m : ℕ) : ℝ) ≤ ((400 * (K + 1) ^ 6 * (n + P.S n + P.S n * m) : ℕ) : ℝ) := by exact_mod_cast h'
      _ = 400 * (((K + 1) ^ 6 : ℕ) : ℝ) * ((n : ℝ) + P.S n + P.S n * m) := by push_cast; ring
      _ ≤ 400 * (L * (n : ℝ) ^ γ) * ((1 + D) * n + D * m * (n : ℝ) ^ (P.α : ℝ)) := mul_le_mul (mul_le_mul_of_nonneg_left big (by norm_num)) t1 (by positivity) (by positivity)
      _ = 400 * L * ((1 + D) * ((n : ℝ) ^ γ * n) + D * m * ((n : ℝ) ^ γ * (n : ℝ) ^ (P.α : ℝ))) := by ring
      _ ≤ 400 * L * ((1 + D) * (n : ℝ) ^ (1 + ε) + D * m * (n : ℝ) ^ a) := by gcongr
      _ ≤ 400 * L * ((2 + 5 * D) * (n : ℝ) ^ (1 + ε) + (2 + 5 * D) * (m * (n : ℝ) ^ a)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (by linarith) e0) ?_) (by positivity)
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  · -- the queries
    intro e h1 h2 h3
    obtain ⟨u, v⟩ := run_query f hE hA N y z h1 h2 h3
    refine ⟨u, ?_⟩
    have x1 : (1 : ℝ) ≤ (n : ℝ) ^ x := Real.one_le_rpow n1 hx
    have h' : (A.ask N y z).cost ≤ 40 * (K + 1) ^ 6 * (1 + P.q n + P.S n / P.J n + 2 * (P.Ep n * sR P.α n)) := by
      refine v.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num : 4 ≤ 6)))).trans_eq ?_)
      ring
    have t1 : (1 : ℝ) + P.q n + ((P.S n / P.J n : ℕ) : ℝ) + 2 * ((P.Ep n * sR P.α n : ℕ) : ℝ) ≤ (1 + 4 * D) * (n : ℝ) ^ x := by
      have := f.q; have := f.piv; have := f.ep; linarith
    calc ((A.ask N y z).cost : ℝ) ≤ ((40 * (K + 1) ^ 6 * (1 + P.q n + P.S n / P.J n + 2 * (P.Ep n * sR P.α n)) : ℕ) : ℝ) := by exact_mod_cast h'
      _ = 40 * (((K + 1) ^ 6 : ℕ) : ℝ) * ((1 : ℝ) + P.q n + ((P.S n / P.J n : ℕ) : ℝ) + 2 * ((P.Ep n * sR P.α n : ℕ) : ℝ)) := by push_cast; ring
      _ ≤ 40 * (L * (n : ℝ) ^ γ) * ((1 + 4 * D) * (n : ℝ) ^ x) := mul_le_mul (mul_le_mul_of_nonneg_left big (by norm_num)) t1 (by positivity) (by positivity)
      _ = 40 * L * (1 + 4 * D) * ((n : ℝ) ^ γ * (n : ℝ) ^ x) := by ring
      _ ≤ 40 * L * (1 + 4 * D) * (n : ℝ) ^ (curve a + ε) := mul_le_mul_of_nonneg_left p3 (by positivity)
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ c0
        nlinarith [mul_pos L0 (show (0 : ℝ) < D by linarith)]
  · -- one epoch
    have h := Proved.epoch_price (hA.epochs i) le_rfl
    have h' : (A.epoch i).build + ∑ t ∈ Finset.range A.E, (A.epoch i).event t ≤ 40 * (K + 1) ^ 6 * (n + P.S n + P.S n * P.E K n) := by
      rw [← hE]
      exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num : 4 ≤ 6))))
    have t1 : (n : ℝ) + P.S n + ((P.S n * P.E K n : ℕ) : ℝ) ≤ (1 + 2 * D) * n := by have := f.epoch; linarith
    calc (((A.epoch i).build + ∑ t ∈ Finset.range A.E, (A.epoch i).event t : ℕ) : ℝ) ≤ ((40 * (K + 1) ^ 6 * (n + P.S n + P.S n * P.E K n) : ℕ) : ℝ) := by exact_mod_cast h'
      _ = 40 * (((K + 1) ^ 6 : ℕ) : ℝ) * ((n : ℝ) + P.S n + ((P.S n * P.E K n : ℕ) : ℝ)) := by push_cast; ring
      _ ≤ 40 * (L * (n : ℝ) ^ γ) * ((1 + 2 * D) * n) := mul_le_mul (mul_le_mul_of_nonneg_left big (by norm_num)) t1 (by positivity) (by positivity)
      _ = 40 * L * (1 + 2 * D) * ((n : ℝ) ^ γ * n) := by ring
      _ ≤ 40 * L * (1 + 2 * D) * (n : ℝ) ^ (1 + ε) := mul_le_mul_of_nonneg_left p1 (by positivity)
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ e0
        nlinarith [mul_pos L0 (show (0 : ℝ) < D by linarith)]

/-- **E5**, the choice of the rational numbers, and the facts for them; `x` is the exponent of the query before the logarithms. -/
theorem plan_exists {a ε : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 < ε) : ∃ P : Plan, P.Ok ∧ (P.α : ℝ) < a ∧ 0 < (P.α : ℝ) ∧ (P.side = .wide → 1 / 2 < (P.α : ℝ)) ∧ ∃ x : ℝ, 0 ≤ x ∧ x + ε / 2 ≤ curve a + ε ∧
    ∀ c k : ℕ, 1 ≤ c → ∃ D : ℝ, 1 ≤ D ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → Fact P x D (c * lg n ^ k) n := by
  have m1 : ∀ c n k : ℕ, 1 ≤ c → 1 ≤ c * lg n ^ k := fun c n k hc => Nat.mul_pos hc (Nat.pow_pos (Nat.succ_pos _))
  have k1 : 1 - 2 * a ≤ curve a := le_max_left _ _
  have k2 : (1 - a) / 2 ≤ curve a := le_max_right _ _
  rcases le_or_gt a (1 / 3) with h1 | h1
  · -- LEFT
    obtain ⟨α, b1, b2⟩ := exists_rat_btwn (show max 0 (a - ε / 16) < a from max_lt ha (by linarith))
    have b0 : (0 : ℝ) < α := (le_max_left _ _).trans_lt b1
    have b3 : a - ε / 16 < α := (le_max_right _ _).trans_lt b1
    have t0 : 0 < tee α := div_pos b0 (by linarith)
    obtain ⟨s, s1, s2⟩ := exists_rat_btwn (show (0 : ℝ) < min (1 / 10) (min (tee α / 64) (ε / 16)) from lt_min (by norm_num) (lt_min (by linarith) (by linarith)))
    have s3 : (s : ℝ) < 1 / 10 := s2.trans_le (min_le_left _ _)
    have s4 : (s : ℝ) < tee α / 64 := s2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have s5 : (s : ℝ) < ε / 16 := s2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have ok : (⟨.left, α, s⟩ : Plan).Ok := by
      refine ⟨⟨by exact_mod_cast b0, ?_⟩, ⟨by exact_mod_cast s1, ?_⟩, s4.le⟩
      · have : ((α : ℚ) : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      · have : ((s : ℚ) : ℝ) ≤ ((1 / 10 : ℚ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
    have c0 : 1 / 3 ≤ curve a := by linarith
    refine ⟨⟨.left, α, s⟩, ok, b2, b0, (fun h => by cases h), curve a + ε / 2, by linarith, by linarith, fun c k hc => ?_⟩
    obtain ⟨D, d1, d2⟩ := facts_left (x := curve a + ε / 2) rfl ok (show (α : ℝ) ≤ _ by linarith) (by
      show (1 - 2 * (α : ℝ)) * (1 + 3 * s + 3 * (s : ℝ) ^ 2 / 100) ≤ _
      have r1 : 0 < 1 - 2 * (α : ℝ) := by linarith
      have r2 : 3 * (s : ℝ) + 3 * (s : ℝ) ^ 2 / 100 ≤ 4 * s := by nlinarith
      have r3 : (1 - 2 * (α : ℝ)) * (3 * s + 3 * (s : ℝ) ^ 2 / 100) ≤ 1 * (4 * s) := mul_le_mul (by linarith) r2 (by positivity) (by norm_num)
      nlinarith)
    exact ⟨D, d1, 1, le_rfl, fun n hn => d2 _ n (m1 c n k hc) hn⟩
  · rcases le_or_gt a (1 / 2) with h2 | h2
    · -- RIGHT
      obtain ⟨α, b1, b2⟩ := exists_rat_btwn (show max (1 / 3) (a - ε / 4) < a from max_lt h1 (by linarith))
      have b0 : (1 / 3 : ℝ) < α := (le_max_left _ _).trans_lt b1
      have b3 : a - ε / 4 < α := (le_max_right _ _).trans_lt b1
      have t0 := tee_gt b0 (show (α : ℝ) < 1 / 2 by linarith)
      obtain ⟨s, s1, s2⟩ := exists_rat_btwn (show (0 : ℝ) < min (1 / 10) ((tee α - 1) / 10) from lt_min (by norm_num) (by linarith))
      have s3 : (s : ℝ) < 1 / 10 := s2.trans_le (min_le_left _ _)
      have s4 : (s : ℝ) < (tee α - 1) / 10 := s2.trans_le (min_le_right _ _)
      have ok : (⟨.right, α, s⟩ : Plan).Ok := by
        refine ⟨⟨?_, ?_⟩, ⟨by exact_mod_cast s1, ?_⟩, s4.le⟩
        · have : ((1 / 3 : ℚ) : ℝ) < ((α : ℚ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        · have : ((α : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        · have : ((s : ℚ) : ℝ) ≤ ((1 / 10 : ℚ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
      refine ⟨⟨.right, α, s⟩, ok, b2, by show (0 : ℝ) < α; linarith, (fun h => by cases h), curve a + ε / 2, by linarith, by linarith, fun c k hc => ?_⟩
      obtain ⟨D, d1, d2⟩ := facts_right (x := curve a + ε / 2) rfl ok (show (1 - (α : ℝ)) / 2 ≤ _ by linarith)
      exact ⟨D, d1, 1, le_rfl, fun n hn => d2 _ n (m1 c n k hc) hn⟩
    · -- RIGHT, `1/2 ≤ α`
      obtain ⟨α, b1, b2⟩ := exists_rat_btwn (show max (1 / 2) (a - ε / 4) < a from max_lt h2 (by linarith))
      have b0 : (1 / 2 : ℝ) < α := (le_max_left _ _).trans_lt b1
      have b3 : a - ε / 4 < α := (le_max_right _ _).trans_lt b1
      have ok : (⟨.wide, α, 0⟩ : Plan).Ok := by
        refine ⟨?_, ?_⟩
        · have : ((1 / 2 : ℚ) : ℝ) ≤ ((α : ℚ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        · have : ((α : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
      refine ⟨⟨.wide, α, 0⟩, ok, b2, by show (0 : ℝ) < α; linarith, (fun _ => b0), curve a + ε / 2, by linarith, by linarith, fun c k hc => ?_⟩
      exact facts_wide (x := curve a + ε / 2) rfl ok (show (1 - (α : ℝ)) / 2 ≤ _ by linarith) (by linarith) c k hc

namespace Proved

theorem outer {a ε : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 < ε) : ∃ P : Plan, P.Ok ∧ (P.α : ℝ) < a ∧ ∀ c k : ℕ, 1 ≤ c → ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ n, n₀ ≤ n →
    ∀ A : Run, A.E = P.E (c * lg n ^ k) n → A.Claims n (P.S n) (P.J n) (P.Ep n) (P.q n) (c * lg n ^ k) →
    (∀ m : ℕ, (((A.epoch 0).build + A.assign m : ℕ) : ℝ) ≤ C * ((n : ℝ) ^ (1 + ε) + m * (n : ℝ) ^ a)) ∧
    (∀ (N : ℕ) (x j : ℤ), let e := A.epoch (N / A.E); e.G.d ≤ x → x ≤ j → j ≤ e.G.e → (A.ask N x j).val = e.G.T (N % A.E) x j ∧ ((A.ask N x j).cost : ℝ) ≤ C * (n : ℝ) ^ (curve a + ε)) ∧
    ∀ i, (((A.epoch i).build + ∑ t ∈ Finset.range A.E, (A.epoch i).event t : ℕ) : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) := by
  obtain ⟨P, h1, h2, h3, -, x, h4, h5, h6⟩ := plan_exists ha ha' hε
  refine ⟨P, h1, h2, fun c k hc => ?_⟩
  obtain ⟨D, d1, n₀, d2, d3⟩ := h6 c k hc
  exact outer_of h3 h2 ha' hε h4 h5 hc d1 d2 d3

end Proved

end RangeLIS.Curve.Rates
