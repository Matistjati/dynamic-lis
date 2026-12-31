module

public import RangeLIS.Corridor.CostSpec

/-!
# Deterministic range-LIS by corridors: the arithmetic of the cost recursion

No algorithm here. The left sides are what one procedure does itself plus what it calls, with the contracts of `CostSpec.lean`
put in; the right sides are its own contract. The certificates `(k := …)` are the differences of the two sides, expanded by a computer algebra system.
* `sweep_arith`: one depth at a node. `paths_arith`: all depths. `test_arith`: one test.
* `node_step`, `leaf_step`: the constants of a height fit into `fS`. `fS_le`: the closed form. `query_arith`: the root.
* `rate`: with `K = 2 ^ ⌈√(lg n · lg (lg n))⌉` and `D = 6 lg n` the query costs at most `Phi 149 n` per edit.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

theorem sweep_arith {k K d : ℕ} (U F m : ℕ) (hk : 1 ≤ k) (hK : k ≤ K) (hd : 1 ≤ d) :
    U * (k + 1) * (m + 2 * d) + (k * (2 * U * (1 + m + (m + 2 * d) + (m + 2 * d))) + F * d) +
      (k * (2 * U * (1 + m + (m + 2 * d))) + F * d) ≤
      U * K * (12 * m + 20 * d) + 2 * F * d := by
  obtain ⟨k_, rfl⟩ := Nat.exists_eq_add_of_le hk; obtain ⟨K_, rfl⟩ := Nat.exists_eq_add_of_le hK
  obtain ⟨d_, rfl⟩ := Nat.exists_eq_add_of_le hd
  exact Nat.le.intro (k := 20*K_*U*d_ + 12*K_*U*m + 20*K_*U + 6*U*d_*k_ + 4*U*d_ + U*k_*m + 2*U*k_) (by ring)

theorem paths_arith {K : ℕ} (U F D q d : ℕ) (hK : 1 ≤ K) :
    U * K * (12 * q + 20 * D * d) + 2 * D * F * d + U * (q + D * d) ≤
      U * K * (13 * q + 21 * D * d) + 2 * D * F * d := by
  obtain ⟨K_, rfl⟩ := Nat.exists_eq_add_of_le hK
  exact Nat.le.intro (k := D*K_*U*d + K_*U*q) (by ring)

theorem test_arith {k K D d : ℕ} (U F m : ℕ) (hk : 1 ≤ k) (hK : k ≤ K) (hD : 12 ≤ D) (hd : 1 ≤ d) :
  3 * U * (k + 1) * m + (U * K * (13 * (2 * m) + 21 * D * d) + 2 * D * F * d) + (U * K * (13 * m + 21 * D * d) + 2 * D * F *
      d) +
      (U * K * (13 * m + 21 * D * d) + 2 * D * F * d) + 2 * (U * K * (2 * m + 2) + F * d) ≤
      U * K * (62 * m + 64 * D * d) + 8 * D * F * d := by
  obtain ⟨k_, rfl⟩ := Nat.exists_eq_add_of_le hk; obtain ⟨K_, rfl⟩ := Nat.exists_eq_add_of_le hK
  obtain ⟨D_, rfl⟩ := Nat.exists_eq_add_of_le hD; obtain ⟨d_, rfl⟩ := Nat.exists_eq_add_of_le hd
  exact Nat.le.intro (k := 2*D_*F*d_ + 2*D_*F + D_*K_*U*d_ + D_*K_*U + D_*U*d_*k_ + D_*U*d_ + D_*U*k_ + D_*U + 22*F*d_ +
      22*F + 12*K_*U*d_ + 6*K_*U*m + 8*K_*U + 12*U*d_*k_ + 12*U*d_ + 3*U*k_*m + 8*U*k_ + 8*U) (by ring)

theorem profiles_arith {k K D d : ℕ} (U F G A b h r : ℕ) (hk : 1 ≤ k) (hK : k ≤ K) (hD : 12 ≤ D) (hd : 1 ≤ d) :
    U * (1 + b) + G * d + U * (1 + b + h + r + 4 * d) +
  D * (3 * U * (k + 1) * (A * d) + (U * K * (13 * (2 * (A * d)) + 21 * D * d) + 2 * D * F * d) + 2 * (U * K * (2 * (A * d) +
      2) + F * d)) ≤
      2 * U * (1 + b + h + r) + (G + D * (U * K * (36 * A + 21 * D + 5) + (2 * D + 2) * F)) * d := by
  obtain ⟨k_, rfl⟩ := Nat.exists_eq_add_of_le hk; obtain ⟨K_, rfl⟩ := Nat.exists_eq_add_of_le hK
  obtain ⟨D_, rfl⟩ := Nat.exists_eq_add_of_le hD; obtain ⟨d_, rfl⟩ := Nat.exists_eq_add_of_le hd
  exact Nat.le.intro (k := 6*A*D_*K_*U*d_ + 6*A*D_*K_*U + 3*A*D_*U*d_*k_ + 3*A*D_*U*k_ + 72*A*K_*U*d_ + 72*A*K_*U +
      36*A*U*d_*k_ + 36*A*U*k_ + 5*D_*K_*U*d_ + D_*K_*U + 5*D_*U*d_*k_ + 5*D_*U*d_ + D_*U*k_ + D_*U + 60*K_*U*d_ + 12*K_*U +
      60*U*d_*k_ + 56*U*d_ + U*h + 12*U*k_ + U*r + 8*U) (by ring)

theorem node_step {a D : ℕ} (W F : ℕ) (ha : 2 ≤ a) (hD : 12 ≤ D) :
    D * (W * (62 * (4 * a + 4) + 64 * D) + 8 * D * F) + D * (W * (36 * (4 * a + 8) + 21 * D + 5) + (2 * D + 2) * F) ≤
      12 * D ^ 2 * (F + 8 * W * (4 * a + 4)) := by
  obtain ⟨a_, rfl⟩ := Nat.exists_eq_add_of_le ha; obtain ⟨D_, rfl⟩ := Nat.exists_eq_add_of_le hD
  exact Nat.le.intro (k := 2*D_^2*F + 384*D_^2*W*a_ + 1067*D_^2*W + 46*D_*F + 8824*D_*W*a_ + 24283*D_*W + 264*F + 50592*W*a_
      + 137748*W) (by ring)

theorem leaf_step {D : ℕ} (W : ℕ) (hD : 12 ≤ D) :
    0 + D * (W * (36 * (4 * 2 + 8) + 21 * D + 5) + (2 * D + 2) * 0) ≤
      12 * D ^ 2 * (8 * W * 2) := by
  obtain ⟨D_, rfl⟩ := Nat.exists_eq_add_of_le hD
  exact Nat.le.intro (k := 171*D_^2*W + 3523*D_*W + 17652*W) (by ring)

/-! ### The recursion over the heights -/

theorem aS_le (j : ℕ) : aS j + 2 ≤ 4 ^ (j + 1) := by
  induction j with
  | zero => simp [aS]
  | succ j ih => rw [aS, pow_succ]; omega

theorem two_le_aS (j : ℕ) : 2 ≤ aS j := by
  cases j with
  | zero => simp [aS]
  | succ j => rw [aS]; omega

/-- The undecided boxes disappear in the closed form: they grow by the factor 4, the steps by `12 D²`. -/
theorem fS_le {D : ℕ} (W : ℕ) (hD : 12 ≤ D) (j : ℕ) : fS D W j + 64 * W * 4 ^ (j + 1) ≤ 20 * W * (12 * D ^ 2) ^ (j + 1) := by
  obtain ⟨M, hM⟩ : ∃ M, 12 * D ^ 2 = 1728 + M := ⟨12 * D ^ 2 - 1728, by
    have := Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left hD 2); omega⟩
  induction j with
  | zero =>
    simp only [fS, aS, hM]
    exact Nat.le.intro (k := 4 * M * W + 6656 * W) (by ring)
  | succ j ih =>
    have ha : 8 * W * aS (j + 1) ≤ 32 * W * 4 ^ (j + 1) := by
      have := Nat.mul_le_mul_left (8 * W) (Nat.le_of_add_right_le (aS_le (j + 1)))
      calc _ ≤ _ := this
        _ = _ := by ring
    have h1 : fS D W j + 8 * W * aS (j + 1) + 32 * W * 4 ^ (j + 1) ≤ 20 * W * (12 * D ^ 2) ^ (j + 1) := by
      have : 64 * W * 4 ^ (j + 1) = 32 * W * 4 ^ (j + 1) + 32 * W * 4 ^ (j + 1) := by ring
      omega
    have h2 := Nat.mul_le_mul_left (12 * D ^ 2) h1
    have h3 : 64 * W * 4 ^ (j + 1 + 1) ≤ 12 * D ^ 2 * (32 * W * 4 ^ (j + 1)) := by
      rw [hM]; exact Nat.le.intro (k := 32 * M * W * 4 ^ (j + 1) + 55040 * W * 4 ^ (j + 1)) (by ring)
    calc fS D W (j + 1) + 64 * W * 4 ^ (j + 1 + 1)
        ≤ 12 * D ^ 2 * (fS D W j + 8 * W * aS (j + 1)) + 12 * D ^ 2 * (32 * W * 4 ^ (j + 1)) := by rw [fS]; omega
      _ = 12 * D ^ 2 * (fS D W j + 8 * W * aS (j + 1) + 32 * W * 4 ^ (j + 1)) := by ring
      _ ≤ _ := h2
      _ = _ := by ring

/-- The root: `d ≤ 2 e` edits, one ask; `U K (1 + e)` for the edited tree. -/
theorem query_arith {D K U d e : ℕ} (F a : ℕ) (hD : 12 ≤ D) (hd : d ≤ 2 * e) (ha : 2 ≤ a) :
    U * K * (1 + e) + (U * K * (13 * 1 + 21 * D * d) + 2 * D * F * d) ≤ (1 + e) * (2 * (12 * D ^ 2 * (F + 8 * (U * K) * a))) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨D_, rfl⟩ := Nat.exists_eq_add_of_le hD
  have h1 : U * K * (13 * 1 + 21 * (12 + D_) * d) ≤ U * K * (13 * 1 + 21 * (12 + D_) * (2 * e)) := by gcongr
  have h2 : 2 * (12 + D_) * F * d ≤ 2 * (12 + D_) * F * (2 * e) := by gcongr
  refine (Nat.add_le_add_left (Nat.add_le_add h1 h2) _).trans ?_
  set W := U * K
  exact Nat.le.intro (k := 24*D_^2*F*e + 24*D_^2*F + 192*D_^2*W*d'*e + 192*D_^2*W*d' + 384*D_^2*W*e + 384*D_^2*W + 572*D_*F*e + 576*D_*F + 4608*D_*W*d'*e + 4608*D_*W*d' + 9174*D_*W*e + 9216*D_*W + 3408*F*e + 3456*F + 27648*W*d'*e + 27648*W*d' + 54791*W*e + 55282*W) (by ring)

/-! ### The rate -/

theorem rate {n K D j : ℕ} (hK : K = 2 ^ (Nat.sqrt (lg n * lg (lg n) - 1) + 1)) (hD : D = 6 * lg n)
    (hj : j = 0 ∨ K ^ j < 2 * n + 1) : 2 * fS D (unitU n D * K) (j + 1) ≤ Phi 149 n := by
  have hl := two_le_lg n
  have hll := two_le_lg (lg n)
  set l := lg n with hldef
  set l' := lg l with hl'def
  set s := Nat.sqrt (l * l' - 1) + 1 with hs
  have hpos : 4 ≤ l * l' := Nat.mul_le_mul hl hll
  -- the height
  have hss : l * l' ≤ s * s := by have := Nat.lt_succ_sqrt (l * l' - 1); simp only [Nat.succ_eq_add_one, ← hs] at this; omega
  have hjs : j * s ≤ l := by
    rcases hj with rfl | hj
    · simp
    · have h1 := lt_two_pow_lg n
      have h2 : 2 ^ (s * j) < 2 ^ (l + 1) := by
        rw [pow_mul, ← hK, pow_succ]; rw [← hldef] at h1; omega
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h2
      rw [Nat.mul_comm]; omega
  have hjl : j * j * l' ≤ l := by
    have h1 : l * (j * j * l') ≤ l * l := calc
      l * (j * j * l') = j * j * (l * l') := by ring
      _ ≤ j * j * (s * s) := Nat.mul_le_mul_left _ hss
      _ = (j * s) * (j * s) := by ring
      _ ≤ l * l := Nat.mul_le_mul hjs hjs
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hh : (j + 2) * (j + 2) * lg (lg n) ≤ 5 * 5 * lg n := by
    have h1 : l' ≤ 2 * l := lg_lg_le n
    have h2 : (j + 2) * (j + 2) ≤ 2 * (j * j) + 8 := by
      zify; nlinarith [sq_nonneg ((j : ℤ) - 2)]
    calc (j + 2) * (j + 2) * l' ≤ (2 * (j * j) + 8) * l' := Nat.mul_le_mul_right _ h2
      _ = 2 * (j * j * l') + 8 * l' := by ring
      _ ≤ 5 * 5 * l := by omega
  -- the closed form
  have hF := (Nat.le_of_add_right_le (fS_le (unitU n D * K) (by omega : 12 ≤ D) (j + 1)))
  have hM : (12 * D ^ 2) ^ (j + 1 + 1) ≤ Phi 110 n := by
    have h1 : 12 * D ^ 2 ≤ l ^ 11 := by
      have h2 : 2 ^ 9 ≤ l ^ 9 := Nat.pow_le_pow_left hl 9
      calc 12 * D ^ 2 = 432 * l ^ 2 := by rw [hD]; ring
        _ ≤ l ^ 9 * l ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = l ^ 11 := by ring
    calc (12 * D ^ 2) ^ (j + 1 + 1) ≤ (l ^ 11) ^ (j + 2) := Nat.pow_le_pow_left h1 _
      _ = lg n ^ (11 * (j + 2)) := by rw [← pow_mul]
      _ ≤ Phi (2 * 5 * 11) n := lg_pow_height hh 11
  have hKr : K ≤ Phi 2 n := by
    have h1 : Nat.sqrt (l * l' - 1) ≤ rt n := Nat.sqrt_le_sqrt (Nat.sub_le _ _)
    have h2 := one_le_rt n
    rw [hK, phi_eq]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 2 * fS D (unitU n D * K) (j + 1) ≤ 2 * (20 * (unitU n D * K) * (12 * D ^ 2) ^ (j + 1 + 1)) := Nat.mul_le_mul_left _ hF
    _ = 1728000 * (lg n ^ 4 * (K * (12 * D ^ 2) ^ (j + 1 + 1))) := by
        simp only [unitU, sig, cF, hD]; ring
    _ ≤ 1728000 * (lg n ^ 4 * (Phi 2 n * Phi 110 n)) := by gcongr
    _ = 1728000 * (lg n ^ 4 * Phi 112 n) := by rw [phi_mul]
    _ ≤ 1728000 * Phi (112 + 4 * 4) n := Nat.mul_le_mul_left _ (lg_pow_mul_phi 4 112 n)
    _ ≤ Phi (112 + 4 * 4 + 21) n := const_mul_phi (by norm_num) _ n

/-- The numbers fit: every search and every batch has at most `D` rounds, for all heights up to the root. -/
theorem fits {n K D j : ℕ} (hK : K = 2 ^ (Nat.sqrt (lg n * lg (lg n) - 1) + 1)) (hD : D = 6 * lg n)
    (hj : j = 0 ∨ K ^ j < 2 * n + 1) (M : ℕ) : ParOK n K M D ∧ j + 2 ≤ D ∧ 2 * (aS (j + 1) + 4) * (2 * n) ≤ 2 ^ (D - 2) := by
  have hl := two_le_lg n
  have h1 := lt_two_pow_lg n
  have hl' : 3 ≤ lg (lg n) := le_trans (by decide) (lg_mono hl)
  have hs : 3 ≤ Nat.sqrt (lg n * lg (lg n) - 1) + 1 := by
    have : Nat.sqrt 4 ≤ Nat.sqrt (lg n * lg (lg n) - 1) := Nat.sqrt_le_sqrt (by
      have := Nat.mul_le_mul hl hl'; omega)
    have h : Nat.sqrt 4 = 2 := Nat.sqrt_eq 2
    omega
  set l := lg n
  have hj2 : 3 * j ≤ l := by
    rcases hj with rfl | hj
    · omega
    · have h2 : 2 ^ (3 * j) ≤ K ^ j := by
        rw [hK, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hs)
      have h3 : 2 ^ (3 * j) < 2 ^ (l + 1) := by rw [pow_succ]; omega
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h3
      omega
  refine ⟨⟨by rw [hK]; exact Nat.one_le_two_pow, by omega, by omega, ?_⟩, by omega, ?_⟩
  · exact (by omega : n + 1 ≤ 2 ^ l).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  · have ha : aS (j + 1) + 2 ≤ 4 ^ (j + 2) := aS_le (j + 1)
    have h4 : aS (j + 1) + 4 ≤ 2 * 4 ^ (j + 2) := by
      have : 1 ≤ 4 ^ (j + 2) := Nat.one_le_pow _ _ (by norm_num)
      omega
    calc 2 * (aS (j + 1) + 4) * (2 * n) ≤ 2 * (2 * 4 ^ (j + 2)) * (2 * 2 ^ l) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) (Nat.mul_le_mul_left _ (by omega))
      _ = 2 ^ (2 * j + 7 + l) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
      _ ≤ 2 ^ (D - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

end RangeLIS.Corridor.Alg
