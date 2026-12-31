import RangeLIS.Curve.ERightClaims

/-!
# E1–E5: the exterior as the last step of the one induction, and the whole curve

**Paper:** `lem:query`, `lem:assignments`, `sec:limits`, `lem:pick`, `lem:right`, `sec:left`.

* **`plan_run`**: from `Parts` (the statements of one step): for every plan (LEFT and CENTER, RIGHT with `Stage.right`, `1/2 ≤ α`) the run of `rootMaker` has the claims of `Rates.outer`, with one power of the logarithm, for all large `n`.
* **`right_run`**: the same for `1/3 < α < 1/2`, spelled out: `J = J_*`, `P_C ≲ (J_* + F³ J_0) y`, `q = ⌈√(n/S)⌉`, `E = S R`.
* **`rates`**: with `Rates.outer`: assignments `n^a`, queries `n^(max(1-2a, (1-a)/2) + ε)`, and every query returns the score of the file.

The file (lem:file) is a hypothesis with its own power of the logarithm.  `W.Ok B` contains the dense sample at every date.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Rates

open DynLIS.CubeOuter (lg)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind

/-! ### The numbers of the outermost step -/

theorem stage_kids (P : Plan) {B : ℕ} (hB : 1 ≤ B) : ∃ h, ∀ n k, (P.stage n B).high = some k ∨ (P.stage n B).low = some k → k.1 = h := by
  obtain ⟨m, rfl⟩ : ∃ m, B = m + 1 := ⟨B - 1, by omega⟩
  cases hP : P.side with
  | right =>
    refine ⟨m + 1, fun n k hk => ?_⟩
    unfold Plan.stage at hk; rw [hP] at hk
    rcases hk with hk | hk
    · replace hk : (if 0 < (P.par n).d then some (m + 1, 1) else none) = some k := hk
      split_ifs at hk
      rw [← Option.some.inj hk]
    · rw [← Option.some.inj (show some (m + 1, 0) = some k from hk)]
  | left | wide =>
    refine ⟨m, fun n k hk => ?_⟩
    unfold Plan.stage at hk; rw [hP] at hk
    rcases hk with hk | hk
    · replace hk : (if 0 < (P.par n).d then some (m, 0 + 1) else none) = some k := hk
      split_ifs at hk
      rw [← Option.some.inj hk]
    · rw [← Option.some.inj (show some (m, 0) = some k from hk)]

theorem par_base (P : Plan) (n : ℕ) : (P.par n).n = n ∧ (P.par n).S = P.S n := by
  unfold Plan.par Plan.S; cases P.side <;> exact ⟨rfl, rfl⟩

theorem stage_top (P : Plan) (n : ℕ) : ∀ B, (P.stage n B).top = (B, 0) := fun B => by
  unfold Plan.stage; cases P.side <;> first | rfl | (cases B <;> rfl)

/-- What the outer theorem reads of the numbers of the outermost step. -/
theorem stage_nums {P : Plan} (hw : P.side ≠ .wide) {n B : ℕ} (hF : 1 ≤ (P.par n).F) : (P.stage n B).N.V = P.J n ∧ max (P.stage n B).N.hi (P.stage n B).N.lo = P.Ep n ∧ (P.stage n B).N.q = P.q n := by
  have n3 : ∀ {F J : ℕ}, 1 ≤ F → max J (F ^ 3 * J) = F ^ 3 * J := fun h => max_eq_right (Nat.le_mul_of_pos_left _ (Nat.pow_pos h))
  cases hP : P.side with
  | left =>
    unfold Plan.par at hF; rw [hP] at hF
    unfold Plan.stage Plan.J Plan.Ep Plan.q Plan.par; rw [hP]
    cases B <;> exact ⟨rfl, n3 hF, by simp only [Stage.left, Par.left, hP, Plan.q]⟩
  | right =>
    unfold Plan.par at hF; rw [hP] at hF
    unfold Plan.stage Plan.J Plan.Ep Plan.q Plan.par; rw [hP]
    refine ⟨rfl, max_eq_right ((Nat.le_mul_of_pos_left _ (Nat.pow_pos hF)).trans (Nat.le_add_left _ _)), by simp only [Stage.right, Par.right, hP, Plan.q]⟩
  | wide => exact absurd hP hw

theorem stage_q (P : Plan) (n B : ℕ) : (P.stage n B).N.q = P.q n := by
  cases hP : P.side <;> simp only [Plan.stage, Plan.par, hP, Stage.left, Stage.right, Par.left, Par.right]

/-! ### The run -/

/-- The accounts are only for statements. -/
def noAccounts : Accounts := ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0⟩

/-- `A` is the run `R`, up to the accounts and the allowances of the statements: the same steps, the same doors and the same scores. -/
structure Same (A R : Run) : Prop where
  E : A.E = R.E
  file : A.file = R.file ∧ A.events = R.events
  epoch : ∀ k, (A.epoch k).G = (R.epoch k).G ∧ (A.epoch k).build = (R.epoch k).build ∧ (A.epoch k).event = (R.epoch k).event ∧ (A.epoch k).door = (R.epoch k).door

/-- **The run of the program for the plan `P`** on the file `W`, with `N + 1` epochs of `E` events. -/
noncomputable def Plan.run (P : Plan) {Φ : Step} (Ψ : Sense Φ) (B n : ℕ) {o : Maker} (z : Spec o) (W : Truth) (E N : ℕ) (events file : ℕ → ℕ) : Run :=
  rootRun (rootMaker Φ (P.par n) o (P.stage n B)) (rootSpec Ψ (P.par n) z (P.stage n B)) W (fun _ => noAccounts) E N events file

/-- `n + E ≤ S²` for `α > 1/2`. -/
theorem wide_small {P : Plan} (h : 1 / 2 < (P.α : ℝ)) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → 2 * n ≤ P.S n ^ 2 := deep_of (S_pow (by linarith)) (B := 2) (by push_cast; linarith)

/-- **The exterior is the last step of the induction.** -/
theorem plan_run {B : ℕ} {Φ : Step} {Ψ : Sense Φ} (Q : Ind.Parts B Φ Ψ) {P : Plan} (hO : P.Ok) (hw : P.side = .wide → 1 / 2 < (P.α : ℝ)) (hB : 1 < B * P.depth) (c₀ k₀ : ℕ) : ∃ c k n₀ : ℕ, 1 ≤ c ∧ ∀ n, n₀ ≤ n →
    ∀ (o : Maker) (z : Spec o) (W : Truth) (N : ℕ) (events file : ℕ → ℕ), W.Ok B → W.n = n → let E := P.E (c * lg n ^ k) n; (N + 1) * E ≤ W.es.length →
      (∀ m, ∑ i ∈ Finset.range m, file i ≤ c₀ * lg n ^ k₀ * m ∧ ∑ i ∈ Finset.range m, events i ≤ c₀ * lg n ^ k₀ * m) → let R := P.run Ψ B n z W E N events file
      (∃ A, Same A R ∧ A.Claims n (P.S n) (P.J n) (P.Ep n) (P.q n) (c * lg n ^ k)) ∧
      ∀ i ≤ N, (R.epoch i).G.d = 0 ∧ (R.epoch i).G.e = n ∧ ∀ t ≤ E, ∀ x j, 0 ≤ x → x ≤ j → j ≤ (n : ℤ) → (R.epoch i).G.T t x j = (rootPlace W 0).score W (i * E + t) x j := by
  have hB1 : 1 ≤ B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · rw [h] at hB; norm_num at hB
    · exact h
  obtain ⟨b, hb⟩ := top_holds Q
  obtain ⟨h, hh⟩ := stage_kids P hB1
  obtain ⟨e, he⟩ := Kh_pow b (h + 1)
  obtain ⟨n₁, a1, fit⟩ := plan_ok hO hB (c := 14 ^ (b + 1)) (Nat.one_lt_pow (by omega) (by norm_num)) b
  obtain ⟨n₂, a2, wide⟩ : ∃ n₂ : ℕ, 1 ≤ n₂ ∧ ∀ n, n₂ ≤ n → P.side = .wide → 2 * n ≤ P.S n ^ 2 := by
    by_cases hP : P.side = .wide
    · obtain ⟨n₂, a, b⟩ := wide_small (hw hP); exact ⟨n₂, a, fun n hn _ => b n hn⟩
    · exact ⟨1, le_rfl, fun _ _ h => absurd h hP⟩
  refine ⟨14 ^ e + c₀, e + k₀, max n₁ n₂, by have := Nat.one_le_pow e 14 (by norm_num); omega, fun n hn o z W N events file hW hWn => ?_⟩
  intro E hN hf R
  have f := fit n (by omega)
  have lg1 : 1 ≤ lg n := Nat.le_add_left _ _
  obtain ⟨pn, pS⟩ := par_base P n
  have hbits : 1 ≤ bits (P.par n).n := by
    rw [pn]; unfold bits PaperText.Below.NN; exact Nat.clog_pos (by norm_num) (by omega)
  have slack : (2 * bits (P.par n).n) ^ b ≤ 14 ^ (b + 1) * lg n ^ b := by
    rw [pn]; exact (bits_pow n b).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
  obtain ⟨κ₀, H⟩ := hb (P.par n) o z (P.stage n B) h hbits (f.par.mono slack) (by rw [pn]; exact f.deep) (f.stage.mono slack) (hh n)
  rw [stage_top] at H
  have ok := f.par.mono (Nat.one_le_iff_ne_zero.2 (Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos lg1)).ne')
  have rk : 2 * (P.par n).n ≤ (P.par n).S ^ 2 * (P.par n).F ^ B := by rw [pn]; exact f.rank
  have hE : E ≤ (P.par n).n := by rw [pn]; exact f.epoch _
  obtain ⟨a, C⟩ := root_run H f.stage.num.same.1 ok hW (hWn.trans pn.symm) hE hN rk (events := fun _ => 0) (file := fun _ => 0) fun m => by simp
  rw [pn, pS, he] at C
  set K := (14 ^ e + c₀) * lg n ^ (e + k₀) with hK
  have k1 : (2 * bits n) ^ e ≤ K := (bits_pow n e).trans (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right lg1 (Nat.le_add_right _ _)))
  have k2 : c₀ * lg n ^ k₀ ≤ K := Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_right lg1 (Nat.le_add_left _ _))
  have files : ∀ m, ∑ i ∈ Finset.range m, file i ≤ K * m ∧ ∑ i ∈ Finset.range m, events i ≤ K * m := fun m => ⟨(hf m).1.trans (Nat.mul_le_mul_right _ k2), (hf m).2.trans (Nat.mul_le_mul_right _ k2)⟩
  refine ⟨?_, fun i hi => ?_⟩
  · by_cases hP : P.side = .wide
    · have J : P.J n = P.S n := by unfold Plan.J Plan.S; rw [hP]
      have Ep : P.Ep n = 1 := by unfold Plan.Ep; rw [hP]
      refine ⟨⟨E, fun k => ((rootRun (rootMaker Φ (P.par n) o (P.stage n B)) (rootSpec Ψ (P.par n) z (P.stage n B)) W a E N (fun _ => 0) fun _ => 0).epoch k).free, events, file⟩, ⟨rfl, ⟨rfl, rfl⟩, fun k => ⟨rfl, rfl, rfl, rfl⟩⟩, fun k => ?_, files⟩
      rw [J, Ep, ← stage_q P n B]
      refine ((C.epochs k).mono k1).narrow ?_
      have := wide n (by omega) hP
      show n + E ≤ _
      omega
    · obtain ⟨c1, c2, c3⟩ := stage_nums hP (B := B) f.par.one.2.1
      rw [c1, c2, c3] at C
      exact ⟨rootRun (rootMaker Φ (P.par n) o (P.stage n B)) (rootSpec Ψ (P.par n) z (P.stage n B)) W a E N events file, ⟨rfl, ⟨rfl, rfl⟩, fun k => ⟨rfl, rfl, rfl, rfl⟩⟩, fun k => (C.epochs k).mono k1, files⟩
  · have hi' : (i + 1) * E ≤ W.es.length := (Nat.mul_le_mul_right _ (by omega)).trans hN
    have ei : R.epoch i = rootEpoch (rootMaker Φ (P.par n) o (P.stage n B)) (rootSpec Ψ (P.par n) z (P.stage n B)) W noAccounts E i := by
      show rootEpoch _ _ _ _ _ (min i N) = _; rw [min_eq_left hi]
    rw [ei]
    have s := fun t (ht : t ≤ E) x j h1 h2 h3 => root_shows H ok hW (hWn.trans pn.symm) hE hi' rk ht (x := x) (j := j) h1 h2 h3
    obtain ⟨-, s1, s2⟩ := s 0 (Nat.zero_le _) 0 0 le_rfl le_rfl (Int.natCast_nonneg _)
    exact ⟨s1, s2.trans (by rw [hWn]), fun t ht x j h1 h2 h3 => (s t ht x j h1 h2 (by rw [hWn]; exact h3)).1⟩

/-! ### RIGHT -/

/-- **E3 for `1/3 < α < 1/2`**, spelled out.  `S = ⌈n^α⌉`, `R = ⌈n/S²⌉`, `J_* = ⌈√(S/R)⌉`; the outermost step is `Stage.right`: threshold and period `J_*`, `J_0` groups at a high layer, two groups at the low crossing, and above it the whole interior with at most `B` large steps.  The price of a layer of a small high cell is `⌈√(n/S)⌉` (`Few.right_history`), and an epoch has `S R` events. -/
theorem right_run {B : ℕ} {Φ : Step} {Ψ : Sense Φ} (Q : Ind.Parts B Φ Ψ) {α s : ℚ} (h1 : 1 / 3 < α ∧ α < 1 / 2) (h2 : 0 < s ∧ s ≤ 1 / 10) (h3 : (s : ℝ) ≤ (tee α - 1) / 10) (hB : 100 < B * ((1 - 2 * (α : ℝ)) * (s : ℝ) ^ 2)) (c₀ k₀ : ℕ) :
    ∃ c k n₀ : ℕ, 1 ≤ c ∧ ∀ n, n₀ ≤ n → ∀ (o : Maker) (z : Spec o) (W : Truth) (N : ℕ) (events file : ℕ → ℕ), W.Ok B → W.n = n → let S := sS α n; let R := sR α n; let Js := ⌈√((S : ℝ) / R)⌉₊; let E := S * R
      let p : Par := ⟨n, S, R, sF α s n, sd s, fun i => sJ α s i n, ⌈√((n : ℝ) / S)⌉₊⟩; let st := Stage.right p Js B
      (N + 1) * E ≤ W.es.length → (∀ m, ∑ i ∈ Finset.range m, file i ≤ c₀ * lg n ^ k₀ * m ∧ ∑ i ∈ Finset.range m, events i ≤ c₀ * lg n ^ k₀ * m) →
      ∃ A, Same A (rootRun (rootMaker Φ p o st) (rootSpec Ψ p z st) W (fun _ => noAccounts) E N events file) ∧ A.Claims n S Js (Js + sF α s n ^ 3 * sJ α s 0 n) ⌈√((n : ℝ) / S)⌉₊ (c * lg n ^ k) := by
  obtain ⟨c, k, n₀, hc, h⟩ := plan_run Q (P := ⟨.right, α, s⟩) ⟨h1, h2, h3⟩ (fun h => by cases h) (by show 1 < (B : ℝ) * ((1 - 2 * (α : ℝ)) * ((s : ℝ) ^ 2 / 100)); linarith) c₀ k₀
  exact ⟨c, k, n₀, hc, fun n hn o z W N events file hW hWn => by
    intro S R Js E p st hN hf
    exact (h n hn o z W N events file hW hWn hN hf).1⟩

/-! ### The whole curve -/

/-- `rates`, and three facts on the length `E` of an epoch, for any power `j` of the logarithm: `1 ≤ E ≤ n` and `n lg^j n ≤ L n^a E`, so that walking once through the file in every epoch is free.

**The curve `max (1 - 2a, (1-a)/2)` from the parts of one step**: for every `0 < a ≤ 1` and `ε > 0` there are a plan `P` and a bound `B₀` such that, for programs `Φ` with the parts for some `B ≥ B₀` and all large `n`, on every history with the dense sample:
the first setup and the first `m` assignments cost `≲ n^(1+ε) + m n^a`, a query at any date of the first `N + 1` epochs returns the score of the file and costs `≲ n^(curve a + ε)`, and one epoch costs `≲ n^(1+ε)`. -/
theorem rates_full {a ε : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 < ε) : ∃ (P : Plan) (B₀ : ℕ), P.Ok ∧ ∀ B, B₀ ≤ B → ∀ {Φ : Step} {Ψ : Sense Φ}, Ind.Parts B Φ Ψ → ∀ c₀ k₀ j₀ : ℕ, ∃ (C L : ℝ) (c k n₀ : ℕ), 0 < C ∧ 1 ≤ c ∧ 0 < L ∧ ∀ n, n₀ ≤ n →
    (1 ≤ P.E (c * lg n ^ k) n ∧ P.E (c * lg n ^ k) n ≤ n ∧ (n : ℝ) * lg n ^ j₀ ≤ L * (n : ℝ) ^ a * P.E (c * lg n ^ k) n) ∧
    ∀ (o : Maker) (z : Spec o) (W : Truth) (N : ℕ) (events file : ℕ → ℕ), W.Ok B → W.n = n → let E := P.E (c * lg n ^ k) n; (N + 1) * E ≤ W.es.length →
      (∀ m, ∑ i ∈ Finset.range m, file i ≤ c₀ * lg n ^ k₀ * m ∧ ∑ i ∈ Finset.range m, events i ≤ c₀ * lg n ^ k₀ * m) → let R := P.run Ψ B n z W E N events file
      (∀ m : ℕ, (((R.epoch 0).build + R.assign m : ℕ) : ℝ) ≤ C * ((n : ℝ) ^ (1 + ε) + m * (n : ℝ) ^ a)) ∧
      (∀ t < (N + 1) * E, ∀ x j, 0 ≤ x → x ≤ j → j ≤ (n : ℤ) → (R.ask t x j).val = (rootPlace W 0).score W t x j ∧ ((R.ask t x j).cost : ℝ) ≤ C * (n : ℝ) ^ (curve a + ε)) ∧
      ∀ i, (((R.epoch i).build + ∑ t ∈ Finset.range R.E, (R.epoch i).event t : ℕ) : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) := by
  obtain ⟨P, h1, h2, h3, h7, x, h4, h5, h6⟩ := plan_exists ha ha' hε
  have d0 : 0 < P.depth := by
    unfold Plan.Ok at h1
    unfold Plan.depth
    cases hP : P.side with
    | left =>
      rw [hP] at h1
      have q2 : (P.α : ℝ) ≤ 1 / 3 := by have : ((P.α : ℚ) : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) := by exact_mod_cast h1.1.2
                                        push_cast at this; exact this
      have q3 : (0 : ℝ) < P.s := by exact_mod_cast h1.2.1.1
      exact mul_pos (by linarith) (by positivity)
    | right =>
      rw [hP] at h1
      have q2 : (P.α : ℝ) < 1 / 2 := by have : ((P.α : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h1.1.2
                                        push_cast at this; exact this
      have q3 : (0 : ℝ) < P.s := by exact_mod_cast h1.2.1.1
      exact mul_pos (by linarith) (by positivity)
    | wide => norm_num
  refine ⟨P, ⌈1 / P.depth⌉₊ + 1, h1, fun B hB Φ Ψ Q c₀ k₀ j₀ => ?_⟩
  have hB' : 1 < B * P.depth := by
    have b1 : (1 / P.depth : ℝ) ≤ ⌈1 / P.depth⌉₊ := Nat.le_ceil _
    have b2 : ((⌈1 / P.depth⌉₊ + 1 : ℕ) : ℝ) ≤ B := by exact_mod_cast hB
    push_cast at b2
    rw [← div_lt_iff₀ d0]; linarith
  obtain ⟨c, k, n₁, hc, run⟩ := plan_run Q h1 h7 hB' c₀ k₀
  obtain ⟨D, d1, n₂, d2, d3⟩ := h6 c k hc
  obtain ⟨C, n₃, hC, out⟩ := outer_of h3 h2 ha' hε h4 h5 hc d1 d2 d3
  obtain ⟨n₄, a4, fits⟩ := plan_ok h1 hB' (c := 2) le_rfl 0
  obtain ⟨L, L0, lg0⟩ := lg_small (k + j₀) (show 0 < a - P.α by linarith)
  have c0 : (0 : ℝ) < c := by exact_mod_cast hc
  refine ⟨C, 4 * c * D * L, c, k, max (max (max n₁ n₂) n₃) n₄, hC, hc, by positivity, fun n hn => ⟨?_, fun o z W N events file hW hWn => ?_⟩⟩
  · have f := d3 n (by omega)
    have hn1 : 1 ≤ n := (fits n (by omega)).n1
    have n0 := cast_pos' hn1
    refine ⟨f.E1, (fits n (by omega)).epoch _, ?_⟩
    have e1 : (n : ℝ) ≤ 4 * (c * lg n ^ k) * (P.S n * P.E (c * lg n ^ k) n) := by exact_mod_cast f.full
    calc (n : ℝ) * lg n ^ j₀ ≤ 4 * (c * lg n ^ k) * (P.S n * P.E (c * lg n ^ k) n) * lg n ^ j₀ := mul_le_mul_of_nonneg_right e1 (by positivity)
      _ = 4 * c * (lg n : ℝ) ^ (k + j₀) * P.S n * P.E (c * lg n ^ k) n := by rw [pow_add]; ring
      _ ≤ 4 * c * (L * (n : ℝ) ^ (a - P.α)) * (D * (n : ℝ) ^ (P.α : ℝ)) * P.E (c * lg n ^ k) n := by
        gcongr
        · exact lg0 n hn1
        · exact f.S
      _ = 4 * c * D * L * ((n : ℝ) ^ (a - P.α) * (n : ℝ) ^ (P.α : ℝ)) * P.E (c * lg n ^ k) n := by ring
      _ = _ := by rw [← Real.rpow_add n0, sub_add_cancel]
  intro E hN hf R
  obtain ⟨⟨A, S, claims⟩, scores⟩ := run n (by omega) o z W N events file hW hWn hN hf
  obtain ⟨o1, o2, o3⟩ := out n (by omega) A S.E claims
  have eA : ∀ m, A.assign m = R.assign m := fun m => by
    have e1 : ∀ k, (A.epoch k).build = (R.epoch k).build := fun k => (S.epoch k).2.1
    have e2 : ∀ k, (A.epoch k).event = (R.epoch k).event := fun k => (S.epoch k).2.2.1
    simp only [Run.assign, Run.work, Run.date, S.file.1, S.file.2, S.E, e1, e2]
    rfl
  have eQ : ∀ t x j, A.ask t x j = R.ask t x j := fun t x j => by unfold Run.ask; rw [S.E, (S.epoch _).2.2.2]
  refine ⟨fun m => by rw [← eA, ← (S.epoch 0).2.1]; exact o1 m, fun t ht x j j1 j2 j3 => ?_, fun i => by rw [← (S.epoch i).2.1, ← (S.epoch i).2.2.1, ← S.E]; exact o3 i⟩
  have E1 : 0 < E := by
    rcases Nat.eq_zero_or_pos E with h | h
    · rw [h] at ht; omega
    · exact h
  have hi : t / E ≤ N := Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul E1).2 ht)
  obtain ⟨s1, s2, s3⟩ := scores (t / E) hi
  have q := o2 t x j
  have eE : A.E = E := S.E
  dsimp only at q
  rw [(S.epoch _).1, eE, s1, s2, eQ] at q
  obtain ⟨v, w⟩ := q j1 j2 j3
  refine ⟨v.trans ?_, w⟩
  rw [s3 _ (Nat.mod_lt _ E1).le x j j1 j2 j3, Nat.mul_comm, Nat.div_add_mod]

/-- **The curve `max (1 - 2a, (1-a)/2)` from the parts of one step**: for every `0 < a ≤ 1` and `ε > 0` there are a plan `P` and a bound `B₀` such that, for programs `Φ` with the parts for some `B ≥ B₀` and all large `n`, on every history with the dense sample:
the first setup and the first `m` assignments cost `≲ n^(1+ε) + m n^a`, a query at any date of the first `N + 1` epochs returns the score of the file and costs `≲ n^(curve a + ε)`, and one epoch costs `≲ n^(1+ε)`. -/
theorem rates {a ε : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 < ε) : ∃ (P : Plan) (B₀ : ℕ), P.Ok ∧ ∀ B, B₀ ≤ B → ∀ {Φ : Step} {Ψ : Sense Φ}, Ind.Parts B Φ Ψ → ∀ c₀ k₀ : ℕ, ∃ (C : ℝ) (c k n₀ : ℕ), 0 < C ∧ 1 ≤ c ∧ ∀ n, n₀ ≤ n →
    ∀ (o : Maker) (z : Spec o) (W : Truth) (N : ℕ) (events file : ℕ → ℕ), W.Ok B → W.n = n → let E := P.E (c * lg n ^ k) n; (N + 1) * E ≤ W.es.length →
      (∀ m, ∑ i ∈ Finset.range m, file i ≤ c₀ * lg n ^ k₀ * m ∧ ∑ i ∈ Finset.range m, events i ≤ c₀ * lg n ^ k₀ * m) → let R := P.run Ψ B n z W E N events file
      (∀ m : ℕ, (((R.epoch 0).build + R.assign m : ℕ) : ℝ) ≤ C * ((n : ℝ) ^ (1 + ε) + m * (n : ℝ) ^ a)) ∧
      (∀ t < (N + 1) * E, ∀ x j, 0 ≤ x → x ≤ j → j ≤ (n : ℤ) → (R.ask t x j).val = (rootPlace W 0).score W t x j ∧ ((R.ask t x j).cost : ℝ) ≤ C * (n : ℝ) ^ (curve a + ε)) ∧
      ∀ i, (((R.epoch i).build + ∑ t ∈ Finset.range R.E, (R.epoch i).event t : ℕ) : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) := by
  obtain ⟨P, B₀, h1, h⟩ := rates_full ha ha' hε
  refine ⟨P, B₀, h1, fun B hB Φ Ψ Q c₀ k₀ => ?_⟩
  obtain ⟨C, _, c, k, n₀, hC, hc, _, h'⟩ := h B hB Q c₀ k₀ 0
  exact ⟨C, c, k, n₀, hC, hc, fun n hn => (h' n hn).2⟩

end RangeLIS.Curve.Rates
