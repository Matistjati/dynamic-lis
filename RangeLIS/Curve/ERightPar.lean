import RangeLIS.Curve.IRoot
import RangeLIS.Curve.EProofOuter
import RangeLIS.Curve.ERightStatements

/-!
# E1–E4: the numbers of a plan as the parameters of the induction

**Paper:** `lem:query`, `lem:assignments`, `sec:left`, `lem:pick`, `lem:right`.

* `Plan.par`, `Plan.stage`: `Par` and the place of the outermost group: `Stage.right` with `J_* = ⌈√(S/R)⌉` for `1/3 < α < 1/2`, `Stage.left` else.
  For `1/2 ≤ α` no crossing is large; the powers `F`, `J_0`, `J_1` then only have to satisfy (23a).
* `Plan.depth`: `F ≍ n^depth`; `B depth > 1` gives `n < F^B`, so `B` is also a bound for the number of large steps.
* **`plan_ok`**: for every power of the logarithm as slack and all large `n`: `Par.Ok`, `Stage.Ok`, `n < F^B`, `2 n ≤ S² F^B` and `E ≤ n`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Rates

open DynLIS.CubeOuter (lg)
open RangeLIS.Curve.Ind (Par Stage)

/-- `⌈n^e⌉`. -/
noncomputable def up (e : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) ^ e⌉₊

namespace Plan

variable (P : Plan)

/-- **The parameters of the induction for a plan.** -/
noncomputable def par (n : ℕ) : Par :=
  match P.side with
  | .wide => ⟨n, sS P.α n, sR P.α n, up (1 / 1000) n, 1, fun i => if i = 0 then up (1 / 100) n else up (1 / 200) n, P.q n⟩
  | _ => ⟨n, sS P.α n, sR P.α n, sF P.α P.s n, sd P.s, fun i => sJ P.α P.s i n, P.q n⟩

/-- **The place of the outermost group**, with at most `h` large steps. -/
noncomputable def stage (n h : ℕ) : Stage :=
  match P.side with
  | .right => Stage.right (P.par n) (sJs P.α n) h
  | _ => Stage.left (P.par n) h

/-- `F ≍ n^depth`. -/
noncomputable def depth : ℝ :=
  match P.side with
  | .wide => 1 / 1000
  | _ => (1 - 2 * P.α) * ((P.s : ℝ) ^ 2 / 100)

end Plan

theorem up_pow {e : ℝ} (he : 0 ≤ e) : Pw (fun n => up e n) e := (Pw.self e).ceil he

theorem one_le_up {e : ℝ} {n : ℕ} (hn : 1 ≤ n) : 1 ≤ up e n := Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos (cast_pos' hn) _)

/-- `f ≪ g` for natural numbers, with any power of the logarithm. -/
theorem Ll.nat {f g : ℕ → ℕ} (h : Ll (fun n => f n) fun n => g n) (c k : ℕ) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → c * lg n ^ k * f n ≤ g n := by
  obtain ⟨n₀, h0, h1⟩ := h.large (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _) c k
  exact ⟨n₀, h0, fun n hn => by exact_mod_cast h1 n hn⟩

variable {α s : ℝ}

/-- `S ≤ n`. -/
theorem S_le (h : α ≤ 1) {n : ℕ} (hn : 1 ≤ n) : sS α n ≤ n := by
  refine Nat.ceil_le.2 ?_
  calc (n : ℝ) ^ α ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) h
    _ = n := Real.rpow_one _

/-- D3, with the factor 2 for the records that come in the life of the root: `2 R ≤ J_d^d` for large `n`. -/
theorem root_twice (hα : 0 < α) (h2 : α < 1 / 2) (hs : 0 < s) (hs' : s ≤ 1 / 10) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → 2 * sR α n ≤ sJ α s (sd s) n ^ sd s := by
  have hρ : 0 < 1 - 2 * α := by linarith
  have h3 := J_exp hs hs' le_rfl
  obtain ⟨-, h4, -⟩ := sd_spec hs hs'
  have h5 : (1 : ℝ) < (3 * s - (sd s : ℕ) * s ^ 2 / 4) * (sd s : ℕ) := by nlinarith [Nat.cast_nonneg (α := ℝ) (sd s)]
  have l : Ll (fun n => (sR α n : ℝ)) fun n => ((sJ α s (sd s) n ^ sd s : ℕ) : ℝ) := by
    refine (R_pow hα.le h2.le).ll (((J_pow hα.le h2.le hs hs' le_rfl).pow (sd s)).congr rfl fun n => by push_cast; rfl) ?_
    rw [mul_assoc]
    nlinarith [mul_lt_mul_of_pos_left h5 hρ]
  obtain ⟨n₀, h0, h1⟩ := l.nat 2 0
  exact ⟨n₀, h0, fun n hn => by have := h1 n hn; rwa [pow_zero, mul_one] at this⟩

/-- `S R ≪ n`. -/
theorem epoch_small (hα : 0 < α) (h2 : α < 1 / 2) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → sS α n * sR α n ≤ n := by
  have l : Ll (fun n => ((sS α n * sR α n : ℕ) : ℝ)) fun n => (n : ℝ) :=
    (((S_pow hα.le).mul (R_pow hα.le h2.le)).congr rfl fun n => by push_cast; rfl).ll Pw.id (by linarith)
  obtain ⟨n₀, h0, h1⟩ := l.nat (f := fun n => sS α n * sR α n) (g := fun n => n) 1 0
  exact ⟨n₀, h0, fun n hn => by have := h1 n hn; rwa [pow_zero, one_mul, one_mul] at this⟩

/-- `n < F^B`. -/
theorem deep_of {f : ℕ → ℕ} {e : ℝ} (hf : Pw (fun n => (f n : ℝ)) e) {B : ℕ} (hB : 1 < B * e) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → 2 * n ≤ f n ^ B := by
  have l : Ll (fun n => (n : ℝ)) fun n => ((f n ^ B : ℕ) : ℝ) :=
    Pw.id.ll ((hf.pow B).congr rfl fun n => by push_cast; rfl) (by rw [mul_comm]; exact hB)
  obtain ⟨n₀, h0, h1⟩ := l.nat (f := fun n => n) (g := fun n => f n ^ B) 2 0
  exact ⟨n₀, h0, fun n hn => by have := h1 n hn; rwa [pow_zero, mul_one] at this⟩

/-- **What the induction needs of the numbers of a plan**, with the slack `c`. -/
structure Plan.Fits (P : Plan) (B c n : ℕ) : Prop where
  n1 : 1 ≤ n
  par : (P.par n).Ok c
  stage : (P.stage n B).Ok (P.par n) c
  deep : n < (P.par n).F ^ B
  rank : 2 * n ≤ (P.par n).S ^ 2 * (P.par n).F ^ B
  epoch : ∀ M, P.E M n ≤ n

/-- LEFT and CENTER, RIGHT: the interior is the same. -/
theorem base_ok {P : Plan} (hw : P.side ≠ .wide) (h0 : 0 < (P.α : ℝ)) (h2 : (P.α : ℝ) < 1 / 2) (hs : 0 < (P.s : ℝ)) (hs' : (P.s : ℝ) ≤ 1 / 10) (ht : 3 * (P.s : ℝ) + (P.s : ℝ) ^ 2 / 100 < tee P.α)
    (hq : ∀ n, 2 ≤ n → min n (2 * sS P.α n ^ 2) ≤ sS P.α n * P.q n ^ 2) {B : ℕ} (hB : 1 < B * P.depth) (c k : ℕ) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → P.par n = ⟨n, sS P.α n, sR P.α n, sF P.α P.s n, sd P.s, fun i => sJ P.α P.s i n, P.q n⟩ ∧ (P.par n).Ok (c * lg n ^ k) ∧ n < (P.par n).F ^ B ∧ 2 * n ≤ (P.par n).S ^ 2 * (P.par n).F ^ B ∧ ∀ M, P.E M n ≤ n := by
  have e : ∀ n, P.par n = ⟨n, sS P.α n, sR P.α n, sF P.α P.s n, sd P.s, fun i => sJ P.α P.s i n, P.q n⟩ := fun n => by
    unfold Plan.par; cases h : P.side <;> first | rfl | exact absurd h hw
  have d : P.depth = (1 - 2 * P.α) * ((P.s : ℝ) ^ 2 / 100) := by unfold Plan.depth; cases h : P.side <;> first | rfl | exact absurd h hw
  have hE : ∀ M n, P.E M n = sS P.α n * sR P.α n := fun M n => by unfold Plan.E; cases h : P.side <;> first | rfl | exact absurd h hw
  obtain ⟨n₁, a1, b1⟩ := (gaps h0 h2 hs hs' ht).large c k
  obtain ⟨n₂, a2, b2⟩ := root_twice h0 h2 hs hs'
  obtain ⟨n₃, a3, b3⟩ := epoch_small h0 h2
  obtain ⟨n₄, a4, b4⟩ := deep_of (F_pow (s := P.s) h0.le h2.le) (by rw [← d]; exact hB)
  refine ⟨max 2 (max (max n₁ n₂) (max n₃ n₄)), by omega, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have b4 := b4 n (by omega)
  rw [e n]
  obtain ⟨x1, x2, x3, x4⟩ := b1 n (by omega)
  refine ⟨rfl, ⟨⟨one_le_S hn1, one_le_F hn1, fun i => one_le_J hn1 i, S_le (by linarith) hn1⟩, x1, x2, x3, x4, b2 n (by omega), n_le hn1, hq n (by omega)⟩, ?_, ?_, fun M => ?_⟩
  · show n < sF P.α P.s n ^ B; omega
  · exact b4.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (one_le_S hn1)))
  · rw [hE]; exact b3 n (by omega)

/-- **The numbers of every plan fit**: LEFT and CENTER, RIGHT, and `1/2 ≤ α`. -/
theorem plan_ok {P : Plan} (hO : P.Ok) {B : ℕ} (hB : 1 < B * P.depth) {c : ℕ} (hc : 2 ≤ c) (k : ℕ) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → P.Fits B (c * lg n ^ k) n := by
  have two : ∀ n, 2 ≤ c * lg n ^ k := fun n => hc.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  cases hP : P.side with
  | left =>
    unfold Plan.Ok at hO; rw [hP] at hO
    obtain ⟨⟨p1, p2⟩, ⟨p3, p4⟩, p5⟩ := hO
    have q1 : (0 : ℝ) < P.α := by exact_mod_cast p1
    have q2 : (P.α : ℝ) ≤ 1 / 3 := by have : ((P.α : ℚ) : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) := by exact_mod_cast p2
                                      push_cast at this; exact this
    have q3 : (0 : ℝ) < P.s := by exact_mod_cast p3
    have q4 : (P.s : ℝ) ≤ 1 / 10 := by have : ((P.s : ℚ) : ℝ) ≤ ((1 / 10 : ℚ) : ℝ) := by exact_mod_cast p4
                                       push_cast at this; exact this
    have eq : ∀ n, P.q n = sS P.α n := fun n => by unfold Plan.q; rw [hP]
    obtain ⟨n₀, h0, h1⟩ := base_ok (by rw [hP]; simp) q1 (by linarith) q3 q4 (by nlinarith) (fun n hn => by
      rw [eq]
      have h2 : 2 ≤ sS P.α n := by
        have : (1 : ℝ) < sS P.α n := lt_of_lt_of_le (Real.one_lt_rpow (by exact_mod_cast hn) q1) (Nat.le_ceil _)
        exact_mod_cast this
      exact (min_le_right _ _).trans (Nat.mul_le_mul_right _ h2)) hB c k
    refine ⟨n₀, h0, fun n hn => ?_⟩
    obtain ⟨e, a1, a2, a3, a4⟩ := h1 n hn
    refine ⟨by omega, a1, ?_, a2, a3, a4⟩
    unfold Plan.stage; rw [hP]
    exact Ind.left_ok a1 (two n) B
  | right =>
    unfold Plan.Ok at hO; rw [hP] at hO
    obtain ⟨⟨p1, p2⟩, ⟨p3, p4⟩, p5⟩ := hO
    have q1 : 1 / 3 < (P.α : ℝ) := by have : ((1 / 3 : ℚ) : ℝ) < ((P.α : ℚ) : ℝ) := by exact_mod_cast p1
                                      push_cast at this; exact this
    have q2 : (P.α : ℝ) < 1 / 2 := by have : ((P.α : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast p2
                                      push_cast at this; exact this
    have q3 : (0 : ℝ) < P.s := by exact_mod_cast p3
    have q4 : (P.s : ℝ) ≤ 1 / 10 := by have : ((P.s : ℚ) : ℝ) ≤ ((1 / 10 : ℚ) : ℝ) := by exact_mod_cast p4
                                       push_cast at this; exact this
    obtain ⟨r0, r1, r2, -⟩ := right_powers q1 q2 q3 q4 p5
    have eq : ∀ n, P.q n = ⌈√((n : ℝ) / sS P.α n)⌉₊ := fun n => by unfold Plan.q; rw [hP]
    obtain ⟨n₀, h0, h1⟩ := base_ok (by rw [hP]; simp) (by linarith) q2 q3 q4 r0 (fun n hn => by
      rw [eq]; exact (min_le_left _ _).trans (Few.root_price (one_le_S (by omega)))) hB c k
    obtain ⟨n₁, -, h2⟩ := Ll.nat (f := fun n => sF P.α P.s n ^ 3 * sJ P.α P.s 0 n) (g := sJs P.α) (by simpa only [Nat.cast_mul, Nat.cast_pow] using r1) c k
    obtain ⟨n₂, -, h3⟩ := Ll.nat (f := sJs P.α) (g := sS P.α) r2 c k
    refine ⟨max n₀ (max n₁ n₂), by omega, fun n hn => ?_⟩
    obtain ⟨e, a1, a2, a3, a4⟩ := h1 n (by omega)
    refine ⟨by omega, a1, ?_, a2, a3, a4⟩
    unfold Plan.stage; rw [hP]
    exact Ind.right_stage a1 (two n) (by rw [e]; exact h2 n (by omega)) (by rw [e]; exact h3 n (by omega)) B
  | wide =>
    unfold Plan.Ok at hO; rw [hP] at hO
    obtain ⟨p1, p2⟩ := hO
    have q1 : 1 / 2 ≤ (P.α : ℝ) := by have : ((1 / 2 : ℚ) : ℝ) ≤ ((P.α : ℚ) : ℝ) := by exact_mod_cast p1
                                      push_cast at this; exact this
    have q2 : (P.α : ℝ) ≤ 1 := by exact_mod_cast p2
    have e : ∀ n, P.par n = ⟨n, sS P.α n, sR P.α n, up (1 / 1000) n, 1, fun i => if i = 0 then up (1 / 100) n else up (1 / 200) n, P.q n⟩ := fun n => by unfold Plan.par; rw [hP]
    have eq : ∀ n, P.q n = ⌈√((n : ℝ) / sS P.α n)⌉₊ := fun n => by unfold Plan.q; rw [hP]
    have hd : P.depth = 1 / 1000 := by unfold Plan.depth; rw [hP]
    have hF := up_pow (e := 1 / 1000) (by norm_num)
    have h0 := up_pow (e := 1 / 100) (by norm_num)
    have h1 := up_pow (e := 1 / 200) (by norm_num)
    obtain ⟨n₁, -, b1⟩ := Ll.nat (f := fun _ => 1) (g := up (1 / 1000)) (by simpa only [Nat.cast_one] using Pw.one.ll hF (by norm_num)) c k
    obtain ⟨n₂, -, b2⟩ := Ll.nat (f := fun n => up (1 / 1000) n ^ 2) (g := up (1 / 200)) (by simpa only [Nat.cast_pow] using (hF.pow 2).ll h1 (by norm_num)) c k
    obtain ⟨n₃, -, b3⟩ := Ll.nat (f := fun n => up (1 / 1000) n ^ 4 * up (1 / 200) n) (g := up (1 / 100)) (by simpa only [Nat.cast_mul, Nat.cast_pow] using ((hF.pow 4).mul h1).ll h0 (by norm_num)) c k
    obtain ⟨n₄, -, b4⟩ := Ll.nat (f := fun n => up (1 / 1000) n * up (1 / 100) n) (g := sS P.α) (by simpa only [Nat.cast_mul] using (hF.mul h0).ll (S_pow (by linarith)) (by linarith)) c k
    obtain ⟨n₅, -, b5⟩ := deep_of hF (B := B) (by rw [← hd]; exact hB)
    refine ⟨max 1 (max (max n₁ n₂) (max (max n₃ n₄) n₅)), by omega, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := by omega
    have S1 := one_le_S (α := P.α) hn1
    have b1 := b1 n (by omega)
    have b2 := b2 n (by omega)
    have F1 := one_le_up (e := 1 / 1000) hn1
    rw [mul_one] at b1
    have ok : (P.par n).Ok (c * lg n ^ k) := by
      rw [e n]
      refine ⟨⟨S1, F1, fun i => ?_, S_le q2 hn1⟩, b1, b2, fun i hi => ?_, b4 n (by omega), ?_, n_le hn1, ?_⟩
      · dsimp only; split_ifs <;> exact one_le_up hn1
      · obtain rfl : i = 0 := by dsimp only at hi; omega
        exact b3 n (by omega)
      · show 2 * sR P.α n ≤ up (1 / 200) n ^ 1
        rw [R_wide q1 hn1, pow_one, Nat.mul_one]
        exact (two n).trans ((Nat.le_mul_of_pos_right _ (Nat.pow_pos F1)).trans b2)
      · show min n _ ≤ sS P.α n * P.q n ^ 2
        rw [eq]; exact (min_le_left _ _).trans (Few.root_price S1)
    have b5 := b5 n (by omega)
    refine ⟨hn1, ok, ?_, by rw [e n]; show n < up (1 / 1000) n ^ B; omega, by rw [e n]; exact b5.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos S1)), fun M => ?_⟩
    · unfold Plan.stage; rw [hP]
      exact Ind.left_ok ok (two n) B
    · unfold Plan.E; rw [hP]
      refine (min_le_right _ _).trans (Nat.ceil_le.2 (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast S1)))

end RangeLIS.Curve.Rates
