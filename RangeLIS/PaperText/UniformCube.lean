import RangeLIS.PaperText.UniformAt
import RangeLIS.PaperText.UniformAtSum
import RangeLIS.PaperText.UniformRun
import RangeLIS.PaperText.YGrowConst

/-!
# Theorem 1.1 of paper 1 and `thm:cube-amortised` for one program that computes its parameters

| Text | here |
|---|---|
| Theorem 1.1 of paper 1 | **`thm_cube_uniform`** |
| `thm:cube-amortised` | **`thm_cube_amortised_uniform`** |

The statements are those of `thm_cube_text` and `thm_cube_amortised_text`, with the program of `UniformRun.lean`, and with one row of `m ≥ K log² n` fair random bits, of which the program reads the first ones.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube.Uniform

open RangeLIS.PaperText RangeLIS.PaperText.Cube Steps RangeLIS.PaperText.Uni
open DynLIS.CubeOuter (lg)

variable {q n U : ℕ}

/-- The numbers of the old program from the stream. -/
noncomputable def coins (q n U : ℕ) (w : GrowList.Bits) : Coins (cubePar n U).M (q * lg n) := coinsU _ _ (bits (cubePar n U).M) w

/-! ## The new program is the old one, with the computed parameters -/

theorem preWG_eq (c : Par) (hS : 1 ≤ c.S) (Q τ : ℕ) (hτ : Enough c τ) (w : GrowList.Bits) (a : Array (Option ℤ)) : preWG c hS Q τ hτ (bits c.M) (rowH c) (2 ^ rowH c) w a = (do
    let x ← drawS (coinsU c.M Q (bits c.M) w) (bits c.M)
    let T ← initW (bdU c hS Q τ hτ) (jbU c hS Q τ hτ) (rndOf Q x) a
    return (x, T)) := by
  simp only [preWG, initU_eq, drawU_eq]

theorem preTG_eq (c : Par) (hS : 1 ≤ c.S) (Q τ : ℕ) (hτ : Enough c τ) (w : GrowList.Bits) (a : Array (Option ℤ)) : preTG c hS Q τ hτ (bits c.M) w a = (do
    let x ← drawS (coinsU c.M Q (bits c.M) w) (bits c.M)
    let T ← initT (bdU c hS Q τ hτ) (rndOf Q x) a
    return (x, T)) := by
  simp only [preTG, drawU_eq]

theorem preU_eq (κ : Price) (q U : ℕ) (hn : 1 ≤ n) (w : GrowList.Bits) (a : Array (Option ℤ)) :
    let old := Whole.cubePreW partsT (cubePar n U) (cubePar_one n U) (q * lg n) (coins q n U w) a
    (preU κ q U hn w a).val.2 = old.val ∧ (preU κ q U hn w a).cost = (numsT κ.k κ.e q n U).cost + old.cost := by
  have key : ∀ (k : Params) (hk : IsParams q n U k) (h : _ = _), (cast h (preWG ⟨n, U, k.S⟩ (one_le hk) k.Q k.τ (enough hk) k.b k.h k.p w a) : Steps (Whole.CubeStateW partsT (cubePar n U) (cubePar_one n U) (q * lg n))) =
      Whole.cubePreW partsT (cubePar n U) (cubePar_one n U) (q * lg n) (coins q n U w) a := by
    intro k hk h
    obtain ⟨S, Q, b, N, g, τ, hh, p⟩ := k
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := id hk
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8; subst h1 h2 h3 h6 h7 h8
    exact preWG_eq (cubePar n U) (cubePar_one n U) (q * lg n) _ (enough hk) w a
  have k := key _ (numsT_spec κ q U hn).1
  exact ⟨congrArg Steps.val (k _), congrArg (fun s : Steps _ => (numsT κ.k κ.e q n U).cost + (s.cost + 0)) (k _)⟩

theorem preA_eq (κ : Price) (q U : ℕ) (hn : 1 ≤ n) (w : GrowList.Bits) (a : Array (Option ℤ)) :
    let old := Whole.cubePre partsT (cubePar n U) (cubePar_one n U) (q * lg n) (coins q n U w) a
    (preA κ q U hn w a).val.2 = old.val ∧ (preA κ q U hn w a).cost = (numsT κ.k κ.e q n U).cost + old.cost := by
  have key : ∀ (k : Params) (hk : IsParams q n U k) (h : _ = _), (cast h (preTG ⟨n, U, k.S⟩ (one_le hk) k.Q k.τ (enough hk) k.b w a) : Steps (Whole.CubeState partsT (cubePar n U) (cubePar_one n U) (q * lg n))) =
      Whole.cubePre partsT (cubePar n U) (cubePar_one n U) (q * lg n) (coins q n U w) a := by
    intro k hk h
    obtain ⟨S, Q, b, N, g, τ⟩ := k
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id hk
    dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h6
    exact preTG_eq (cubePar n U) (cubePar_one n U) (q * lg n) _ (enough hk) w a
  have k := key _ (numsT_spec κ q U hn).1
  exact ⟨congrArg Steps.val (k _), congrArg (fun s : Steps _ => (numsT κ.k κ.e q n U).cost + (s.cost + 0)) (k _)⟩

theorem assignU_eq (k : {k : Params // IsParams q n U k}) (x : Array ℕ) (a : ℕ × ℤ) : assignU k x a = Whole.cubeAssignW partsT (cubePar n U) (cubePar_one n U) (q * lg n) x a := by
  obtain ⟨⟨S, Q, b, N, g, τ⟩, hk⟩ := k
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id hk
  dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h4 h5 h6
  rfl

theorem runU_eq (T : StU q n U) (adv : List ℕ → ℕ × ℤ) : ∀ i, runU T adv i = Whole.cubeRunW partsT (cubePar n U) (cubePar_one n U) (q * lg n) T.2 adv i
  | 0 => rfl
  | i+1 => by rw [runU, runU_eq T adv i, Whole.cubeRunW_succ]; simp only [assignU_eq]

theorem builder_eq (c : Par) (hS : 1 ≤ c.S) (Q : ℕ) (hτ : Enough c (Whole.unitCost partsT c)) : bdU c hS Q (Whole.unitCost partsT c) hτ = Whole.cubeBuilder partsT c hS Q := rfl

theorem assignTG_eq (c : Par) (hS : 1 ≤ c.S) (Q : ℕ) (hτ : Enough c (Whole.unitCost partsT c)) (N : ℕ) (x : Array ℕ) (a : ℕ × ℤ) :
    assignTG c hS Q (Whole.unitCost partsT c) hτ N x a = assignT (Whole.cubeBuilder partsT c hS Q) (rndOf Q x) N a :=
  by
    have h := builder_eq c hS Q hτ
    show assignT (bdU c hS Q (Whole.unitCost partsT c) hτ) (rndOf Q x) N a = _
    exact congrArg (fun B : Builder c Q (Whole.cubeScores partsT c hS) (Whole.cubeDict partsT c) (lgY c.Y) _ => assignT B (rndOf Q x) N a) h

theorem assignTG_heq {S Q N τ : ℕ} (hS : 1 ≤ S) (hτ : Enough ⟨n, U, S⟩ τ) (h1 : S = (cubePar n U).S) (h2 : Q = q * lg n) (h6 : τ = Whole.unitCost partsT (cubePar n U)) (x : Array ℕ) (a : ℕ × ℤ) :
    HEq (assignTG ⟨n, U, S⟩ hS Q τ hτ N x a) (assignTG (cubePar n U) (cubePar_one n U) (q * lg n) (Whole.unitCost partsT (cubePar n U)) (h6 ▸ (show (⟨n, U, S⟩ : Par) = cubePar n U by rw [h1]; rfl) ▸ hτ) N x a) := by
  subst h1 h2 h6
  exact HEq.rfl

theorem assignA_eq (k : {k : Params // IsParams q n U k}) (x : Array ℕ) (a : ℕ × ℤ) :
    assignA k x a = assignT (Whole.cubeBuilder partsT (cubePar n U) (cubePar_one n U) (q * lg n)) (rndOf (q * lg n) x) (4 * (cubePar n U).S * (q * lg n) + (cubePar n U).S + 2) a :=
  (eq_of_heq ((cast_heq _ _).trans (assignTG_heq (one_le k.2) (enough k.2) k.2.S k.2.Q k.2.τ x a))).trans
    ((assignTG_eq _ _ _ _ _ _ _).trans (congrArg (fun N => assignT (Whole.cubeBuilder partsT (cubePar n U) (cubePar_one n U) (q * lg n)) (rndOf (q * lg n) x) N a) k.2.N))

theorem cubeRun_succ (P : Whole.Parts) (c : Par) (hS : 1 ≤ c.S) (Q : ℕ) (T : Whole.CubeState P c hS Q) (adv : List ℕ → ℕ × ℤ) (i : ℕ) : Whole.cubeRun P c hS Q T adv (i+1) = (do
    let r ← Whole.cubeRun P c hS Q T adv i
    let s ← assignT (Whole.cubeBuilder P c hS Q) (rndOf Q T.1) (4 * c.S * Q + c.S + 2) (adv r.2) r.1
    return (s.1, r.2 ++ [s.2])) := by unfold Whole.cubeRun; rw [textRun]

theorem runA_eq (T : StA q n U) (adv : List ℕ → ℕ × ℤ) : ∀ i, runA T adv i = Whole.cubeRun partsT (cubePar n U) (cubePar_one n U) (q * lg n) T.2 adv i
  | 0 => rfl
  | i+1 => by rw [runA, runA_eq T adv i, cubeRun_succ]; simp only [assignA_eq]

/-! ## The random bits as one row, and the cost of the parameters -/

/-- A row of `m` bits, of which only the first `k` are read. -/
theorem Pr_row {k m : ℕ} (h : k ≤ m) {E : (Fin k → Fin 2) → Prop} {p : ℝ} (hp : p ≤ Pr E) : p ≤ Pr fun ω : Fin m → Fin 2 => E fun i => GrowList.stream ω i := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  have e := Pr_equiv (Fin.appendEquiv (α := Fin 2) k r) fun ω => E fun i => GrowList.stream ω i
  refine le_trans ?_ e.le
  have h2 := GrowList.Pr_then (Ω₂ := Fin r → Fin 2) (E := E) (G := fun u v => E fun i => GrowList.stream (Fin.append u v) i) (a := 1 - p) (b := 0) (by linarith) le_rfl fun u hu => by
    have : (fun v : Fin r → Fin 2 => E fun i => GrowList.stream (Fin.append u v) i) = fun _ => True := funext fun v => by rw [GrowList.stream_left]; exact eq_true hu
    rw [this]; unfold Pr; simp
  exact (by linarith : p ≤ 1 - (1 - p + 0)).trans h2

theorem rows_row (Q b : ℕ) (w : GrowList.Bits) : GrowList.rows Q b (fun i => w i) = fun (q : Fin Q) (i : Fin b) => w (i + b * q) := rfl

/-- The first `Q b` bits as `Q` numbers with `b` bits each. -/
theorem Pr_coins_row {M Q m : ℕ} (h : Q * bits M ≤ m) {E : Coins M Q → Prop} {p : ℝ} (hp : p ≤ Pr E) :
    p ≤ Pr fun ω : Fin m → Fin 2 => E (coinsU M Q (bits M) (GrowList.stream ω)) := by
  have e : ∀ w : GrowList.Bits, coinsU M Q (bits M) w = GrowList.rows Q (bits M) fun i => w i := fun w => (rows_row Q (bits M) w).symm
  rw [← Pr_equiv (GrowList.rows Q (bits M)) E] at hp
  have := Pr_row h hp
  simp only [← e] at this
  exact this

/-- The parameters cost `O(log(n+U))`. -/
theorem nums_log (κ : Price) (q U : ℕ) (hn : 2 ≤ n) : ((numsT κ.k κ.e q n U).cost : ℝ) ≤ (300 + 2 * κ.e) * Real.log (n + U) ∧ 1 ≤ 2 * Real.log (n + U) := by
  have h := (numsT_spec κ q U (by omega : 1 ≤ n)).2
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have e0 : (0 : ℝ) ≤ κ.e := Nat.cast_nonneg _
  have l2 : 1 / 2 ≤ Real.log n := by have := Real.log_two_gt_d9; have := Real.log_le_log (by norm_num) hn'; linarith
  have lN : Real.log n ≤ Real.log (n + U) := Real.log_le_log (by linarith) (by linarith)
  have a1 := lg_le_log hn
  have a2 := bits_le (U := U) hn
  have a3 := logs_le (U := U) hn
  have eg : (logs (cubePar n U) : ℝ) = (lgY (cubePar n U).Y : ℝ) + (Nat.log 2 (cubePar n U).M + 1) + 3 := by unfold logs; push_cast; ring
  have h' : ((numsT κ.k κ.e q n U).cost : ℝ) ≤ 6 * lg n + bits (cubePar n U).M + 8 * logs (cubePar n U) + κ.e + 4 := by exact_mod_cast h
  set L := Real.log (n + U)
  have L2 : 1 ≤ 2 * L := by linarith
  refine ⟨?_, L2⟩
  have b1 : ((numsT κ.k κ.e q n U).cost : ℝ) ≤ (300 + 2 * κ.e) * L := by
    have e1 : (κ.e : ℝ) ≤ 2 * κ.e * L := by have := mul_le_mul_of_nonneg_left L2 e0; linarith
    have e2 : (300 + 2 * (κ.e : ℝ)) * L = 300 * L + 2 * κ.e * L := by ring
    rw [e2]; linarith
  exact b1

/-- `L ≤ 2^C L^C`. -/
theorem log_pow {L : ℝ} (L2 : 1 ≤ 2 * L) {C : ℕ} (hC : 1 ≤ C) : L ≤ 2 ^ C * L ^ C := by
  rw [← mul_pow]
  calc L ≤ 2 * L := by linarith
    _ = (2 * L) ^ 1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ L2 hC

/-- They cost less than the rest of preprocessing. -/
theorem nums_le (κ : Price) (q U : ℕ) (hn : 2 ≤ n) {C : ℕ} (hC : 1 ≤ C) : ((numsT κ.k κ.e q n U).cost : ℝ) ≤ (300 + 2 * κ.e) * 2 ^ C * n * Real.log (n + U) ^ C := by
  obtain ⟨b1, L2⟩ := nums_log κ q U hn
  have b2 := log_pow L2 hC
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have e0 : (0 : ℝ) ≤ κ.e := Nat.cast_nonneg _
  set L := Real.log (n + U)
  have L0 : 0 ≤ L := by linarith
  have b3 : 0 ≤ (300 + 2 * (κ.e : ℝ)) * (2 ^ C * L ^ C) := by positivity
  calc _ ≤ (300 + 2 * (κ.e : ℝ)) * (2 ^ C * L ^ C) := b1.trans (mul_le_mul_of_nonneg_left b2 (by linarith))
    _ ≤ (300 + 2 * (κ.e : ℝ)) * (2 ^ C * L ^ C) * n := le_mul_of_one_le_right b3 (by linarith)
    _ = _ := by ring

/-- Old constant, new constant. -/
theorem up_const {K K' x : ℝ} (hx : 0 ≤ x) (h : 0 ≤ K') : K * x ≤ (|K| + K') * x := mul_le_mul_of_nonneg_right (by have := le_abs_self K; linarith) hx

end RangeLIS.PaperText.Cube.Uniform

namespace RangeLIS.PaperText

open Finset RangeLIS.PaperText.Cube Steps
open DynLIS.CubeOuter (lg)

open Cube.Uniform

/-- **Theorem 1.1 of paper 1 for one program that computes its parameters: every single assignment.** The text: "There is a constant `C` such that for every `B ≥ 1` the following holds, where the constants in `O(·)` depend on `B` only. … The structure
draws `O(log² n)` random bits once, in preprocessing. Consider any initial array, any adversary that chooses every assignment from the lengths reported so far, and any number `t ≤ n^B` of assignments. With probability at least `1-n^{-B}` all of
the following hold. (a) After each of the `t` assignments the structure reports `LIS(A[1..n])`. (b) Preprocessing takes `O(n log^C(n+U))` time. (c) Every single assignment, with its report, takes `O(n^{1/3} log^C(n+U))` time." `B₀` is the
text's `B`, and `K` is the constant in all `O(·)`.

The statement is that of `thm_cube_text`, for the program `preU`, `assignU`, `runU`. **It gets `n`, `U`, the array, the random bits, and three natural numbers**: `κ = (k, e)`, which depend on nothing, and `q`, which depends on `B` only. It computes `S`, `M`, `Q`, the number of bits of a random
number, the limit for the rounds of the walk, the budget, and the height of the trees of the cells, with counted steps, in preprocessing. The random bits are one row of `m` fair bits, for any `m ≥ K log² n`; the program reads the first ones.

What is trusted, and the differences to the text, are listed at `thm_cube_text`. Of its list "not counted" this is left: the adversary and the list of its reports, the array itself, and giving back memory. The values of `k`, `e`, `q`, `C`, `K` are not displayed. -/
theorem thm_cube_uniform : ∃ (κ : Price) (C : ℕ), ∀ B0 : ℝ, 1 ≤ B0 → ∃ (q : ℕ) (K : ℝ), ∀ n U : ℕ, ∀ hn : 2 ≤ n, ∀ m : ℕ, K * Real.log n ^ 2 ≤ m →
    ∀ A, Small n U A → ∀ a, Cells (cubePar n U) A a → ∀ adv, IsAdv n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Fin m → Fin 2 =>
        let pre := preU κ q U (one_le_two.trans hn) (GrowList.stream ω) a
        let run := runU pre.val adv
        ((run t).val.2.length = t ∧ ∀ i < t, (run t).val.2[i]? = some (lisArr n (arrAt A adv (run t).val.2 (i+1)))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        (∀ i < t, ((assignU pre.val.1 pre.val.2.1 (adv (run i).val.2) (run i).val.1).cost : ℝ) ≤ K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) ∧
        ∀ i ≤ t, RepT (cubePar n U) (rndOf (q * lg n) pre.val.2.1) (Whole.cubeScores partsT (cubePar n U) (cubePar_one n U)) (Whole.cubeDict partsT (cubePar n U)) (lgY (cubePar n U).Y)
          ((cubePar n U).trueW A adv i).1.toSkel (run i).val.1.main := by
  obtain ⟨C, hC, h⟩ := Whole.cube_at partsT
  refine ⟨thePrice, C, fun B0 hB => ?_⟩
  obtain ⟨q, K, h⟩ := h B0 hB
  set K' : ℝ := (300 + 2 * thePrice.e) * 2 ^ C with hK'
  have k0 : 0 ≤ K' := by positivity
  refine ⟨q, |K| + K', fun n U hn m hm A hA a ha adv hadv t ht => ?_⟩
  obtain ⟨q1, -, h⟩ := h n U hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have L0 : 0 ≤ Real.log (n + U) ^ C := pow_nonneg (Real.log_nonneg (by linarith)) _
  have hb : q * lg n * bits (cubePar n U).M ≤ m := by exact_mod_cast q1.trans ((up_const (sq_nonneg _) k0).trans hm)
  refine (Pr_coins_row hb (h A hA a ha adv hadv t ht)).trans (Pr_mono fun ω hω => ?_)
  obtain ⟨w1, w2, w3, w4⟩ := hω
  obtain ⟨e1, e2⟩ := preU_eq thePrice q U (one_le_two.trans hn) (GrowList.stream ω) a
  have p := nums_le thePrice q U hn hC
  dsimp only at e1 e2 w1 w2 w3 w4 ⊢
  simp only [runU_eq, assignU_eq, e1]
  refine ⟨w1, ?_, fun i hi => (w3 i hi).trans ?_, w4⟩
  · rw [e2, Nat.cast_add, mul_assoc, add_mul]
    rw [mul_assoc] at p w2
    exact (add_le_add p (w2.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)))).trans_eq (add_comm _ _)
  · rw [mul_assoc, mul_assoc]; exact up_const (by positivity) k0

/-- **`thm:cube-amortised` for one program that computes its parameters.** The text is that of Theorem 1.1 of paper 1, with this in place of (c): "for every `t' ≤ t` the first `t'` assignments, with their reports, take at most `t'·O(n^{1/3} log^C(n+U))` time together."

The statement is that of `thm_cube_amortised_text`, for the program `preA`, `runA`, which gets and computes the same numbers as that of `thm_cube_uniform`. (It computes the budget, too, and does not read it.) -/
theorem thm_cube_amortised_uniform : ∃ (κ : Price) (C : ℕ), ∀ B0 : ℝ, 1 ≤ B0 → ∃ (q : ℕ) (K : ℝ), ∀ n U : ℕ, ∀ hn : 2 ≤ n, ∀ m : ℕ, K * Real.log n ^ 2 ≤ m →
    ∀ A, Small n U A → ∀ a, Cells (cubePar n U) A a → ∀ adv, IsAdv n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B0 →
      1 - (n : ℝ) ^ (-B0) ≤ Pr fun ω : Fin m → Fin 2 =>
        let pre := preA κ q U (one_le_two.trans hn) (GrowList.stream ω) a
        let run := runA pre.val adv
        ((run t).val.2.length = t ∧ ∀ i < t, (run t).val.2[i]? = some (lisArr n (arrAt A adv (run t).val.2 (i+1)))) ∧
        (pre.cost : ℝ) ≤ K * n * Real.log (n + U) ^ C ∧
        ∀ t' ≤ t, ((run t').cost : ℝ) ≤ t' * (K * (n : ℝ) ^ (1/3 : ℝ) * Real.log (n + U) ^ C) ∧
          RepT (cubePar n U) (rndOf (q * lg n) pre.val.2.1) (Whole.cubeScores partsT (cubePar n U) (cubePar_one n U)) (Whole.cubeDict partsT (cubePar n U)) (lgY (cubePar n U).Y)
            ((cubePar n U).true A adv t').1 (run t').val.1 := by
  obtain ⟨C, hC, h⟩ := Whole.cube_amortised_at partsT
  refine ⟨thePrice, C, fun B0 hB => ?_⟩
  obtain ⟨q, K, h⟩ := h B0 hB
  set K' : ℝ := (300 + 2 * thePrice.e) * 2 ^ C with hK'
  have k0 : 0 ≤ K' := by positivity
  refine ⟨q, |K| + K', fun n U hn m hm A hA a ha adv hadv t ht => ?_⟩
  obtain ⟨q1, -, h⟩ := h n U hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have L0 : 0 ≤ Real.log (n + U) ^ C := pow_nonneg (Real.log_nonneg (by linarith)) _
  have hb : q * lg n * bits (cubePar n U).M ≤ m := by exact_mod_cast q1.trans ((up_const (sq_nonneg _) k0).trans hm)
  refine (Pr_coins_row hb (h A hA a ha adv hadv t ht)).trans (Pr_mono fun ω hω => ?_)
  obtain ⟨w1, w2, w3⟩ := hω
  obtain ⟨e1, e2⟩ := preA_eq thePrice q U (one_le_two.trans hn) (GrowList.stream ω) a
  have p := nums_le thePrice q U hn hC
  dsimp only at e1 e2 w1 w2 w3 ⊢
  simp only [runA_eq, e1]
  refine ⟨w1, ?_, fun i hi => ⟨(w3 i hi).1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)), (w3 i hi).2⟩⟩
  · rw [e2, Nat.cast_add, mul_assoc, add_mul]
    rw [mul_assoc] at p w2
    exact (add_le_add p (w2.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)))).trans_eq (add_comm _ _)
  · rw [mul_assoc, mul_assoc]; exact up_const (by positivity) k0

end RangeLIS.PaperText

#print axioms RangeLIS.PaperText.thm_cube_uniform
#print axioms RangeLIS.PaperText.thm_cube_amortised_uniform
