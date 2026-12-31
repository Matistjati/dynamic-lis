import RangeLIS.Short.AlongRuns
import RangeLIS.Curve.GCall
import RangeLIS.Short.AlongOneColumn

/-!
# The short proof, §11.3: **`lem_along`** (lem:along), word for word

"Let `F°,F` and `σ°,σ` be as in §11.2, with live maxima for all `F°_i`. Suppose that one can get from the old to the present state by `k` signed patches of `F` and `σ`, through ordered states, and by adding one constant to all weights. Let `Δσ`
have a service with the price `P`, with at most `P` flags. Let an ordered list of `ℓ` boxes `{i_j} × Z_j` be given, and an ordered list of intervals `I_j` of rows such that `I_j` contains the least best rows of `g_{i_j}` at all columns of `Z_j`.
Let `ΔF_{i_j}` on `I_j` be given by runs, `ν` in total.
(a) If each `Z_j` is a single column, then all maxima `g_{i_j}` and their least best rows are found in `≲ 1+ℓ+ν+k+P` time.
(b) In general `Δg_{i_j}` is found on all `Z_j` by runs, at most `ℓ+2k` of them, in `≲ 1+ℓ+ν+k+P` time."

In Lean `k` is `k + m`: `k` patches of `F` and `m` of `σ`.  `n` bounds the numbers of rows, columns, boxes, patches and `P`; the text has them polynomial in `n`, and there one takes a power of `n`.  `≲` is a factor `L n ^ b`, where `b` depends only on the
exponent `a` in the prices of what is given.  Without primes: the old state (`°` in the text).  The columns of (a) may be equal for different `j`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open RangeLIS.Curve.Text (L Priced six_le one_le_pow pow_mono const_le lt_L)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf.Store (Splits)
open OldRow (Old Req)

/-! ### Rounding -/

/-- The five numbers `T, Λ T, …`: each at most the next. -/
theorem ladder {Λ T : ℕ} (h : 1 ≤ Λ) (i : ℕ) : Λ ^ i * T ≤ Λ ^ (i + 1) * T := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h (by omega))

theorem solveN_le {Λ T K κ φ ρ d W N ν : ℕ} (h1 : 1 ≤ Λ) (hT : 1 ≤ T) (hκ : κ + 1 ≤ Λ) (hd : d ≤ Λ) (hW : W + 1 ≤ Λ) (hK : K ≤ T) (hφ : φ ≤ Λ * T) (hρ : ρ ≤ Λ * T) (hN : N ≤ 13 * (Λ * T)) (hν : ν ≤ 14 * (Λ * T)) :
    solveN K κ φ ρ d W N ν ≤ 5300 * (Λ ^ 5 * T) := by
  have l0 := ladder (T := T) h1 0
  have l1 := ladder (T := T) h1 1
  have l2 := ladder (T := T) h1 2
  have l3 := ladder (T := T) h1 3
  have l4 := ladder (T := T) h1 4
  simp only [Nat.zero_add, pow_zero, Nat.one_mul, pow_one, Nat.reduceAdd] at l0 l1 l2 l3 l4
  have lin : linesC d N κ φ ρ ≤ 741 * (Λ ^ 3 * T) := by
    refine (linesC_le (T := 13 * (Λ * T)) (by omega) (by omega) (by omega) (by omega)).trans ?_
    have : linesF d κ ≤ 57 * (Λ * Λ) := by
      unfold linesF
      calc d * (10 * κ + 32) + 4 * (d * d) + 1 ≤ Λ * (10 * Λ + 32 * Λ) + 4 * (Λ * Λ) + Λ * Λ := by gcongr <;> first | omega | exact Nat.mul_pos h1 h1
        _ = 47 * (Λ * Λ) := by ring
        _ ≤ 57 * (Λ * Λ) := by omega
    calc _ ≤ 57 * (Λ * Λ) * (13 * (Λ * T)) := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have f : OldRow.fac κ W ≤ 70 * Λ ^ 3 := by
    unfold OldRow.fac
    calc 70 * ((κ + 1) * (W + 1) ^ 2) ≤ 70 * (Λ * Λ ^ 2) := by gcongr
      _ = _ := by ring
  have q : d * (N + 2 * φ) ≤ 15 * (Λ ^ 2 * T) := by
    calc d * (N + 2 * φ) ≤ Λ * (15 * (Λ * T)) := Nat.mul_le_mul hd (by omega)
      _ = _ := by ring
  have w : W * (W * (9 * (2 * K))) ≤ 18 * (Λ ^ 2 * T) := by
    calc W * (W * (9 * (2 * K))) ≤ Λ * (Λ * (9 * (2 * T))) := by gcongr <;> omega
      _ = _ := by ring
  have big : OldRow.fac κ W * (N + (ν + d * (N + 2 * φ)) + 2 * K + W * (W * (9 * (2 * K)))) ≤ 4340 * (Λ ^ 5 * T) := by
    calc _ ≤ 70 * Λ ^ 3 * (62 * (Λ ^ 2 * T)) := Nat.mul_le_mul f (by omega)
      _ = _ := by ring
  have e : (2 * κ + 1) * N ≤ 26 * (Λ ^ 2 * T) := by
    calc (2 * κ + 1) * N ≤ 2 * Λ * (13 * (Λ * T)) := Nat.mul_le_mul (by omega) hN
      _ = _ := by ring
  unfold solveN pointsN
  omega

theorem runsN_le {Λ T K κ φ ρ n d W l ν : ℕ} (h1 : 1 ≤ Λ) (hT : 1 ≤ T) (hκ : κ + 1 ≤ Λ) (hd : d ≤ Λ) (hn : n ≤ Λ) (hW : W + 1 ≤ Λ) (hK : K ≤ T) (hl : l ≤ T) (hν : ν ≤ T) (hφ : φ ≤ Λ * T) (hρ : ρ ≤ Λ * T) :
    runsN K κ φ ρ n d W l ν ≤ 20000 * (Λ ^ 6 * T) := by
  have l0 := ladder (T := T) h1 0
  have l1 := ladder (T := T) h1 1
  have l2 := ladder (T := T) h1 2
  have l3 := ladder (T := T) h1 3
  have l4 := ladder (T := T) h1 4
  have l5 := ladder (T := T) h1 5
  simp only [Nat.zero_add, pow_zero, Nat.one_mul, pow_one, Nat.reduceAdd] at l0 l1 l2 l3 l4 l5
  have m : manyN K φ l ν ≤ 13 * (Λ * T) := by unfold manyN; omega
  obtain ⟨M, hM⟩ : ∃ M, M = manyN K φ l ν := ⟨_, rfl⟩
  rw [← hM] at m
  have s1 := solveN_le (N := l) (ν := ν) h1 hT hκ hd hW hK hφ hρ (by omega) (by omega)
  have s2 := solveN_le (N := M) (ν := ν + M) h1 hT hκ hd hW hK hφ hρ m (by omega)
  have st : stepN K κ φ ρ d W M ν + 3 * M + 3 ≤ 5600 * (Λ ^ 5 * T) := by
    have : κ * (M + 1) ≤ 14 * (Λ ^ 2 * T) := by
      calc κ * (M + 1) ≤ Λ * (14 * (Λ * T)) := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by ring
    unfold stepN; omega
  have a1 : n * (stepN K κ φ ρ d W M ν + 3 * M + 3) ≤ 5600 * (Λ ^ 6 * T) := (Nat.mul_le_mul hn st).trans (le_of_eq (by ring))
  have a2 : n * n * M ≤ 13 * (Λ ^ 3 * T) := (Nat.mul_le_mul (Nat.mul_le_mul hn hn) m).trans (le_of_eq (by ring))
  have a3 : n * M ≤ 13 * (Λ ^ 2 * T) := (Nat.mul_le_mul hn m).trans (le_of_eq (by ring))
  unfold runsN
  rw [← hM]
  omega

/-! ### The numbers of depths -/

/-- The depth `W = (a + 3) L n` is enough for old rows. -/
theorem deep_enough (a n K φ N : ℕ) (hK : K ≤ n) (hφ : φ ≤ L n ^ a * (2 * n)) (hN : N ≤ n + 2 * (2 * n + φ + 4 * K)) : 18 * ((a + 3) * L n) * (2 * K) + 1 < 2 ^ ((a + 3) * L n) ∧ N + 1 ≤ 2 ^ ((a + 3) * L n) ∧ n ≤ 2 ^ ((a + 3) * L n) := by
  have big := lt_L n
  have l : L n + 1 ≤ 2 ^ L n := Nat.lt_two_pow_self
  have e : 2 ^ ((a + 3) * L n) = (2 ^ L n) ^ a * (2 ^ L n * (2 ^ L n * 2 ^ L n)) := by rw [Nat.mul_comm, pow_mul, pow_add]; ring
  set P := 2 ^ L n
  have p2 : 128 ≤ P := by omega
  have A1 : 2 ^ a ≤ P ^ a := Nat.pow_le_pow_left (by omega) a
  have A2 : L n ^ a ≤ P ^ a := Nat.pow_le_pow_left (by omega) a
  have A3 : a + 3 ≤ 4 * P ^ a := by have : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self; omega
  have A0 : 1 ≤ P ^ a := by omega
  set A := P ^ a
  have low : 64 * (n + 2) * 128 * 128 ≤ P * (P * P) := by
    calc 64 * (n + 2) * 128 * 128 = 64 * (n + 2) * (128 * 128) := by ring
      _ ≤ _ := by gcongr
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · have s : 64 * (n + 2) * ((L n + 1) * 128) ≤ P * (P * P) := by gcongr
    have t : 18 * ((a + 3) * L n) * (2 * K) ≤ 144 * (A * (L n * n)) := by
      calc 18 * ((a + 3) * L n) * (2 * K) ≤ 18 * (4 * A * L n) * (2 * n) := by gcongr
        _ = _ := by ring
    have u : A * (64 * (n + 2) * ((L n + 1) * 128)) ≤ A * (P * (P * P)) := Nat.mul_le_mul_left _ s
    have v : A * (64 * (n + 2) * ((L n + 1) * 128)) = 8192 * (A * (L n * n)) + 8192 * (A * (2 * L n + n)) + 16384 * A := by ring
    omega
  · have s : A * (64 * (n + 2) * 128 * 128) ≤ A * (P * (P * P)) := Nat.mul_le_mul_left _ low
    have t : L n ^ a * (2 * n) ≤ 2 * (A * n) := (Nat.mul_le_mul_right _ A2).trans (le_of_eq (by ring))
    have v : A * (64 * (n + 2) * 128 * 128) = 1048576 * (A * n) + 2097152 * A := by ring
    have w : n ≤ A * n := Nat.le_mul_of_pos_left _ A0
    omega
  · have : n ≤ P * (P * P) := by omega
    exact this.trans (Nat.le_mul_of_pos_left _ A0)

/-- There are not more runs than rows and boxes: the intervals of rows are ordered. -/
theorem few_runs {f : Req → ℤ → ℤ} {hi : ℤ} : ∀ (rs : List Req) (lo : ℤ), (∀ R ∈ rs, lo ≤ R.lo ∧ R.lo ≤ R.hi ∧ R.hi ≤ hi ∧ Splits (f R) R.hi R.lo R.runs) → rs.Pairwise (fun R R' => R.hi ≤ R'.lo) → lo ≤ hi → (runsOf rs : ℤ) ≤ hi - lo + rs.length
  | [], lo, _, _, h => by simp [runsOf]; omega
  | R :: rs, lo, h, o, _ => by
    obtain ⟨o1, o2⟩ := List.pairwise_cons.1 o
    obtain ⟨h1, h2, h3, h4⟩ := h R List.mem_cons_self
    have ih := few_runs rs R.hi (fun R' hR' => ⟨o1 R' hR', (h R' (List.mem_cons_of_mem _ hR')).2⟩) o2 h3
    have := One.splits_short (by omega) h4
    simp only [runsOf, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    push_cast at ih ⊢; omega

theorem Listed.few {X : Axis} {F F' σ' g' : Mat} (P' : Product X F' σ' g') (hX : X.Ok) {rs : List Req} (h : Listed X F F' σ' g' rs) {n : ℕ} (hr : X.r₁ - X.r₀ ≤ n) (hl : rs.length ≤ n) : runsOf rs ≤ 2 * n := by
  have := few_runs (f := fun R s => F' R.i s - F R.i s) rs X.r₀ (fun R hR => ⟨(h.rows R hR).1, h.le P' hR, (h.rows R hR).2, h.runs R hR⟩) (h.ord.imp fun h => h.2.2) hX.rows
  omega

/-! ### The lemma -/

/-- **lem:along.** -/
theorem lem_along (a : ℕ) : ∃ b, ∀ (τ : Type) (E : Old τ) (X : Axis) (F σ g F' σ' g' : Mat) (I : ℤ → τ → (ℤ → ℤ) → Prop) (Q : Screen) (n k m p : ℕ), X.Ok → X.r₁ - X.r₀ ≤ n → X.c₁ - X.c₀ ≤ n → k + m ≤ n → p ≤ n →
    Product X F σ g → Product X F' σ' g' → Change X k m F σ F' σ' → E.Good X.r₀ X.r₁ X.c₀ X.c₁ X.i₀ X.i₁ F σ I (L n ^ a) → Priced Q X.right (fun s z => σ' s z - σ s z) (L n ^ a) (k + m) p →
    (∀ rs : List Req, Listed X F F' σ' g' rs → rs.length ≤ n → let r := pointsT E X Q (L n) ((a + 3) * L n) rs
      List.Forall₂ (fun (R : Req) x => First X F' σ' g' R.i R.z x.1 ∧ x.2 = g' R.i R.z) rs r.val ∧ r.cost ≤ L n ^ b * (1 + rs.length + runsOf rs + (k + m) + p)) ∧
    ∀ Bs : List Span, Spans X F F' σ' g' Bs → Bs.length ≤ n → let r := runsT E X Q (L n) (L n) ((a + 3) * L n) Bs
      List.Forall₂ (fun (B : Span) P => Runs (fun z => g' B.i z - g B.i z) B.z₁ B.z₂ P) Bs r.val ∧ tot r.val ≤ Bs.length + 2 * (k + m) ∧ r.cost ≤ L n ^ b * (1 + Bs.length + spanRuns Bs + (k + m) + p) := by
  refine ⟨6 * (a + 5) + 6, fun τ E X F σ g F' σ' g' I Q n k m p hX hr hc hK hp P P' C hE hQ => ?_⟩
  have six := six_le n
  have big : ((64 * (n + 2) : ℕ) : ℤ) ≤ ((2 ^ L n : ℕ) : ℤ) := Int.ofNat_le.2 (lt_L n)
  push_cast at big
  set Λ := L n ^ (a + 5) with hΛ
  have h1 : 1 ≤ Λ := one_le_pow n _
  have e5 : Λ = L n ^ a * L n ^ 5 := by rw [hΛ, pow_add]
  have pa : 1 ≤ L n ^ a := one_le_pow n a
  have p5 : 6 ≤ L n ^ 5 := six.trans (by calc L n = L n ^ 1 := (pow_one _).symm
                                           _ ≤ _ := pow_mono n (by omega))
  have b0 : L n ^ a ≤ Λ := pow_mono n (by omega)
  have b1 : L n ^ a + 1 ≤ Λ := by
    have : L n ^ a * 6 ≤ L n ^ a * L n ^ 5 := Nat.mul_le_mul_left _ p5
    omega
  have b2 : L n ≤ Λ := by calc L n = L n ^ 1 := (pow_one _).symm
                            _ ≤ _ := pow_mono n (by omega)
  have b3 : (a + 3) * L n + 1 ≤ Λ := by
    have : a + 4 ≤ L n ^ (a + 4) := const_le n (a + 4)
    calc (a + 3) * L n + 1 ≤ (a + 4) * L n := by have : (a + 4) * L n = (a + 3) * L n + L n := by ring
                                                 omega
      _ ≤ L n ^ (a + 4) * L n := Nat.mul_le_mul_right _ this
      _ = Λ := by rw [hΛ, ← pow_succ]
  have flags : L n ^ a * (k + m + p) ≤ L n ^ a * (2 * n) := Nat.mul_le_mul_left _ (by omega)
  have last : ∀ T, 20000 * (Λ ^ 6 * T) ≤ L n ^ (6 * (a + 5) + 6) * T := fun T => by
    have c : 20000 ≤ L n ^ 6 := le_trans (by norm_num) (Nat.pow_le_pow_left six 6)
    calc 20000 * (Λ ^ 6 * T) ≤ L n ^ 6 * (Λ ^ 6 * T) := Nat.mul_le_mul_right _ c
      _ = _ := by rw [hΛ, ← pow_mul, ← Nat.mul_assoc, ← pow_add]; congr 2; ring
  have d0 := deep_enough a n (k + m) (L n ^ a * (k + m + p)) 0 hK flags (Nat.zero_le _)
  have H : Moment E X F σ g F' σ' g' I Q k m (L n ^ a) (L n ^ a * (k + m + p)) (L n ^ a * p) (L n) ((a + 3) * L n) :=
    ⟨hX, P, P', C, hE, hQ, by omega, by have := Int.ofNat_le.2 d0.2.2; push_cast at this; omega, d0.1⟩
  refine ⟨fun rs h hl => ?_, fun Bs h hl => ?_⟩
  · have few := h.few P' hX hr hl
    have dd := deep_enough a n (k + m) (L n ^ a * (k + m + p)) rs.length hK flags (by omega)
    obtain ⟨r1, r2⟩ := H.points h dd.2.1
    refine ⟨r1, r2.trans (le_trans ?_ (last _))⟩
    set T := 1 + rs.length + runsOf rs + (k + m) + p with hT
    have t : T ≤ Λ * T := Nat.le_mul_of_pos_left _ h1
    have s := solveN_le (Λ := Λ) (T := T) (K := k + m) (κ := L n ^ a) (φ := L n ^ a * (k + m + p)) (ρ := L n ^ a * p) (d := L n) (W := (a + 3) * L n) (N := rs.length) (ν := runsOf rs) h1 (by omega) b1 b2 b3 (by omega)
      (Nat.mul_le_mul b0 (by omega)) (Nat.mul_le_mul b0 (by omega)) (by omega) (by omega)
    have := ladder (T := T) h1 5
    have : pointsN (k + m) (L n ^ a) (L n ^ a * (k + m + p)) (L n ^ a * p) (L n) ((a + 3) * L n) rs.length (runsOf rs) ≤ solveN (k + m) (L n ^ a) (L n ^ a * (k + m + p)) (L n ^ a * p) (L n) ((a + 3) * L n) rs.length (runsOf rs) := by
      unfold solveN; omega
    simp only [Nat.reduceAdd] at *
    omega
  · have few := h.left.few P' hX hr (by rw [List.length_map]; exact hl)
    have e1 : runsOf (Bs.map Span.left) = spanRuns Bs := by simp [runsOf, spanRuns, Span.left, Function.comp_def]
    rw [e1] at few
    have dd := deep_enough a n (k + m) (L n ^ a * (k + m + p)) (manyN (k + m) (L n ^ a * (k + m + p)) Bs.length (spanRuns Bs)) hK flags (by unfold manyN; omega)
    obtain ⟨r1, r2, r3⟩ := H.runs h (n := L n) (fun B hB => by
      have := h.has B hB
      unfold Axis.Has at this
      omega) (by omega) dd.2.1
    refine ⟨r1, r2, r3.trans (le_trans ?_ (last _))⟩
    exact runsN_le (T := 1 + Bs.length + spanRuns Bs + (k + m) + p) h1 (by omega) b1 b2 b2 b3 (by omega) (by omega) (by omega) (Nat.mul_le_mul b0 (by omega)) (Nat.mul_le_mul b0 (by omega))

end RangeLIS.Short
