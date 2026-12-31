import RangeLIS.PaperText.BMain
import RangeLIS.PaperText.UniformNums

/-!
# `cor:line` for one program that computes its period

**Paper:** `cor:line` (a section of an earlier version of the text).  In `cor_line` the structure is `worstCase n E`, and the period `E = ⌈(n+1)^a⌉` is given to it, for a real number `a`.  Here the program gets three natural numbers `n₀`, `r`, `p`: `n₀` and `r` depend on `ε` only, and `p ≤ r` on `a`, too.  It computes `E = ⌈(n+1)^(p/r)⌉`, with counted steps
(`lineT`); `p/r` is a little below `a`, and `ε` pays for the difference.

| Text | here |
|---|---|
| `cor:line` | **`cor_line_uniform`** |
| `cor:line`, last sentence, `a = 1/2` | `cor_line_half_uniform`: the period `⌊√n⌋+1`, computed by the program of the library (`Wrap.rootPer`), no constants |

`line_per`: the bounds for arrays as lists, for any use.
-/

set_option linter.style.longLine false

namespace RangeLIS.PaperText

open RangeLIS.Corridor Steps RangeLIS.PaperText.Uni

namespace B

/-- **The period**: `1` for `n < n₀`, else `⌈(n+1)^(p/r)⌉`. -/
def lineT (n₀ p r n : ℕ) : Steps ℕ := do
  tick
  if n < n₀ then return 1 else ratT p r (n + 1)

/-- From some `n₀` on the period costs less than `n`. -/
theorem lineT_cost (r : ℕ) (hr : 1 ≤ r) : ∃ n₀ : ℕ, ∀ p ≤ r, ∀ n, (lineT n₀ p r n).cost ≤ 3 * (n + 1) := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (r + 3) * (r * 3 + 2) + r + 3 := ⟨_, rfl⟩
  refine ⟨D * D, fun p hp n => ?_⟩
  by_cases h : n < D * D
  · simp [lineT, h]; omega
  · have e : (lineT (D * D) p r n).cost = 1 + (ratT p r (n + 1)).cost := by simp [lineT, h]
    have c := (ratT_spec (p := p) (by omega : 1 ≤ n + 1) hr).2
    obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt (n + 1) := ⟨_, rfl⟩
    have s1 : s * s ≤ n + 1 := hs ▸ Nat.sqrt_le _
    have s2 : n + 1 < (s + 1) * (s + 1) := hs ▸ Nat.lt_succ_sqrt (n + 1)
    have s3 : D ≤ s := hs ▸ Nat.le_sqrt.2 (by omega)
    have l : DynLIS.CubeOuter.lg (n + 1) ≤ 2 * s + 1 := by
      have k1 := Nat.lt_two_pow_self (n := s)
      have k2 : n + 1 + 2 < 2 ^ (2 * s + 1) := by
        have k3 : (s + 1) * (s + 1) ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul k1 k1
        have k4 : 2 ^ (2 * s + 1) = 2 * (2 ^ s * 2 ^ s) := by rw [pow_succ, two_mul, pow_add]; ring
        have k0 : 3 ≤ D := by rw [hD]; omega
        have k5 : 3 ≤ s := k0.trans s3
        have k6 : 4 * 4 ≤ (s + 1) * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
      have := Nat.log_lt_of_lt_pow (by omega) k2
      rw [lg_eq]; omega
    have c2 : (r + 3) * (p * DynLIS.CubeOuter.lg (n + 1) + 2) + p + 2 + 1 ≤ D * s := by
      have m1 : p * DynLIS.CubeOuter.lg (n + 1) ≤ r * (3 * s) := Nat.mul_le_mul hp (by omega)
      have s4 : 1 ≤ s := by omega
      have m2 : r * (3 * s) + 2 ≤ (r * 3 + 2) * s := by nlinarith
      have m3 := Nat.mul_le_mul_left (r + 3) ((Nat.add_le_add_right m1 2).trans m2)
      have m4 : r + 3 ≤ (r + 3) * s := Nat.le_mul_of_pos_right _ (by omega)
      have m5 : D * s = (r + 3) * ((r * 3 + 2) * s) + (r + 3) * s := by rw [hD]; ring
      omega
    have c3 : D * s ≤ s * s := Nat.mul_le_mul_right _ s3
    omega

/-- **The bounds of `cor:line` for lists**, for the program `per` for the period. -/
def LineP (ε K a : ℝ) (per : ℕ → Steps ℕ) : Prop :=
  ∀ (a₀ : RangeLIS.Arr) (n : ℕ), a₀.length = n →
    ((Worst.build corridor per (Worst.phiS 149) a₀).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε) ∧
    ∀ ops : List (ℕ × Option ℤ),
      (∀ l r, (Worst.query corridor (Worst.run corridor per (Worst.phiS 149) a₀ ops) l r).val = rangeLis (opsApply a₀ ops) l r ∧
        ((Worst.query corridor (Worst.run corridor per (Worst.phiS 149) a₀ ops) l r).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (a + ε)) ∧
      (∀ x v, ((Worst.assign corridor (Worst.run corridor per (Worst.phiS 149) a₀ ops) x v).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 - a + ε)) ∧
      (Worst.memory corridor per (Worst.phiS 149) a₀ ops : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε)

/-- **`cor:line` for lists, with the computed period.** `n₀`, `r`, `K` depend on `ε` only, and `p` on `a`, `r`. -/
theorem line_per {ε : ℝ} (hε : 0 < ε) : ∃ (n₀ r : ℕ) (K : ℝ), ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∃ p ≤ r, LineP ε K a (lineT n₀ p r) := by
  obtain ⟨K, h⟩ := Worst.exponents corridor_good (by norm_num : 2 ≤ 149) (half_pos hε)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have m0 : (0 : ℝ) < m := (div_pos two_pos hε).trans hm
  have hr : 1 ≤ m := by exact_mod_cast m0
  have hm' : 1 / (m : ℝ) ≤ ε / 2 := by
    rw [div_le_div_iff₀ m0 two_pos]; have := (div_lt_iff₀ hε).1 hm; linarith
  obtain ⟨n₀, hn₀⟩ := lineT_cost m hr
  refine ⟨n₀, m, |K| * ((n₀ : ℝ) + 1), fun a h0 h1 => ?_⟩
  have pa : (⌊a * m⌋₊ : ℝ) ≤ a * m := Nat.floor_le (by positivity)
  have pa' : a * m < ⌊a * m⌋₊ + 1 := Nat.lt_floor_add_one _
  have hp : ⌊a * m⌋₊ ≤ m := by
    have : (⌊a * m⌋₊ : ℝ) ≤ m := pa.trans (mul_le_of_le_one_left m0.le h1)
    exact_mod_cast this
  refine ⟨_, hp, ?_⟩
  set per := lineT n₀ ⌊a * m⌋₊ m
  intro a₀ n hn
  have N1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have k0 := abs_nonneg K
  have c1 : (1 : ℝ) ≤ (n₀ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n₀]
  -- a bound with the exponent `x` gives one with `y`
  have up : ∀ {z x y : ℝ}, x ≤ y → z ≤ K * ((n : ℝ) + 1) ^ x → z ≤ |K| * ((n₀ : ℝ) + 1) * ((n : ℝ) + 1) ^ y := fun {z x y} hxy hz => by
    have p1 := Real.rpow_le_rpow_of_exponent_le N1 hxy
    calc z ≤ |K| * ((n : ℝ) + 1) ^ y := hz.trans (mul_le_mul (le_abs_self K) p1 (by positivity) k0)
      _ ≤ |K| * ((n : ℝ) + 1) ^ y * ((n₀ : ℝ) + 1) := le_mul_of_one_le_right (by positivity) c1
      _ = _ := by ring
  by_cases c : n < n₀
  · have v : (per n).val = 1 := by simp [per, lineT, c]
    have g := h 0 le_rfl zero_le_one per a₀ n 1 hn v (hn₀ _ hp n) (by rw [Real.rpow_zero]; norm_num) (by rw [Real.rpow_zero]; norm_num)
    refine ⟨up (by linarith) g.1, fun ops => ?_⟩
    obtain ⟨g1, g2, g3⟩ := g.2 ops
    refine ⟨fun l r => ⟨(g1 l r).1, up (by linarith) (g1 l r).2⟩, fun x v => ?_, up (by linarith) g3⟩
    have N0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have p1 : ((n : ℝ) + 1) ^ (1 - 0 + ε / 2) ≤ ((n₀ : ℝ) + 1) * ((n : ℝ) + 1) ^ (1 - a + ε) := by
      have q0 : (n : ℝ) ≤ n₀ := by exact_mod_cast c.le
      have q1 : ((n : ℝ) + 1) ^ (1 : ℝ) ≤ (n₀ : ℝ) + 1 := by rw [Real.rpow_one]; linarith
      calc ((n : ℝ) + 1) ^ (1 - 0 + ε / 2) ≤ ((n : ℝ) + 1) ^ (1 + (1 - a + ε)) := Real.rpow_le_rpow_of_exponent_le N1 (by linarith)
        _ = ((n : ℝ) + 1) ^ (1 : ℝ) * ((n : ℝ) + 1) ^ (1 - a + ε) := Real.rpow_add N0 _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right q1 (by positivity)
    calc _ ≤ |K| * ((n : ℝ) + 1) ^ (1 - 0 + ε / 2) := (g2 x v).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
      _ ≤ |K| * (((n₀ : ℝ) + 1) * ((n : ℝ) + 1) ^ (1 - a + ε)) := mul_le_mul_of_nonneg_left p1 k0
      _ = _ := by ring
  · obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a' = (⌊a * m⌋₊ : ℝ) / m := ⟨_, rfl⟩
    have a1 : a' ≤ a := by rw [ha', div_le_iff₀ m0]; exact pa
    have a2 : a ≤ a' + ε / 2 := by
      have : a ≤ a' + 1 / m := by rw [ha', ← add_div, le_div_iff₀ m0]; exact pa'.le
      linarith
    have a0 : 0 ≤ a' := by rw [ha']; positivity
    have v : (per n).val = ⌈((n : ℝ) + 1) ^ a'⌉₊ := by
      have e : (per n).val = (ratT ⌊a * m⌋₊ m (n + 1)).val := by simp [per, lineT, c]
      rw [e, (ratT_spec (by omega) hr).1, ← ha', Nat.cast_add, Nat.cast_one]
    have g := h a' a0 (a1.trans h1) per a₀ n _ hn v (hn₀ _ hp n) (Nat.le_ceil _) (Nat.ceil_lt_add_one (by positivity)).le
    refine ⟨up (by linarith) g.1, fun ops => ?_⟩
    obtain ⟨g1, g2, g3⟩ := g.2 ops
    exact ⟨fun l r => ⟨(g1 l r).1, up (by linarith) (g1 l r).2⟩, fun x v => up (by linarith) (g2 x v), up (by linarith) g3⟩

/-- The structure of thm:worst, with a program `per` that computes the period from `n`. -/
def worstPer (per : ℕ → Steps ℕ) (n : ℕ) : Struct where
  State := Worst.State corridor
  build A := Worst.build corridor per (Worst.phiS 149) (cells n A)
  assign s x y := Worst.assign corridor s (x - 1) y
  query s l r := Worst.query corridor s (l - 1) (r - 1)
  space A us := Worst.memory corridor per (Worst.phiS 149) (cells n A) (shift us)

/-- With a given period it is `worstCase`. -/
theorem worstPer_fixed (n E : ℕ) : worstPer (Wrap.fixed E) n = worstCase n E := rfl

theorem run_per (per : ℕ → Steps ℕ) (n : ℕ) (A : ℕ → Option ℤ) (us : List (ℕ × Option ℤ)) :
    (worstPer per n).run A us = Worst.run corridor per (Worst.phiS 149) (cells n A) (shift us) := by
  unfold Struct.run Worst.run shift; rw [List.foldl_map]; rfl

/-- From lists to the array `A[1..n]` of the text. -/
theorem to_text {per : ℕ → Steps ℕ} {n : ℕ} {P Q V : ℝ} (h : ∀ a₀ : RangeLIS.Arr, a₀.length = n → ((Worst.build corridor per (Worst.phiS 149) a₀).cost : ℝ) ≤ P ∧
      ∀ ops : List (ℕ × Option ℤ), (∀ l r, (Worst.query corridor (Worst.run corridor per (Worst.phiS 149) a₀ ops) l r).val = rangeLis (opsApply a₀ ops) l r ∧
          ((Worst.query corridor (Worst.run corridor per (Worst.phiS 149) a₀ ops) l r).cost : ℝ) ≤ Q) ∧
        (∀ x v, ((Worst.assign corridor (Worst.run corridor per (Worst.phiS 149) a₀ ops) x v).cost : ℝ) ≤ V) ∧ (Worst.memory corridor per (Worst.phiS 149) a₀ ops : ℝ) ≤ P)
    (A : ℕ → Option ℤ) (us : List (ℕ × Option ℤ)) (hr : InRange n us) : let S := worstPer per n
    (∀ l r, 1 ≤ l → l ≤ r → r ≤ n → (S.query (S.run A us) l r).val = LISr (applyAll A us) l r ∧ ((S.query (S.run A us) l r).cost : ℝ) ≤ Q) ∧
    (∀ b, 1 ≤ b.1 → b.1 ≤ n → (S.assignTime A us b : ℝ) ≤ V) ∧ ((S.build A).cost : ℝ) ≤ P ∧ (S.space A us : ℝ) ≤ P := by
  intro S
  obtain ⟨h2, h3⟩ := h (cells n A) (cells_length n A)
  obtain ⟨h4, h5, h6⟩ := h3 (shift us)
  have hrun : S.run A us = _ := run_per per n A us
  refine ⟨fun l r hl hlr hrn => ?_, fun b _ _ => ?_, h2, h6⟩
  · have h := h4 (l - 1) (r - 1)
    rw [opsApply_cells us A hr, rangeLis_cells _ hl hlr hrn] at h
    rw [hrun]; exact h
  · unfold Struct.assignTime; rw [hrun]; exact h5 _ _

end B

open B

/-- **`cor:line` for a program that computes its period.** "Let `ε > 0`. For all `n ≥ 1` and all `0 ≤ a ≤ 1` there is a deterministic structure for an array of `n` positions in which every query takes `O((n+1)^(a+ε))` time and every assignment `O((n+1)^(1-a+ε))` time. Preprocessing time and space are
`O((n+1)^(1+ε))`. The constants depend on `ε` only."  The statement is that of `cor_line`. **The program `worstPer (lineT n₀ p r)` is one for all `n`; it gets `n`, the array, and three natural numbers**: `n₀`, `r` depend on `ε` only, and `p ≤ r` on `ε` and `a`. It computes the period in preprocessing, with counted steps.
As in `cor_line`, `S.space` is a number of steps; that it bounds the words that are stored is by reading. -/
theorem cor_line_uniform (ε : ℝ) (hε : 0 < ε) : ∃ (n₀ r : ℕ) (Q : ℝ), ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∃ p ≤ r, ∀ n : ℕ, 1 ≤ n → let S := worstPer (lineT n₀ p r) n
    ∀ (A : ℕ → Option ℤ) (us : List (ℕ × Option ℤ)), InRange n us →
    (∀ l r, 1 ≤ l → l ≤ r → r ≤ n → (S.query (S.run A us) l r).val = LISr (applyAll A us) l r ∧
      ((S.query (S.run A us) l r).cost : ℝ) ≤ Q * ((n : ℝ) + 1) ^ (a + ε)) ∧
    (∀ b, 1 ≤ b.1 → b.1 ≤ n → (S.assignTime A us b : ℝ) ≤ Q * ((n : ℝ) + 1) ^ (1 - a + ε)) ∧
    ((S.build A).cost : ℝ) ≤ Q * ((n : ℝ) + 1) ^ (1 + ε) ∧ (S.space A us : ℝ) ≤ Q * ((n : ℝ) + 1) ^ (1 + ε) := by
  obtain ⟨n₀, r, Q, h⟩ := line_per hε
  refine ⟨n₀, r, Q, fun a h0 h1 => ?_⟩
  obtain ⟨p, hp, h⟩ := h a h0 h1
  exact ⟨p, hp, fun n _ A us hr => to_text (fun a₀ ha => h a₀ n ha) A us hr⟩

/-- `cor:line`, last sentence: "For `a = 1/2` both operations take `O((n+1)^(1/2+ε))` time." The program gets `n` and the array, and no constants: it computes the period `⌊√n⌋+1`. -/
theorem cor_line_half_uniform (ε : ℝ) (hε : 0 < ε) : ∃ Q : ℝ, ∀ n : ℕ, 1 ≤ n → let S := worstPer Wrap.rootPer n
    ∀ (A : ℕ → Option ℤ) (us : List (ℕ × Option ℤ)), InRange n us →
    (∀ l r, 1 ≤ l → l ≤ r → r ≤ n → (S.query (S.run A us) l r).val = LISr (applyAll A us) l r ∧ ((S.query (S.run A us) l r).cost : ℝ) ≤ Q * ((n : ℝ) + 1) ^ (1 / 2 + ε)) ∧
    (∀ b, 1 ≤ b.1 → b.1 ≤ n → (S.assignTime A us b : ℝ) ≤ Q * ((n : ℝ) + 1) ^ (1 / 2 + ε)) ∧
    ((S.build A).cost : ℝ) ≤ Q * ((n : ℝ) + 1) ^ (1 + ε) ∧ (S.space A us : ℝ) ≤ Q * ((n : ℝ) + 1) ^ (1 + ε) := by
  obtain ⟨Q, h⟩ := Headline.CorridorWorst.2.1 ε hε
  exact ⟨Q, fun n _ A us hr => to_text (fun a₀ ha => h a₀ n ha) A us hr⟩

end RangeLIS.PaperText

#print axioms RangeLIS.PaperText.cor_line_uniform
#print axioms RangeLIS.PaperText.cor_line_half_uniform
