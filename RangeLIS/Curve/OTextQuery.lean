import RangeLIS.Curve.EProofOuter

/-!
# The text in Lean, §17: queries and assignments

**Paper:** `lem:query`, `lem:assignments`, `lem:right`.

* **`lem_query`**: lem:query; **`lem_right`**: the query of lem:right; **`lem_assignments`**: lem:assignments (time).

| text | here |
|---|---|
| the whole grid, one group, built again after every `E` events | `Run`, `Run.ask`, `Run.assign` |
| "the group fulfils the contract with a factor `≲ 1`" | `A.Claims n S J Ep q K`, with `K` a power of the logarithm; `J`: a layer has `≲ S/J` pivots, `Ep · ρ`: the price of a low rectangle, `q`: that of a layer of a small triangle |
| "the group never has more than `n` records", `R = ⌈n/S²⌉` | `few`, `n ≤ S² R` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open RangeLIS.Curve.Rates RangeLIS.Curve.Rates.Proved

variable {A : Run} {n S J Ep q K R : ℕ}

/-- A query of the run, with the numbers of any outermost step. -/
theorem ask_price (hA : A.Claims n S J Ep q K) (hJ : 1 ≤ J) (hE : 1 ≤ A.E) (hR : n ≤ S ^ 2 * R) (few : ∀ k s, ((A.epoch k).recs s).card ≤ n) (N : ℕ) {x z : ℤ} :
    let e := A.epoch (N / A.E); e.G.d ≤ x → x ≤ z → z ≤ e.G.e →
      (A.ask N x z).val = e.G.T (N % A.E) x z ∧ (A.ask N x z).cost ≤ 40 * (K + 1) ^ 4 * (1 + q + S / J + Ep * R) := by
  intro e h1 h2 h3
  have he := hA.epochs (N / A.E)
  obtain ⟨Qs, hr, -⟩ := he.ruled
  have hd := he.door _ (Nat.mod_lt N hE).le
  exact ⟨query_right hd h1 h2 h3, query_price hr.pos.1 hJ hd he.priced (fun s => (few _ s).trans hR) h1 h2 h3⟩

/-- **lem:query.** "A query takes `≲ S + F³J₀R` time", and the answer is the score `T(x, z)` at the present date.  The numbers are those of the level `0`: `J = J₀`, `Plow₀(ρ) = F³J₀ρ`, and `≲ S` pivots of a layer in a small triangle. -/
theorem lem_query {F J₀ : ℕ} (hA : A.Claims n S J₀ (F ^ 3 * J₀) S K) (hJ : 1 ≤ J₀) (hE : 1 ≤ A.E) (hR : n ≤ S ^ 2 * R) (few : ∀ k s, ((A.epoch k).recs s).card ≤ n) (N : ℕ) {x z : ℤ} :
    let e := A.epoch (N / A.E); e.G.d ≤ x → x ≤ z → z ≤ e.G.e →
      (A.ask N x z).val = e.G.T (N % A.E) x z ∧ (A.ask N x z).cost ≤ 120 * (K + 1) ^ 4 * (S + F ^ 3 * J₀ * R) := by
  intro e h1 h2 h3
  obtain ⟨Qs, hr, -⟩ := (hA.epochs 0).ruled
  have hS := hr.pos.1
  obtain ⟨v, c⟩ := ask_price hA hJ hE hR few N h1 h2 h3
  refine ⟨v, c.trans ?_⟩
  have h : 1 + S + S / J₀ + F ^ 3 * J₀ * R ≤ 3 * (S + F ^ 3 * J₀ * R) := by have := Nat.div_le_self S J₀; omega
  calc _ ≤ 40 * (K + 1) ^ 4 * (3 * (S + F ^ 3 * J₀ * R)) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

/-- **lem:assignments** (time). "Preprocessing takes `≲ n` time, and for every `t` the first `t` assignments take `≲ tS` time."
Here the time of the assignments **includes the preprocessing**, so the bound is `≲ n + tS`: this is weaker than the text for `t < n/S`. -/
theorem lem_assignments (hA : A.Claims n S J Ep q K) (hE : A.E = S * R) (h1 : 1 ≤ A.E) (hn : S ^ 2 ≤ n) (hR : n ≤ S ^ 2 * R) :
    (A.epoch 0).build ≤ 400 * (K + 1) ^ 5 * n ∧ ∀ t, (A.epoch 0).build + A.assign t ≤ 400 * (K + 1) ^ 5 * (n + t * S) := by
  have hS : S ≤ n := (Nat.le_self_pow (by norm_num) S).trans hn
  have m : ∀ t, (A.epoch 0).build + A.assign t ≤ 400 * (K + 1) ^ 5 * (n + t * S) := fun t => by
    refine (run_price hA h1 (c := 1) (by rw [hE, one_mul, ← mul_assoc, ← sq]; exact hR) t).trans ?_
    calc 100 * (1 + 1) * (K + 1) ^ 5 * (n + S + S * t) ≤ 100 * (1 + 1) * (K + 1) ^ 5 * (2 * (n + t * S)) := Nat.mul_le_mul_left _ (by have := Nat.mul_comm S t; omega)
      _ = _ := by ring
  refine ⟨?_, m⟩
  have := (Nat.le_add_right _ _).trans (m 0)
  simpa using this

/-- `J_* = ⌈√(S/R)⌉`. -/
noncomputable def star (S R : ℕ) : ℕ := ⌈√((S : ℝ) / R)⌉₊

/-- (star-sizes): `J_* R` and `S / J_*` are `Θ(√(n/S))`. -/
theorem star_sizes (hR0 : 1 ≤ R) (hS0 : 1 ≤ S) (hn : S ^ 2 ≤ n) (hR : R = ⌈(n : ℝ) / S ^ 2⌉₊) (hRS : R ≤ S) :
    1 ≤ star S R ∧ (star S R : ℝ) * R ≤ 3 * √((n : ℝ) / S) ∧ (S : ℝ) / star S R ≤ 2 * √((n : ℝ) / S) := by
  have r0 : (0 : ℝ) < R := by exact_mod_cast hR0
  have s0 : (0 : ℝ) < S := by exact_mod_cast hS0
  have rs : (R : ℝ) ≤ S := by exact_mod_cast hRS
  have sn : (S : ℝ) ^ 2 ≤ n := by exact_mod_cast hn
  have r2 : (S : ℝ) * R ≤ 2 * (n / S) := by
    have a : (1 : ℝ) ≤ n / S ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    have b : (R : ℝ) ≤ 2 * (n / S ^ 2) := by rw [hR]; have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ n / S ^ 2 by positivity); linarith
    calc (S : ℝ) * R ≤ S * (2 * (n / S ^ 2)) := by gcongr
      _ = _ := by field_simp
  have q1 : 1 ≤ √((S : ℝ) / R) := Real.one_le_sqrt.2 ((one_le_div r0).2 rs)
  have qq : √((S : ℝ) / R) ^ 2 = S / R := Real.sq_sqrt (by positivity)
  have j1 : √((S : ℝ) / R) ≤ star S R := Nat.le_ceil _
  have j2 : (star S R : ℝ) ≤ 2 * √((S : ℝ) / R) := by have := Nat.ceil_lt_add_one (Real.sqrt_nonneg ((S : ℝ) / R)); unfold star; linarith
  have j0 : (0 : ℝ) < star S R := by linarith
  refine ⟨by exact_mod_cast j0, ?_, ?_⟩
  · have : (star S R : ℝ) * R ≤ √(9 * ((n : ℝ) / S)) := by
      apply Real.le_sqrt_of_sq_le
      calc ((star S R : ℝ) * R) ^ 2 ≤ (2 * √((S : ℝ) / R) * R) ^ 2 := by gcongr
        _ = 4 * (√((S : ℝ) / R) ^ 2 * R ^ 2) := by ring
        _ = 4 * (S * R) := by rw [qq]; field_simp
        _ ≤ 9 * ((n : ℝ) / S) := by
          have : (0 : ℝ) ≤ (n : ℝ) / S := by positivity
          linarith
    rwa [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  · have : (S : ℝ) / star S R ≤ √(4 * ((n : ℝ) / S)) := by
      apply Real.le_sqrt_of_sq_le
      calc ((S : ℝ) / star S R) ^ 2 ≤ ((S : ℝ) / √((S : ℝ) / R)) ^ 2 := by gcongr
        _ = (S : ℝ) * R := by rw [div_pow, qq]; field_simp
        _ ≤ 4 * ((n : ℝ) / S) := by
          have : (0 : ℝ) ≤ (n : ℝ) / S := by positivity
          linarith
    rwa [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this

/-- **lem:right**, the query. "If the regions of the outermost group have the threshold `⌈S J_* ρ⌉`, low rectangles with two groups in a row and openings after every `⌈J_* ρ⌉` events, and if the layers of its small triangles have the selector of lem:pick, then a query takes `≲ √(n/S) + F³J₀R ≲ √(n/S)` time."
The outermost step enters by its numbers: `J = J_*`, the price `(J_* + F³J₀) ρ` of a low rectangle and `q = ⌈√(n/S)⌉` for a layer of a small triangle.  `R ≤ S` and `F³J₀ ≤ J_*` are what the text derives from `α₀ > 1/3` and `7s < α₀/(1-2α₀) - 1`.  "lem:assignments still holds": `lem_assignments` is for all numbers. -/
theorem lem_right {F J₀ : ℕ} (hA : A.Claims n S (star S R) (star S R + F ^ 3 * J₀) ⌈√((n : ℝ) / S)⌉₊ K) (hE : 1 ≤ A.E) (hR0 : 1 ≤ R) (hn : S ^ 2 ≤ n) (hR : R = ⌈(n : ℝ) / S ^ 2⌉₊) (hRS : R ≤ S)
    (hF : F ^ 3 * J₀ ≤ star S R) (few : ∀ k s, ((A.epoch k).recs s).card ≤ n) (N : ℕ) {x z : ℤ} :
    let e := A.epoch (N / A.E); e.G.d ≤ x → x ≤ z → z ≤ e.G.e →
      (A.ask N x z).val = e.G.T (N % A.E) x z ∧ ((A.ask N x z).cost : ℝ) ≤ 440 * (K + 1) ^ 4 * √((n : ℝ) / S) := by
  intro e h1 h2 h3
  obtain ⟨Qs, hr, -⟩ := (hA.epochs 0).ruled
  have hS := hr.pos.1
  have s0 : (0 : ℝ) < S := by exact_mod_cast hS
  obtain ⟨g1, g2, g3⟩ := star_sizes hR0 hS hn hR hRS
  have hR' : n ≤ S ^ 2 * R := by
    have := Nat.le_ceil ((n : ℝ) / S ^ 2)
    rw [← hR, div_le_iff₀ (by positivity)] at this
    rw [mul_comm]; exact_mod_cast this
  obtain ⟨v, c⟩ := ask_price hA g1 hE hR' few N h1 h2 h3
  refine ⟨v, (Nat.cast_le (α := ℝ).2 c).trans ?_⟩
  have y1 : 1 ≤ √((n : ℝ) / S) := Real.one_le_sqrt.2 ((one_le_div s0).2 (by exact_mod_cast (Nat.le_self_pow (by norm_num) S).trans hn))
  have q2 := Nat.ceil_lt_add_one (Real.sqrt_nonneg ((n : ℝ) / S))
  have d : ((S / star S R : ℕ) : ℝ) ≤ S / star S R := Nat.cast_div_le
  have f : ((F ^ 3 * J₀ : ℕ) : ℝ) * R ≤ star S R * R := by gcongr
  have h : ((1 + ⌈√((n : ℝ) / S)⌉₊ + S / star S R + (star S R + F ^ 3 * J₀) * R : ℕ) : ℝ) ≤ 11 * √((n : ℝ) / S) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_add, add_mul, Nat.cast_one]; linarith
  rw [Nat.cast_mul]
  calc _ ≤ ((40 * (K + 1) ^ 4 : ℕ) : ℝ) * (11 * √((n : ℝ) / S)) := by gcongr
    _ = _ := by push_cast; ring

end RangeLIS.Curve.Text
