import RangeLIS.Curve.LTextCost
import RangeLIS.Curve.HMasks

/-!
# The text word for word, §11: **`thm_ordered_maxima`** (thm:ordered-maxima)

**Paper:** `thm:ordered-maxima`.

| the text | here |
|---|---|
| the requests `(i, z_i)`, `i = 0, …, ℓ-1`; inputs `ω_i`, `ω°_i`; the transfer `T` | `High.Group`: `b = ℓ`, `j i = z_i`, `f`, `fh`, `T`; `goal i x = ω_i(x) + T(x, z_i)` |
| first sites `λ_i`; below them the weights go down with a steep slope | `l`, `Group.Low` |
| "an interval of sites that contains the entrance" | `dl i, …, dh i` and `Group.Ok.given` |
| "the correction `ω_i - ω°_i` on this interval by runs", total variation and length `ν` | `Group.Shared ls ν` |
| `ω°` and `ω` "are connected by `k` signed patches through ordered families" | `High.Way … k` |
| the layers of the rectangles with a requested end; legs now and at the reference; `k_γ` events | `vis`, `leg`, `Group.Events kc` |
| a request is left with `≲ 1` terms; one node has `≲ 1` layers, and the tree has `≲ 1` depths | `Group.Ok t`, `Group.InTree` |
| the solvers of lem:layer-solvers for `ω°`, the lists of runs, the service for the other terms | `Reads.Good` with the time `pr ≲ 1` for one answer and `F` more for one list |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open Steps
open RangeLIS.Curve.High (Reads Way sumL Ans solve high_terms budget_of_masks osc)

open Classical in
/-- "The high rectangles are dense": every rectangle has `Q` layers, a pair of an entrance is in another term or in a high rectangle, and then all but `η Q` of its layers hit it. -/
structure DenseHigh {ι : Type} (G : High.Group ι) (Q : ℕ) (η : ℝ) : Prop where
  layers : 1 ≤ Q ∧ ∀ c ∈ G.vis, (G.vis.filter fun c' => G.cell c' = G.cell c).length = Q
  covered : ∀ i x, 0 ≤ i → i < G.b → G.Win i x → G.oth x (G.j i) ∨ ∃ c ∈ G.vis, G.In c i x
  hit : ∀ i x, 0 ≤ i → i < G.b → G.Win i x → ∀ c ∈ G.vis, G.In c i x → ((G.vis.filter fun c' => G.cell c' = G.cell c ∧ ¬∃ p, G.Contact c' i x p).length : ℝ) ≤ η * Q

/-- `⌈log₂(1+ℓ)⌉`, the number of depths of the halving. -/
def depths {ι : Type} (G : High.Group ι) : ℕ := Nat.clog 2 (1 + G.b.toNat)

theorem DenseHigh.dense {ι : Type} {G : High.Group ι} {Q : ℕ} {η : ℝ} (h : DenseHigh G Q η) (hη : (2 + depths G : ℝ) * η < 1) : G.Dense (depths G) ⌊η * Q⌋₊ := by
  refine ⟨h.covered, fun i x a b w c hc r => Nat.le_floor (h.hit i x a b w c hc r), fun c hc => ?_⟩
  rw [h.layers.2 c hc]
  have q : (0 : ℝ) < Q := by exact_mod_cast h.layers.1
  rcases le_or_gt 0 η with e | e
  · have f := Nat.floor_le (mul_nonneg e q.le)
    have d : (0 : ℝ) ≤ depths G := Nat.cast_nonneg _
    have : ((depths G + 1 : ℕ) : ℝ) * ⌊η * Q⌋₊ < Q := by
      push_cast
      nlinarith [mul_nonneg e q.le, mul_lt_mul_of_pos_right hη q]
    exact_mod_cast this
  · rw [Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg e.le q.le)]
    have := h.layers.1
    omega

theorem depths_le {ι : Type} {G : High.Group ι} {n : ℕ} (h : G.b ≤ n) : depths G ≤ L n := by
  unfold depths L; exact Nat.clog_mono_right _ (by omega)

/-- What the theorem returns for a request: `g_i(z_i)`, the entrance, and the first contacts. -/
def Answers {ι : Type} [DecidableEq ι] (G : High.Group ι) (Q : ℕ) (η : ℝ) (a : Ans ι) : Prop := G.Right (depths G) ⌊η * Q⌋₊ a

theorem factors_le (n C a pr t D dm X : ℕ) (h1 : pr ≤ L n ^ a) (h2 : t ≤ L n ^ a) (h3 : D ≤ L n) (h4 : dm ≤ L n ^ a) : C * pr * (t + 1) ^ 3 * (3 * L n + 1) ^ 3 * (D + 1) ^ 3 * (dm + 1) * X ≤ L n ^ (C + a + (a + 1) * 3 + 2 * 3 + 2 * 3 + (a + 1)) * X := by
  have six := six_le n
  have s : ∀ x, x ≤ L n ^ a → x + 1 ≤ L n ^ (a + 1) := fun x hx => by
    have := one_le_pow n a
    calc x + 1 ≤ L n ^ a * 2 := by omega
      _ ≤ L n ^ a * L n := Nat.mul_le_mul_left _ (by omega)
      _ = _ := (pow_succ _ _).symm
  have l1 : 3 * L n + 1 ≤ L n ^ 2 := by nlinarith
  have l2 : D + 1 ≤ L n ^ 2 := by nlinarith
  refine Nat.mul_le_mul_right _ ?_
  rw [pow_add _ _ (a + 1), pow_add _ _ (2 * 3), pow_add _ _ (2 * 3), pow_add _ _ ((a + 1) * 3), pow_add _ C a, pow_mul _ (a + 1) 3, pow_mul _ 2 3]
  have := const_le n C
  have := s _ h2
  have := s _ h4
  gcongr

/-- **thm:ordered-maxima (Ordered maxima).**  "Let `ℓ` requests be given in order, let `ν` be the total variation and length of the corrections, and let `ω°` and `ω` be connected by `k` signed patches through ordered families.  Suppose that the high rectangles are dense, that `(2 + ⌈log₂(1+ℓ)⌉) η < 1`, and that every layer has the solvers of lem:layer-solvers for `ω°`.  For the pairs in other terms let a service be given that returns the best sum and its least site in a given interval of sites, for ordered lists.  Then all requests are answered in `≲ 1 + ℓ + ν + k + Σ_γ (k_γ + P_γ)` time and the time of that service on `≲ 1` lists of length at most `ℓ`.  The sum is over the layers of the rectangles that contain a pair `(x,z)` with a requested `z`.  If the pair of the entrance and `z` is in a high rectangle, we also get its first contact in all but `(1 + ⌈log₂(1+ℓ)⌉) η Q` of the layers of this rectangle."

`F` is what one ordered list costs besides its length, for all layers and the service together: `Σ P_γ` and the price of the service, and the numbers of flags.  In the sum every layer in `vis` has at least the price 1. -/
theorem thm_ordered_maxima (a : ℕ) : ∃ b, ∀ (n : ℕ) (ι σ : Type) [DecidableEq ι] (G : High.Group ι) (E : Reads ι σ) (I : ι → σ → (ℤ → ℤ) → Prop) (T : High.Tree ι) (l : ℤ → ℤ) (Λ : ℤ) (ls : List (ℤ × ℤ)) (kc : ι → ℕ) (t dep m pr F k ν Q : ℕ) (η : ℝ),
    G.Ok t → DenseHigh G Q η → (2 + depths G : ℝ) * η < 1 → E.Good G I F pr → G.InTree T dep m → G.Low l Λ → Way (G.dom l) k G.fh G.f → G.Shared ls ν → G.Events kc →
    1 ≤ pr → pr ≤ L n ^ a → t ≤ L n ^ a → dep * m ≤ L n ^ a → G.b ≤ n → k ≤ n → (∀ c ∈ G.vis, (G.box c).p1 - (G.box c).p0 ≤ n ∧ kc c ≤ n) →
    let r := solve E G.box G.j (3 * L n) G.dl G.dh G.d G.e G.b G.vis (depths G) (t * (3 * L n + 2) + 1)
    (∀ x ∈ r.val, 0 ≤ x.i ∧ x.i < G.b ∧ Answers G Q η x) ∧ (∀ i, 0 ≤ i → i < G.b → ∃ x ∈ r.val, x.i = i) ∧ (r.val.length : ℤ) = max 0 G.b ∧
    r.cost ≤ L n ^ b * (1 + G.b.toNat + ν + k + F + sumL G.vis fun c => 1 + kc c) := by
  obtain ⟨C, hC⟩ := high_terms
  refine ⟨C + a + (a + 1) * 3 + 2 * 3 + 2 * 3 + (a + 1), fun n ι σ _ G E I T l Λ ls kc t dep m pr F k ν Q η h hD hη hE hT hl hM hS hc p1 p2 p3 p4 n1 n2 n3 => ?_⟩
  have dl := depths_le n1
  have b1 : G.b < 2 ^ depths G := by
    have h1 : 1 + G.b.toNat ≤ 2 ^ depths G := Nat.le_pow_clog (by norm_num) _
    have h2 : ((1 + G.b.toNat : ℕ) : ℤ) ≤ ((2 ^ depths G : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at h2
    have := Int.self_le_toNat G.b
    omega
  have l1 := lt_L n
  have l3 : 2 ^ (3 * L n) = 2 ^ L n * 2 ^ L n * 2 ^ L n := by rw [← pow_add, ← pow_add]; congr 1; ring
  have l2 : L n < 2 ^ L n := Nat.lt_two_pow_self
  obtain ⟨r1, r2, r3, r4⟩ := hC ι σ G E I F kc T l Λ ls t (depths G) (3 * L n) ⌊η * Q⌋₊ pr dep m k ν h (hD.dense hη) hE hT hl hM hS hc p1 b1 fun c hc' => by
    obtain ⟨q1, q2⟩ := n3 c hc'
    have one : 1 ≤ 2 ^ L n * 2 ^ L n := Nat.mul_le_mul (by omega : 1 ≤ _) (by omega : 1 ≤ _)
    constructor
    · have h1 : n + 2 ≤ 2 ^ (3 * L n) := by rw [l3]; exact (by omega : n + 2 ≤ 1 * 2 ^ L n).trans (Nat.mul_le_mul_right _ one)
      have h2 : ((n + 2 : ℕ) : ℤ) ≤ ((2 ^ (3 * L n) : ℕ) : ℤ) := by exact_mod_cast h1
      push_cast at h2; omega
    · rw [l3]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  exact ⟨r1, r2, r3, r4.trans (factors_le n C a pr t (depths G) (dep * m) _ p2 p3 dl p4)⟩

/-- The trivial list of corrections: every request by itself. -/
theorem shared_all {ι : Type} (G : High.Group ι) : ∃ ls ν, G.Shared ls ν := by
  refine ⟨(List.range G.b.toNat).map fun i : ℕ => ((i : ℤ), (i : ℤ)), _, fun i h1 h2 => ?_, fun w hw i _ _ h3 h4 => ?_, le_rfl⟩
  · have m : i.toNat ∈ List.range G.b.toNat := by rw [List.mem_range]; omega
    exact ⟨_, List.mem_map.2 ⟨i.toNat, m, rfl⟩, (Int.toNat_of_nonneg h1).le, (Int.toNat_of_nonneg h1).ge⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hw
  obtain rfl : i = j := le_antisymm h4 h3
  exact ⟨⟨rfl, rfl⟩, fun _ _ _ => rfl⟩

/-- **eq:sum-osc.**  "Let each block choose, for each layer that it uses, an interval `I*` of pivots and a request `i*` whose end is an end of the rectangle, such that in each layer the intervals form an ordered list and the requests do not decrease along it.  We claim `Σ osc_{I*} Δ_{i*} ≲ k + Σ_γ k_γ`, where the sum is over all blocks and layers."

`Δ_i = G.g c i`; the factor is `4 (dep · m) + 4`, which is `≲ 1`. -/
theorem eq_sum_osc {ι : Type} {G : High.Group ι} {T : High.Tree ι} {l : ℤ → ℤ} {Λ : ℤ} {kc : ι → ℕ} {t dep m k : ℕ} (h : G.Ok t) (hT : G.InTree T dep m) (hl : G.Low l Λ) (hM : Way (G.dom l) k G.fh G.f) (hE : G.Events kc) (S : ι → List High.Group.Strip) (hS : ∀ c ∈ G.vis, G.Strips c (S c)) :
    (G.vis.map fun c => ((S c).map fun s => osc s.lo s.hi (G.g c s.i)).sum).sum ≤ (4 * (dep * m) + 4 : ℕ) * ((k + sumL G.vis kc : ℕ) : ℤ) := by
  obtain ⟨ls, ν, hν⟩ := shared_all G
  obtain ⟨u, v, -, B, s1, -⟩ := budget_of_masks h hT hl hM hν hE
  refine (High.sum_le_cast fun c hc => B.osc c hc _ (hS c hc)).trans ?_
  have e : sumL G.vis (fun c => 2 * u c + 4 * kc c) = sumL G.vis u * 2 + sumL G.vis kc * 4 := by simp only [Nat.mul_comm 2, Nat.mul_comm 4, High.sumL_add, High.sumL_mul]
  rw [e]
  have : sumL G.vis u * 2 + sumL G.vis kc * 4 ≤ (4 * (dep * m) + 4) * (k + sumL G.vis kc) := by nlinarith [Nat.zero_le (dep * m * sumL G.vis kc), Nat.zero_le (dep * m * k)]
  exact_mod_cast this

end RangeLIS.Curve.Text
