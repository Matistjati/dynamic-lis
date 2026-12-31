import RangeLIS.PaperText.QSpec

/-!
# The sums over the outer terms, for any sizes

As `AccountSum.lean` and `AccountBounds.lean` of the library, with free numbers in the place of the powers of `R`.  `L = lg n`; one unit is `K L^e`.

* `extra_le`: what all terms of an outer partition cost besides their points: at most `(Q + 1) s S² + S`, for `s` splits.  "There are `Õ(1 + n/S)` terms".
* **`open_sum`**: an epoch costs `(K + 1) 2^26 L^(e+3) M`, for any `M ≥ n`; it is used with `M = S E`.
* **`push_sum`**, `ask_sum`: an event at all terms that see it, a query at its term, for any price `A ≥ 1` of one term.
* **`Enough`**, `limits_enough`: the limits of the frame are large enough.
-/

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Account (two_le_lg node_le cost_le find_le)
open RangeLIS.PivotAlg (lg)

variable {n S K e : ℕ}

theorem extra_le {Z : List WaveLIS.Point} {x₀ x₁ a b : ℤ} {B V P Q : ℕ} {p : Part} (S1 : 1 ≤ S) (h : IsPart Z x₀ x₁ B V P Q a b p) :
    (p.entries.map fun e => extra S e.term.kind).sum ≤ (Q + 1) * (S * S * p.splits) + S := by
  have S2 : S ≤ S * S := Nat.le_mul_of_pos_left _ S1
  have one : ∀ k, extra S k ≤ S * S := fun k => by cases k; exacts [S2, le_rfl, le_rfl]
  induction h with
  | @leaf a b en h1 h2 h3 h4 => simp [Part.entries, Part.splits, h2, extra]
  | @node a b es L R h1 h2 h3 h4 h5 hL hR ihL ihR =>
    have own : (es.map fun e => extra S e.term.kind).sum ≤ Q * (S * S) := by
      refine (List.sum_le_length_nsmul _ (S * S) fun x hx => ?_).trans ?_
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact one _
      · rw [List.length_map, nsmul_eq_mul, Nat.cast_id]; exact Nat.mul_le_mul_right _ h4
    simp only [Part.splits, Part.entries, List.map_append, List.sum_append]
    have e1 : (Q + 1) * (S * S * (L.splits + R.splits + 1)) = (Q + 1) * (S * S * L.splits) + (Q + 1) * (S * S * R.splits) + (Q * (S * S) + S * S) := by ring
    omega

/-- **An epoch.**  `s` splits, `N` terms, `mass` points in all terms together, `X` the other costs of the terms; the summands are the parts of the program `epochOps.opn`. -/
theorem open_sum {s N m mass X M : ℕ} (hm : m ≤ M) (M1 : 1 ≤ M) (hs : s ≤ (lg n + 1) * M) (hN : N ≤ (perNode 256 n + 1) * s + 1)
    (hM : mass ≤ perNode 256 n * (lg n + 1 + 1) * m) (hX : X ≤ (perNode 256 n + 1) * ((lg n + 1) * M) + M) :
    1 + BelowHalf.nodeCost 256 n * (2 * s + 1 + (lg n + 1 + 1) * m) + (N + 2 * s) + (K * lg n ^ e * (mass + X) + N + 1) + (N + 1) ≤ (K + 1) * 2 ^ 26 * lg n ^ (e + 3) * M := by
  have L2 := two_le_lg n
  have q := node_le n
  have q' := cost_le n
  generalize lg n = L at *
  set A := L ^ 3 * M with hA
  have LA : L * M ≤ A := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) L)
  have h1 : 1 ≤ L * M := Nat.mul_pos (by omega) M1
  have A1 : 1 ≤ A := h1.trans LA
  have MA : M ≤ A := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have L1 : (L + 1) * M ≤ 2 * (L * M) := by
    calc _ ≤ (2 * L) * M := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have s1 : s ≤ 2 * (L * M) := hs.trans L1
  have L22 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ (by omega)
  have big : (perNode 256 n + 1) * (2 * (L * M)) ≤ 2 ^ 20 * A := by
    calc _ ≤ (2 ^ 19 * L ^ 2) * (2 * (L * M)) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [hA]; ring
  have N1 : N ≤ 2 ^ 21 * A := by have := Nat.mul_le_mul_left (perNode 256 n + 1) s1; omega
  have b1 : BelowHalf.nodeCost 256 n * (2 * s + 1 + (L + 1 + 1) * m) ≤ 2 ^ 25 * A := by
    have h2 : (L + 1 + 1) * m ≤ 2 * (L * M) := by
      calc _ ≤ (2 * L) * M := Nat.mul_le_mul (by omega) hm
        _ = _ := by ring
    calc _ ≤ (2 ^ 22 * L ^ 2) * (7 * (L * M)) := Nat.mul_le_mul q' (by omega)
      _ = 2 ^ 22 * 7 * A := by rw [hA]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)
  have b2 : mass + X ≤ 2 ^ 22 * A := by
    have h1 : mass ≤ 2 ^ 19 * A := by
      calc _ ≤ (2 ^ 18 * L ^ 2) * (2 * L) * M := hM.trans (Nat.mul_le_mul (Nat.mul_le_mul q (by omega)) hm)
        _ = _ := by rw [hA]; ring
    have h2 := Nat.mul_le_mul_left (perNode 256 n + 1) L1
    omega
  have p1 : 1 ≤ L ^ e := Nat.one_le_pow _ _ (by omega)
  have b3 := Nat.mul_le_mul_left (K * L ^ e) b2
  have b4 : A ≤ L ^ e * A := Nat.le_mul_of_pos_left _ p1
  have e1 : (K + 1) * 2 ^ 26 * L ^ (e + 3) * M = 2 ^ 26 * (K * L ^ e * A) + 2 ^ 26 * (L ^ e * A) := by rw [hA, pow_add]; ring
  have e2 : K * L ^ e * (2 ^ 22 * A) = 2 ^ 22 * (K * L ^ e * A) := by ring
  rw [e2] at b3
  rw [e1]
  omega

/-- **An event** at the `N` terms that see its point, each for the price `K L^e T`. -/
theorem push_sum {N T : ℕ} (T1 : 1 ≤ T) (hN : N ≤ perNode 256 n * (lg n + 1) + 1) :
    1 + (2 * (perNode 256 n + 1) * (lg n + 1) + 3) + (N * (K * lg n ^ e * T + 2) + 1) ≤ (K + 1) * 2 ^ 23 * lg n ^ (e + 3) * T := by
  obtain ⟨f1, f2⟩ := find_le n
  have L2 := two_le_lg n
  have hN' := hN.trans f2
  generalize 2 * (perNode 256 n + 1) * (lg n + 1) + 3 = F at *
  generalize lg n = L at *
  set A := L ^ 3 * T with hA
  have LA : L ^ 3 ≤ A := Nat.le_mul_of_pos_right _ T1
  have h3 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (by omega)
  have p1 : 1 ≤ L ^ e := Nat.one_le_pow _ _ (by omega)
  have b : N * (K * L ^ e * T + 2) ≤ 2 ^ 20 * (K * L ^ e * A) + 2 ^ 21 * L ^ 3 := by
    calc _ ≤ 2 ^ 20 * L ^ 3 * (K * L ^ e * T + 2) := Nat.mul_le_mul_right _ hN'
      _ = _ := by rw [hA]; ring
  have b4 : A ≤ L ^ e * A := Nat.le_mul_of_pos_left _ p1
  have e1 : (K + 1) * 2 ^ 23 * L ^ (e + 3) * T = 2 ^ 23 * (K * L ^ e * A) + 2 ^ 23 * (L ^ e * A) := by rw [hA, pow_add]; ring
  rw [e1]
  omega

/-- **A query** at the term of its pair. -/
theorem ask_sum {T : ℕ} (T1 : 1 ≤ T) : 1 + (2 * (perNode 256 n + 1) * (lg n + 1) + 3) + K * lg n ^ e * T ≤ (K + 1) * 2 ^ 23 * lg n ^ (e + 3) * T := by
  have h := push_sum (n := n) (K := K) (e := e) (N := 1) T1 (Nat.le_add_left _ _)
  omega

/-! ### The limits -/

/-- The deposit of an event, and the limit of a query. -/
def capU (K e n S : ℕ) : ℕ := K * lg n ^ e * S
def capA (K e n S : ℕ) : ℕ := K * lg n ^ e * sizeA n S

/-- **The limits are large enough** for arrays with `n` cells: `E` deposits pay for `E` events and for the next epoch with the list of its points. -/
structure Enough (u g q : ℕ → ℕ → ℕ) (K e n S : ℕ) : Prop where
  phase : sizeE n S * u n S + (12 * n + 1 + g n S) ≤ sizeE n S * capU K e n S
  setup : 12 * n + 1 + g n S ≤ K * lg n ^ e * (S * sizeE n S)
  query : q n S ≤ capA K e n S

/-- The prices of an epoch that is made of terms with the constants `k`, `d`. -/
def upTo (k d n T : ℕ) : ℕ := (k + 1) * 2 ^ 23 * lg n ^ (d + 3) * T
def newTo (k d n M : ℕ) : ℕ := (k + 1) * 2 ^ 26 * lg n ^ (d + 3) * M

theorem limits_enough (k d : ℕ) (h : Sized n S) :
    Enough (fun n S => upTo k d n S) (fun n S => newTo k d n (S * sizeE n S)) (fun n S => upTo k d n (sizeA n S)) ((k + 1) * 2 ^ 28) (d + 3) n S := by
  have p1 : 1 ≤ lg n ^ (d + 3) := Nat.one_le_pow _ _ (by have := two_le_lg n; omega)
  have n1 : 1 ≤ n := by have := h.S_two; have := h.S_le; omega
  have M1 := h.epoch
  set A := (k + 1) * lg n ^ (d + 3) * (S * sizeE n S) with hA
  have a : S * sizeE n S ≤ A := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos k) p1)
  have e1 : sizeE n S * upTo k d n S = 2 ^ 23 * A := by rw [hA]; unfold upTo; ring
  have e2 : newTo k d n (S * sizeE n S) = 2 ^ 26 * A := by rw [hA]; unfold newTo; ring
  have e3 : sizeE n S * capU ((k + 1) * 2 ^ 28) (d + 3) n S = 2 ^ 28 * A := by rw [hA]; unfold capU; ring
  have e4 : (k + 1) * 2 ^ 28 * lg n ^ (d + 3) * (S * sizeE n S) = 2 ^ 28 * A := by rw [hA]; ring
  refine ⟨?_, ?_, Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by norm_num)))⟩
  · rw [e1, e2, e3]; omega
  · rw [e2, e4]; omega

end RangeLIS.PaperText.Below.Trade
