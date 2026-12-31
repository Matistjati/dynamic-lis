module

public import RangeLIS.BelowHalf.SelJoin

/-!
# Part 4, the shared cold selector: installation

* **`make_does`**: the tree over the runs `a … b`. The nodes at one depth have disjoint intervals of sites (`split_le`), so each unit of oscillation is paid once at each depth, and
  each run at most twice.
* **`build_does`**: the whole tree, from the sites where new runs begin.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Sel

open Steps Ord
open DynLIS.CubeOuter (lg Price)
open DynLIS.CubeBlock.K3 (lt_two_pow_lg)

variable {B : Frame} {S : Src} {F M : PMat} {lo ad : ℤ → ℤ} {es : List ℤ} {o : ℤ → ℕ} {n κ D : ℕ}

/-- `R` has the first sites of the runs `0 … m`, and one more than the last site. -/
structure Starts (B : Frame) (es : List ℤ) (R : Array ℤ) (m : ℕ) : Prop where
  up : ∀ k, k ≤ m → R.getD k 0 < R.getD (k + 1) 0
  low : ∀ k, k ≤ m → B.s0 ≤ R.getD k 0
  high : ∀ k, k ≤ m → R.getD (k + 1) 0 ≤ B.s1 + 1
  inner : ∀ k, k ≤ m → ∀ z, R.getD k 0 ≤ z → z + 1 < R.getD (k + 1) 0 → z + 1 ∉ es

namespace Tree

/-- The bound for `K` that is used for all nodes of a tree of depth at most `D`. -/
def fullCost (n κ D : ℕ) : ℕ := D * (lg n + 2) + 2 * κ + 1

theorem make_does (H : Family B F M lo ad) (R : S.Reads κ B F M lo ad) (hr : Runs B F M es) (ho : Osc M o) (hB : Fits B ad n) {P : Price}
    (hP : Store.FindGood P) {A : Array ℤ} {m : ℕ} (hA : Starts B es A m) : ∀ (d a b : ℕ), d ≤ D → b - a < 2 ^ d → a ≤ b → b ≤ m → let T := make S B A a b
      T.val.Is B F M lo ad es n ∧ T.val.dep ≤ d ∧ (T.val.lo = A.getD a 0 ∧ T.val.hi = A.getD (b + 1) 0 - 1) ∧
        T.cost ≤ (joinCost P n κ (fullCost n κ D) + 1) * (2 * (b - a) + 1 + d * ∑ z ∈ Finset.Ico (A.getD a 0) (A.getD (b + 1) 0 - 1), o z) := by
  intro d
  generalize hJ : joinCost P n κ (fullCost n κ D) = J
  have leaf : ∀ (d a : ℕ), a ≤ m → (one (A.getD a 0) (A.getD (a + 1) 0 - 1)).Is B F M lo ad es n ∧ (one (A.getD a 0) (A.getD (a + 1) 0 - 1)).dep ≤ d ∧
      ((one (A.getD a 0) (A.getD (a + 1) 0 - 1)).lo = A.getD a 0 ∧ (one (A.getD a 0) (A.getD (a + 1) 0 - 1)).hi = A.getD (a + 1) 0 - 1) := fun d a h => by
    have h1 := hA.up a h; have h2 := hA.low a h; have h3 := hA.high a h
    exact ⟨⟨by omega, fun z z1 z2 => hA.inner a h z z1 (by omega)⟩, Nat.zero_le _, rfl, rfl⟩
  induction d with
  | zero =>
    intro a b _ hd hab hb
    obtain rfl : a = b := by rw [pow_zero] at hd; omega
    rw [make]
    simp only [lt_irrefl, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    obtain ⟨x, y, z⟩ := leaf 0 a hb
    exact ⟨x, y, z, Nat.mul_pos (Nat.succ_pos _) (by omega)⟩
  | succ d ih =>
    intro a b hD hd hab hb
    rw [make]
    by_cases h : a < b
    swap
    · obtain rfl : a = b := by omega
      simp only [lt_irrefl, ↓reduceIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      obtain ⟨x, y, z⟩ := leaf (d + 1) a hb
      exact ⟨x, y, z, Nat.mul_pos (Nat.succ_pos _) (by omega)⟩
    rw [pow_succ] at hd
    simp only [h, ↓reduceIte, val_bind, cost_bind, cost_tick]
    generalize hc : (a + b) / 2 = c
    obtain ⟨p1, p2, p3, p4⟩ := ih a c (by omega) (by omega) (by omega) (by omega)
    obtain ⟨q1, q2, q3, q4⟩ := ih (c + 1) b (by omega) (by omega) (by omega) (by omega)
    obtain ⟨j1, j2, j3, j4⟩ := join_does H R hr ho hB hP (D := D) (K := fullCost n κ D) le_rfl p1 q1 (by rw [q3.1, p3.2]; omega) (by omega) (by omega)
    rw [hJ, p3.1, q3.2] at j4
    refine ⟨j1, by omega, ⟨j3.1.trans p3.1, j3.2.trans q3.2⟩, ?_⟩
    have g1 := p1.range; have g2 := q1.range
    rw [p3.1, p3.2] at g1; rw [q3.1, q3.2] at g2
    have sp := split_le (l := A.getD a 0) (m := A.getD (c + 1) 0 - 1) (t := A.getD (b + 1) 0 - 1) o (by omega) (by omega)
    rw [sub_add_cancel] at sp
    generalize ∑ z ∈ Finset.Ico (A.getD a 0) (A.getD (c + 1) 0 - 1), o z = O₁ at *
    generalize ∑ z ∈ Finset.Ico (A.getD (c + 1) 0) (A.getD (b + 1) 0 - 1), o z = O₂ at *
    generalize ∑ z ∈ Finset.Ico (A.getD a 0) (A.getD (b + 1) 0 - 1), o z = O at *
    have e : 2 * (c - a) + 1 + d * O₁ + (2 * (b - (c + 1)) + 1 + d * O₂) = 2 * (b - a) + d * (O₁ + O₂) := by
      rw [Nat.mul_add]; omega
    calc _ ≤ 1 + ((J + 1) * (2 * (c - a) + 1 + d * O₁) + ((J + 1) * (2 * (b - (c + 1)) + 1 + d * O₂) + J * (1 + O))) := by omega
      _ = 1 + (J + 1) * (2 * (b - a) + d * (O₁ + O₂)) + J * (1 + O) := by rw [← e]; ring
      _ ≤ 1 + (J + 1) * (2 * (b - a) + d * O) + J * (1 + O) := by gcongr
      _ ≤ _ := by nlinarith

/-! ### The list of first sites -/

theorem starts_of (hr : Runs B F M es) (h : B.s0 ≤ B.s1) : Starts B es (B.s0 :: (es ++ [B.s1 + 1])).toArray es.length ∧ (es.length : ℤ) ≤ B.s1 - B.s0 := by
  have inc : (B.s0 :: (es ++ [B.s1 + 1])).Pairwise (· < ·) := by
    refine List.pairwise_cons.2 ⟨fun e he => ?_, List.pairwise_append.2 ⟨hr.sorted, List.pairwise_singleton _ _, fun e he f hf => ?_⟩⟩
    · rcases List.mem_append.1 he with he | he
      · exact (hr.range e he).1
      · rw [List.mem_singleton.1 he]; omega
    · rw [List.mem_singleton.1 hf]; have := (hr.range e he).2; omega
  have mem : ∀ e ∈ es, e ∈ B.s0 :: (es ++ [B.s1 + 1]) := fun e he => List.mem_cons_of_mem _ (List.mem_append_left _ he)
  have len : (B.s0 :: (es ++ [B.s1 + 1])).length = es.length + 2 := by simp
  have fst : (B.s0 :: (es ++ [B.s1 + 1])).getD 0 0 = B.s0 := rfl
  have lst : (B.s0 :: (es ++ [B.s1 + 1])).getD (es.length + 1) 0 = B.s1 + 1 := by simp [List.getD_eq_getElem?_getD]
  have arr : ∀ k, (B.s0 :: (es ++ [B.s1 + 1])).toArray.getD k 0 = (B.s0 :: (es ++ [B.s1 + 1])).getD k 0 := fun k => by
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  generalize B.s0 :: (es ++ [B.s1 + 1]) = L at *
  have at' : ∀ k (hk : k < L.length), L.getD k 0 = L[k] := fun k hk => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  have lt : ∀ i j, i < j → j ≤ es.length + 1 → L.getD i 0 < L.getD j 0 := fun i j hij hj => by
    rw [at' i (by omega), at' j (by omega)]
    exact List.pairwise_iff_getElem.1 inc i j (by omega) (by omega) hij
  have le : ∀ i j, i ≤ j → j ≤ es.length + 1 → L.getD i 0 ≤ L.getD j 0 := fun i j hij hj => by
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · exact (lt i j hij hj).le
  have far : ∀ k : ℕ, k ≤ es.length + 1 → B.s0 + k ≤ L.getD k 0 := by
    intro k
    induction k with
    | zero => intro _; rw [fst]; simp
    | succ k ih => intro hk; have := ih (by omega); have := lt k (k + 1) (by omega) hk; push_cast; omega
  refine ⟨⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk z z1 z2 hz => ?_⟩, ?_⟩
  · rw [arr, arr]; exact lt k (k + 1) (by omega) (by omega)
  · rw [arr, ← fst]; exact le 0 k (by omega) (by omega)
  · rw [arr, ← lst]; exact le (k + 1) _ (by omega) le_rfl
  · rw [arr] at z1 z2
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem (mem _ hz)
    rw [← at' j hj] at e
    rcases Nat.lt_or_ge k j with c | c
    · have := le (k + 1) j c (by omega); omega
    · have := le j k c (by omega); omega
  · have := far (es.length + 1) le_rfl; rw [lst] at this; push_cast at this; omega

/-- **Installation.** -/
theorem build_does (H : Family B F M lo ad) (R : S.Reads κ B F M lo ad) (hr : Runs B F M es) (ho : Osc M o) (hB : Fits B ad n) {P : Price}
    (hP : Store.FindGood P) : (build S B es).val.Is B F M lo ad es n ∧ (build S B es).val.dep ≤ lg n ∧ ((build S B es).val.lo = B.s0 ∧ (build S B es).val.hi = B.s1) ∧
      (build S B es).cost ≤ 5 * (1 + es.length) + (joinCost P n κ (fullCost n κ (lg n)) + 1) * (2 * es.length + 1 + lg n * ∑ z ∈ Finset.Ico B.s0 B.s1, o z) := by
  obtain ⟨hA, len⟩ := starts_of hr hB.some
  have h2 := lt_two_pow_lg n
  have h3 := hB.sites
  obtain ⟨a, b, c, d⟩ := make_does (D := lg n) H R hr ho hB hP hA (lg n) 0 es.length le_rfl (by omega) (Nat.zero_le _) le_rfl
  have e0 : (B.s0 :: (es ++ [B.s1 + 1])).toArray.getD 0 0 = B.s0 := by simp [Array.getD_eq_getD_getElem?]
  have e1 : (B.s0 :: (es ++ [B.s1 + 1])).toArray.getD (es.length + 1) 0 = B.s1 + 1 := by simp [Array.getD_eq_getD_getElem?]
  have e2 : (B.s0 :: (es ++ [B.s1 + 1])).toArray.size - 2 = es.length := by simp
  rw [e0, e1, add_sub_cancel_right] at c d
  rw [Nat.sub_zero] at d
  simp only [build, val_bind, cost_bind, val_appendL, cost_appendL, val_toArrayL, cost_toArrayL, e2, List.length_cons, List.length_append, List.length_nil]
  exact ⟨a, b, c, by omega⟩

end Tree

end RangeLIS.BelowHalf.Sel
