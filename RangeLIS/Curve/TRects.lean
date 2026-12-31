import RangeLIS.Curve.TStatic
import RangeLIS.Curve.RRect
import RangeLIS.Curve.RLegs

/-!
# T1, the description of a score matrix by signed rectangles

**Paper:** `lem:static-index`.

* `strips_sum`: the runs of the first row, each on all rows.
* `drops_spec`: "Find its last `-1` by bisection": for each row of the list one rectangle, at one bisection.
* **`rects_sum`**: if the row `x` differs from the row `x-1` only for the rows of the list, and there by one on the columns `start x … w`, then both lists together describe the matrix.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.BelowHalf.Store (Splits)
open DynLIS.CubeOuter (lg)
open DynLIS.CubeBlock.K3 (last last_iff last_range last_cost_le Down)

theorem rectSum_append (L R : List Rect) (x z : ℤ) : rectSum (L ++ R) x z = rectSum L x z + rectSum R x z := by
  simp only [rectSum, List.map_append, List.sum_append]

theorem rectSum_neg (L : List Rect) (x z : ℤ) : rectSum (L.map fun r => (r.1, -r.2)) x z = -rectSum L x z := by
  induction L with
  | nil => simp [rectSum]
  | cons r L ih =>
    simp only [rectSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; split_ifs <;> ring

/-! ### The first row -/

variable {x₀ x₁ z₀ z₁ : ℤ} {T : Mat} {read : Entry} {start : ℤ → ℤ} {κ n : ℕ}

theorem strips_sum {g : ℤ → ℤ} {R : List Piece} (h : Splits g z₁ z₀ R) {x z : ℤ} (hx : x₀ ≤ x ∧ x ≤ x₁) (h1 : z₀ ≤ z) (h2 : z ≤ z₁) : rectSum (stripsT x₀ x₁ R).val x z = g z := by
  have := (sumOf_splits 1 h).1 z h1 h2
  rw [one_mul] at this
  rw [← this]
  simp only [rectSum, stripsT, val_mapL, List.map_map, rSumOf]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp, hx, true_and, one_mul, and_self]

theorem splits_proper {g : ℤ → ℤ} : ∀ {R : List Piece} {l : ℤ}, Splits g z₁ l R → ∀ r ∈ R, r.1 ≤ r.2.1
  | r :: R, l, ⟨h1, _, h3⟩, q, hq => by
    rcases List.mem_cons.1 hq with rfl | hq
    · omega
    · exact splits_proper h3 q hq

/-! ### The other rows -/

/-- The last column of the row `x` with a drop. -/
def lastDrop (read : Entry) (z₁ : ℤ) (start : ℤ → ℤ) (x : ℤ) : ℤ := (last (start x) z₁ fun z => do
  let u ← read (x - 1) z
  let v ← read x z
  return decide (v < u)).val

/-- What one row says: the readers are right for it and the row before; below its start both rows agree, and from there on the drop is one, then zero. -/
structure DropRow (T : Mat) (read : Entry) (z₀ z₁ : ℤ) (κ : ℕ) (s x : ℤ) : Prop where
  rng : z₀ ≤ s ∧ s ≤ z₁
  before : ∀ z, z₀ ≤ z → z < s → T x z = T (x - 1) z
  one : ∀ z, s ≤ z → z ≤ z₁ → T x z ≤ T (x - 1) z ∧ T (x - 1) z ≤ T x z + 1
  down : ∀ z z', s ≤ z → z ≤ z' → z' ≤ z₁ → T x z' < T (x - 1) z' → T x z < T (x - 1) z
  first : T x s < T (x - 1) s
  read : ∀ z, s ≤ z → z ≤ z₁ → ((read (x - 1) z).val = T (x - 1) z ∧ (read (x - 1) z).cost ≤ κ) ∧ (read x z).val = T x z ∧ (read x z).cost ≤ κ

theorem DropRow.last {x : ℤ} (h : DropRow T read z₀ z₁ κ (start x) x) : (start x ≤ lastDrop read z₁ start x ∧ lastDrop read z₁ start x ≤ z₁) ∧
    ∀ z, z₀ ≤ z → z ≤ z₁ → T x z = T (x - 1) z + if start x ≤ z ∧ z ≤ lastDrop read z₁ start x then -1 else 0 := by
  have hd : Down (start x) z₁ fun z => do let u ← read (x - 1) z; let v ← read x z; return decide (v < u) := fun i j a b c l => by
    simp only [val_bind, val_pure, decide_eq_true_eq] at l ⊢
    rw [(h.read i a (b.trans c)).1.1, (h.read i a (b.trans c)).2.1]
    rw [(h.read j (a.trans b) c).1.1, (h.read j (a.trans b) c).2.1] at l
    exact h.down i j a b c l
  have key := fun z h1 h2 => last_iff hd (i := z) h1 h2
  have r := last_range (fun z => do let u ← read (x - 1) z; let v ← read x z; return decide (v < u)) (show start x ≤ z₁ + 1 by have := h.rng; omega)
  change ∀ z, start x ≤ z → z ≤ z₁ → (_ ↔ z ≤ lastDrop read z₁ start x) at key
  change _ ∧ lastDrop read z₁ start x ≤ z₁ at r
  generalize lastDrop read z₁ start x = w at *
  have key' : ∀ z, start x ≤ z → z ≤ z₁ → (T x z < T (x - 1) z ↔ z ≤ w) := fun z h1 h2 => by
    rw [← key z h1 h2]
    simp only [val_bind, val_pure, decide_eq_true_eq]
    rw [(h.read z h1 h2).1.1, (h.read z h1 h2).2.1]
  refine ⟨⟨(key' _ le_rfl h.rng.2).1 h.first, r.2⟩, fun z h1 h2 => ?_⟩
  by_cases h3 : start x ≤ z
  · have := key' z h3 h2; have := h.one z h3 h2
    split_ifs <;> omega
  · rw [if_neg (by omega), h.before z h1 (by omega), add_zero]

theorem drops_spec : ∀ {xs : List ℤ}, (∀ x ∈ xs, x ≤ x₁ ∧ DropRow T read z₀ z₁ κ (start x) x) → z₁ - z₀ ≤ n →
    (dropsT read x₁ z₁ start xs).val = xs.map (fun x => ((⟨x, x₁, start x, lastDrop read z₁ start x⟩, -1) : Rect)) ∧ (dropsT read x₁ z₁ start xs).cost ≤ (lg n * (2 * κ + 1) + 2) * xs.length + 1
  | [], _, _ => ⟨rfl, by simp [dropsT]⟩
  | x :: xs, h, hn => by
    obtain ⟨h1, h2⟩ := drops_spec (xs := xs) (fun y hy => h y (List.mem_cons_of_mem _ hy)) hn
    have hx := (h x List.mem_cons_self).2
    have c := last_cost_le (N := n) (κ := 2 * κ) (p := fun z => do let u ← read (x - 1) z; let v ← read x z; return decide (v < u)) (lo := start x) (hi := z₁) (by have := hx.rng; omega) fun z a b => by
      have := (hx.read z a b).1.2; have := (hx.read z a b).2.2
      simp only [cost_bind, cost_pure]; omega
    simp only [dropsT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h1, List.map_cons, List.length_cons, lastDrop, true_and]
    have : (lg n * (2 * κ + 1) + 2) * (xs.length + 1) = (lg n * (2 * κ + 1) + 2) * xs.length + lg n * (2 * κ + 1) + 2 := by ring
    omega

theorem sum_one_row : ∀ {xs : List ℤ}, xs.Nodup → ∀ (x c : ℤ), (xs.map fun y => if y = x then c else 0).sum = if x ∈ xs then c else 0
  | [], _, _, _ => by simp
  | y :: xs, h, x, c => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rw [List.map_cons, List.sum_cons, sum_one_row h2]
    by_cases e : y = x
    · subst e; simp [h1]
    · simp [e, Ne.symm e]

/-- **The matrix is the sum of the rectangles.** -/
theorem rects_sum {xs : List ℤ} {R : List Piece} (hR : Splits (T x₀) z₁ z₀ R) (nd : xs.Nodup) (hin : ∀ x ∈ xs, x₀ < x ∧ x ≤ x₁) (h : ∀ x ∈ xs, DropRow T read z₀ z₁ κ (start x) x)
    (same : ∀ x, x₀ < x → x ≤ x₁ → x ∉ xs → ∀ z, z₀ ≤ z → z ≤ z₁ → T x z = T (x - 1) z) (hn : z₁ - z₀ ≤ n) {x z : ℤ} (hx : x₀ ≤ x ∧ x ≤ x₁) (h1 : z₀ ≤ z) (h2 : z ≤ z₁) :
    rectSum ((stripsT x₀ x₁ R).val ++ (dropsT read x₁ z₁ start xs).val) x z = T x z := by
  rw [rectSum_append, strips_sum hR hx h1 h2, (drops_spec (fun x hx => ⟨(hin x hx).2, h x hx⟩) hn).1]
  set D := xs.map (fun x => ((⟨x, x₁, start x, lastDrop read z₁ start x⟩, -1) : Rect)) with hD
  have step : ∀ k : ℕ, x₀ + k ≤ x₁ → T x₀ z + rectSum D (x₀ + k) z = T (x₀ + k) z := fun k => by
    induction k with
    | zero =>
      intro _
      have : rectSum D (x₀ + (0 : ℕ)) z = 0 := by
        rw [hD]
        simp only [rectSum, List.map_map]
        refine List.sum_eq_zero fun v hv => ?_
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
        have := (hin y hy).1
        simp only [Function.comp]; rw [if_neg (by push_cast; omega)]
      rw [this]; simp
    | succ k ih =>
      intro hk
      push_cast at hk ⊢
      have ih := ih (by omega)
      have e : rectSum D (x₀ + (k + 1)) z = rectSum D (x₀ + k) z + if (x₀ + (k + 1)) ∈ xs then (if start (x₀ + (k + 1)) ≤ z ∧ z ≤ lastDrop read z₁ start (x₀ + (k + 1)) then -1 else 0) else 0 := by
        rw [← sum_one_row nd, hD]
        simp only [rectSum, List.map_map]
        rw [← List.sum_map_add]
        congr 1
        refine List.map_congr_left fun y hy => ?_
        simp only [Function.comp]
        by_cases ey : y = x₀ + (k + 1)
        · subst ey
          rw [if_neg (show ¬ ((x₀ + ((k : ℤ) + 1) ≤ x₀ + k ∧ x₀ + (k : ℤ) ≤ x₁) ∧ _) from fun h => by omega), if_pos rfl, zero_add]
          simp only [le_refl, hk, true_and, and_self]
        · rw [if_neg ey, add_zero]
          exact if_congr (by constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨by omega, h'⟩) rfl rfl
      have back : x₀ + ((k : ℤ) + 1) - 1 = x₀ + k := by ring
      rw [e]
      by_cases m : x₀ + ((k : ℤ) + 1) ∈ xs
      · have := (h _ m).last.2 z h1 h2
        rw [back] at this
        rw [if_pos m, this]; omega
      · have := same _ (by omega) hk m z h1 h2
        rw [back] at this
        rw [if_neg m, this]; omega
  have := step (x - x₀).toNat (by omega)
  rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this

/-- All rectangles are proper, and their number. -/
theorem rects_proper {xs : List ℤ} {R : List Piece} {g : ℤ → ℤ} (hR : Splits g z₁ z₀ R) (h0 : x₀ ≤ x₁) (hin : ∀ x ∈ xs, x ≤ x₁) (h : ∀ x ∈ xs, DropRow T read z₀ z₁ κ (start x) x) (hn : z₁ - z₀ ≤ n) :
    Rects ((stripsT x₀ x₁ R).val ++ (dropsT read x₁ z₁ start xs).val) ∧ ((stripsT x₀ x₁ R).val ++ (dropsT read x₁ z₁ start xs).val).length = R.length + xs.length := by
  rw [(drops_spec (fun x hx => ⟨hin x hx, h x hx⟩) hn).1]
  refine ⟨fun r hr => ?_, by simp [stripsT]⟩
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (show r ∈ R.map _ from hr)
    exact ⟨h0, splits_proper hR p hp⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    exact ⟨hin x hx, (h x hx).last.1.1⟩

end RangeLIS.Curve
