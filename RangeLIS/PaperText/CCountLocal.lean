import RangeLIS.PaperText.CCountProbes

/-! # Counts, 2: the number of probes of `Local` -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

variable {Q : ℕ}

/-- Do `f` for each element of a list; the results are collected. -/
def eachA {α : Type} (f : α → Asked (Finset ℕ)) : List α → Asked (Finset ℕ)
  | [] => pure ∅
  | a :: l => do
    let s ← f a
    let t ← eachA f l
    pure (s ∪ t)

theorem eachA_spec {α : Type} (f : α → Asked (Finset ℕ)) {k d : ℕ} (hk : ∀ a, (f a).n ≤ k) (hd : ∀ a, #(f a).val ≤ d) (l : List α) :
    (∀ z, z ∈ (eachA f l).val ↔ ∃ a ∈ l, z ∈ (f a).val) ∧ (eachA f l).n ≤ l.length * k ∧ #(eachA f l).val ≤ l.length * d := by
  induction l with
  | nil => exact ⟨fun z => by simp [eachA, Asked.val_pure], Nat.zero_le _, Nat.zero_le _⟩
  | cons a l ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    unfold eachA
    simp only [Asked.val_bind, Asked.n_bind, Asked.val_pure, Asked.n_pure, List.length_cons]
    have := hk a; have := hd a
    exact ⟨fun z => by simp [mem_union, i1], by rw [add_mul]; omega, (card_union_le _ _).trans (by rw [add_mul]; omega)⟩

/-- "For a single `z` we can test whether `z ∈ J` by a probe in each state." -/
noncomputable def testA (U L : View Q) (z : ℕ) : Asked Bool := do
  let a ← ask L z
  let b ← ask U z
  pure (decide (a.val < b.val))

theorem testA_spec (U L : View Q) (z : ℕ) : ((testA U L z).val = true ↔ (probe L z).val < (probe U z).val) ∧ (testA U L z).n = 2 :=
  ⟨by simp [testA, ask, Asked.val_bind, Asked.val_pure], rfl⟩

open Classical in
/-- The bands: window, first and last column. (F1) lists them. -/
noncomputable def bandsOf (U L : View Q) (k : ℕ) : Finset ((ℕ × ℕ) × ℕ × ℕ) :=
  (((windows U.M U.Y U.P0 U.S).filter fun W => W.1 < k ∧ k ≤ W.2) ×ˢ (range (U.Y+1) ×ˢ range (U.Y+1))).filter fun b =>
    IsBand U.M U.P L.P b.1 k b.2.1 b.2.2

/-- "In each band we find by binary search the first column `z` with `λ↑(z) ≥ r₀`, if there is one." -/
noncomputable def bandA (U L : View Q) (k : ℕ) (b : (ℕ × ℕ) × ℕ × ℕ) : Asked (Finset ℕ) := do
  let s ← bsA (look U fun _ r => decide (sInf (gain U.M U.P L.P b.1.1 k b.2.1 : Set ℕ) ≤ r.lo)) (lgY U.Y) b.2.1 (b.2.2 + 1)
  pure (if s ≤ b.2.2 then {s} else ∅)

open Classical in
/-- `Local`, the returned interval, with the counter: the bands, the walk, the tests, and the two ends. -/
noncomputable def localA (U L : View Q) (k : ℕ) : Asked (Option (ℕ × ℕ)) := do
  let b ← eachA (bandA U L k) (bandsOf U L k).toList
  let w ← walkA U L k (cap L) k
  let g ← eachA (fun z => do
    let t ← testA U L z
    pure (if t then {z} else ∅)) (b ∪ w).toList
  if h : ∃ z, z ∈ g then do
    let lo ← bsA (testA U L) (lgY L.Y) 0 h.choose
    let hi ← bsA (fun z => do
      let t ← testA U L z
      pure (!t)) (lgY L.Y) (h.choose + 1) (L.Y + 1)
    pure (some (lo, hi - 1))
  else pure none

theorem bandA_n (U L : View Q) (k : ℕ) (b : (ℕ × ℕ) × ℕ × ℕ) : (bandA U L k b).n ≤ lgY U.Y ∧ #(bandA U L k b).val ≤ 1 := by
  unfold bandA
  simp only [Asked.val_bind, Asked.n_bind, Asked.val_pure, Asked.n_pure]
  constructor
  · have := bsA_n (p := look U fun _ r => decide (sInf (gain U.M U.P L.P b.1.1 k b.2.1 : Set ℕ) ≤ r.lo)) (k := 1) (fun y => le_rfl) (lgY U.Y) b.2.1 (b.2.2 + 1)
    omega
  · split_ifs <;> simp

/-- **The number of probes of `Local`**: `lg + 2` for each band, `lg + 7` for each round of the walk, `4 lg` for the two ends. For all views, also when a set of
points is not covered: "The cap on the number of rounds keeps this bound for the time also when the set of points is not covered." -/
theorem localA_n (U L : View Q) (hY : U.Y = L.Y) (k : ℕ) :
    (localA U L k).n ≤ #(bandsOf U L k) * (lgY L.Y + 2) + walkLen U L k (cap L) k * (lgY L.Y + 7) + 4 * lgY L.Y := by
  classical
  have b := eachA_spec (bandA U L k) (fun a => (bandA_n U L k a).1) (fun a => (bandA_n U L k a).2) (bandsOf U L k).toList
  obtain ⟨w1, w2, w3⟩ := walkA_spec U L k (cap L) k
  let T := fun z => (do
    let t ← testA U L z
    pure (if t then {z} else ∅) : Asked (Finset ℕ))
  have g := eachA_spec T (k := 2) (d := 1) (fun a => le_rfl)
    (fun a => by change #(if (testA U L a).val = true then {a} else ∅) ≤ 1; split_ifs <;> simp)
    ((eachA (bandA U L k) (bandsOf U L k).toList).val ∪ (walkA U L k (cap L) k).val).toList
  rw [length_toList] at b g
  have u := card_union_le (eachA (bandA U L k) (bandsOf U L k).toList).val (walkA U L k (cap L) k).val
  have b2 := b.2.1; have b3 := b.2.2; have g2 := g.2.1
  rw [w1] at u g2; rw [hY] at b2
  unfold localA
  simp only [Asked.n_bind]
  have e : ∀ {p : Prop} [Decidable p] (x : p → Asked (Option (ℕ × ℕ))) (y : Asked (Option (ℕ × ℕ))) (m : ℕ), (∀ h, (x h).n ≤ m) → y.n ≤ m →
      (if h : p then x h else y).n ≤ m := fun x y m h1 h2 => by split_ifs with h; exacts [h1 h, h2]
  have last := e (p := ∃ z, z ∈ (eachA T ((eachA (bandA U L k) (bandsOf U L k).toList).val ∪ (walkA U L k (cap L) k).val).toList).val)
    (fun h => do
      let lo ← bsA (testA U L) (lgY L.Y) 0 h.choose
      let hi ← bsA (fun z => do
        let t ← testA U L z
        pure (!t)) (lgY L.Y) (h.choose + 1) (L.Y + 1)
      pure (some (lo, hi - 1))) (pure none) (4 * lgY L.Y) (fun h => by
        simp only [Asked.n_bind, Asked.n_pure]
        have h1 := bsA_n (p := testA U L) (k := 2) (fun y => (testA_spec U L y).2.le) (lgY L.Y) 0 h.choose
        have h2 := bsA_n (p := fun z => do
          let t ← testA U L z
          pure (!t)) (k := 2) (fun y => le_rfl) (lgY L.Y) (h.choose + 1) (L.Y + 1)
        omega) (Nat.zero_le _)
  rw [w1] at last ⊢
  have e1 : #(bandsOf U L k) * (lgY L.Y + 2) = #(bandsOf U L k) * lgY L.Y + #(bandsOf U L k) * 2 := by ring
  have e2 : walkLen U L k (cap L) k * (lgY L.Y + 7) = walkLen U L k (cap L) k * (lgY L.Y + 1) + walkLen U L k (cap L) k * 6 := by ring
  have key : ∀ a1 a2 a3 a4 : ℕ, a1 ≤ #(bandsOf U L k) * lgY L.Y → a2 ≤ walkLen U L k (cap L) k * (lgY L.Y + 1) →
      a3 ≤ #(bandsOf U L k) * 2 + walkLen U L k (cap L) k * 6 → a4 ≤ 4 * lgY L.Y →
      a1 + (a2 + (a3 + a4)) ≤ #(bandsOf U L k) * (lgY L.Y + 2) + walkLen U L k (cap L) k * (lgY L.Y + 7) + 4 * lgY L.Y := by intros; omega
  exact key _ _ _ _ b2 w2 (g2.trans (by omega)) last

end RangeLIS.PaperText.Cube
