module

public import RangeLIS.BelowHalf.Grid
public import RangeLIS.Corridor.Transfer

/-!
# Range LIS with both operations below `√n`, part 1: a score of the doubled grid is a range LIS

* `score_eq_T`: a score of the grid of a file is an entry of the transfer `T` (`RangeLIS/Corridor/Spec.lean`) of the word in the slots
  between the two columns. The thresholds are halved, so an odd vertex is worth as much as the even one below it.
* `wordIn_eq`: if the file holds `A`, its word is `wordOf` of the array.
* **`answer`**: then `LIS(A[l..r])` is the score from `(0, 2 l)` to `(X, 2 r + 2)`, for all `l` and `r` (`0` for `l > r`).

`T` is about words with heights `1, 2, …`, `score` about points with integer coordinates; the link is made here once, so that
later parts can use the lemmas about either.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open WaveLIS (Point score interior)
open Corridor (T Word wordOf)

/-- The heights of the points in a box, from the slots: columns `(a, b]`, rows `(i, j]`; the first slot has number `k`. -/
theorem filter_pointsFrom (a b i j : ℕ) : ∀ (f : Slots) (k : ℕ),
    ((pointsFrom k f).filter (interior ((a : ℤ), (i : ℤ)) ((b : ℤ), (j : ℤ)))).map Prod.snd =
      (((owners ((f.take (b / 2 - k)).drop (a / 2 - k))).map (· + 1)).filter fun h => decide (i / 2 < h ∧ h ≤ j / 2)).map
        fun h : ℕ => 2 * (h : ℤ)
  | [], k => by simp [pointsFrom, owners]
  | c :: f, k => by
    have ih := filter_pointsFrom a b i j f (k + 1)
    -- the first slot is in the window or not
    by_cases hb : b / 2 ≤ k
    · have e1 : b / 2 - k = 0 := by omega
      have e2 : b / 2 - (k + 1) = 0 := by omega
      rw [e2] at ih
      rw [e1]
      simp only [List.take_zero, List.drop_nil] at ih ⊢
      cases c with
      | none => exact ih
      | some p =>
        rw [pointsFrom, List.filter_cons_of_neg, ih]
        simp only [WaveLIS.interior, decide_eq_true_eq]; omega
    have e1 : b / 2 - k = b / 2 - (k + 1) + 1 := by omega
    rw [e1, List.take_succ_cons]
    by_cases ha : a / 2 ≤ k
    · have e2 : a / 2 - k = 0 := by omega
      have e3 : a / 2 - (k + 1) = 0 := by omega
      rw [e3, List.drop_zero] at ih
      rw [e2, List.drop_zero]
      cases c with
      | none => exact ih
      | some p =>
        have e4 : owners (some p :: f.take (b / 2 - (k + 1))) = p :: owners (f.take (b / 2 - (k + 1))) := rfl
        rw [pointsFrom, e4, List.map_cons]
        by_cases hp : i / 2 < p + 1 ∧ p + 1 ≤ j / 2
        · rw [List.filter_cons_of_pos (by simp only [WaveLIS.interior, decide_eq_true_eq]; omega),
            List.filter_cons_of_pos (by simpa using hp), List.map_cons, List.map_cons, ih]
          congr 1
        · rw [List.filter_cons_of_neg (by simp only [WaveLIS.interior, decide_eq_true_eq]; omega),
            List.filter_cons_of_neg (by simpa using hp), ih]
    · have e2 : a / 2 - k = a / 2 - (k + 1) + 1 := by omega
      rw [e2, List.drop_succ_cons]
      cases c with
      | none => exact ih
      | some p =>
        rw [pointsFrom, List.filter_cons_of_neg, ih]
        simp only [WaveLIS.interior, decide_eq_true_eq]; omega

theorem lis_double_le (l : List ℤ) (g : ℤ → ℤ) (h : ∀ x y, x < y → g x < g y) : lis l ≤ lis (l.map g) := by
  obtain ⟨s, hs, hinc, hlen⟩ := exists_lis l
  rw [← hlen, ← List.length_map (f := g)]
  exact le_lis (hs.map _) (List.pairwise_map.2 (hinc.imp fun h' => h _ _ h'))

/-- Doubling all values does not change the LIS. -/
theorem lis_double (l : List ℕ) : lis (l.map fun h : ℕ => 2 * (h : ℤ)) = lis (l.map (Nat.cast : ℕ → ℤ)) := by
  have e : (l.map fun h : ℕ => 2 * (h : ℤ)) = (l.map (Nat.cast : ℕ → ℤ)).map (2 * ·) := by simp [Function.comp_def]
  refine le_antisymm ?_ (e ▸ lis_double_le _ _ fun x y h => by omega)
  have h := lis_double_le (l.map fun h : ℕ => 2 * (h : ℤ)) (· / 2)
  obtain ⟨s, hs, hinc, hlen⟩ := exists_lis (l.map fun h : ℕ => 2 * (h : ℤ))
  obtain ⟨c, hc, rfl⟩ := List.sublist_map_iff.1 hs
  rw [← hlen, List.length_map, ← List.length_map (f := (Nat.cast : ℕ → ℤ))]
  exact le_lis (hc.map _) (List.pairwise_map.2 ((List.pairwise_map.1 hinc).imp fun h => by omega))

/-- **A score is an entry of a transfer.** `a` and `b` are columns, `i` and `j` heights; even or odd. -/
theorem score_eq_T (f : Slots) (a b i j : ℕ) :
    score (gridOf f) (a, i) (b, j) = T (wordIn ((f.take (b / 2)).drop (a / 2))) (i / 2) (j / 2) := by
  have h := filter_pointsFrom a b i j f 0
  rw [Nat.sub_zero, Nat.sub_zero] at h
  rw [Corridor.T_eq, score, gridOf, h]
  exact_mod_cast lis_double _

/-! ### The word of the array -/

/-- A sorted list with the same members is the same list, for a strict order. -/
theorem eq_of_sorted {α : Type} {R : α → α → Prop} (irr : ∀ x y, R x y → ¬ R y x) {l l' : List α} (p : l.Perm l') (h : l.Pairwise R)
    (h' : l'.Pairwise R) : l = l' :=
  p.eq_of_pairwise (fun a b _ _ h1 h2 => absurd h2 (irr a b h1)) h h'

theorem get_some (A : List ℤ) {p : ℕ} (h : p < A.length) : get (A.map some) p = some (A.getD p 0) := by
  simp [RangeLIS.get, h]

/-- All points of the array. -/
theorem pts_all (A : List ℤ) : pts (A.map some) 0 ((A.map some).length - 1) = (List.range A.length).map fun p => (p, A.getD p 0) := by
  refine pos_eq_of_mem_iff (pts_pairwise _ _ _) (List.pairwise_map.2 List.pairwise_lt_range) fun x => ?_
  rw [kt_mem_pts, List.mem_map]
  constructor
  · rintro ⟨-, h2, h3⟩
    have hx := Corridor.lt_length_of_get h3
    rw [List.length_map] at hx
    rw [get_some A hx] at h3
    exact ⟨x.1, List.mem_range.2 hx, Prod.ext rfl (Option.some.inj h3)⟩
  · rintro ⟨p, hp, rfl⟩
    have hp := List.mem_range.1 hp
    exact ⟨Nat.zero_le _, by rw [List.length_map]; omega, get_some A hp⟩

/-- The word of the file is the word of the array. -/
theorem wordIn_eq {A : List ℤ} {f : Slots} (h : Holds A f) : wordIn f = wordOf (A.map some) := by
  have key : (owners f).map (fun p => (p, A.getD p 0)) = keySort (pts (A.map some) 0 ((A.map some).length - 1)) := by
    refine eq_of_sorted (R := fun x y : Pt => key x < key y) (fun x y h1 h2 => lt_asymm h1 h2) ?_ ?_ ?_
    · rw [pts_all]
      exact (h.1.map _).trans (List.perm_insertionSort _ _).symm
    · refine List.pairwise_map.2 (h.2.imp fun {p q} hpq => (key_lt_iff _ _).2 hpq)
    · refine ((keySort_sorted _).and (R := fun x y => key x ≤ key y) ((List.perm_insertionSort _ _).nodup_iff.2 ?_)).imp fun {x y} hxy => ?_
      · exact (pts_pairwise _ _ _).imp fun h e => h.ne (congrArg Prod.fst e)
      · exact lt_of_le_of_ne hxy.1 fun e => hxy.2 (key_inj e)
  rw [wordOf, ← key, List.map_map]
  rfl

/-- **The answer to a query.** -/
theorem answer {A : List ℤ} {f : Slots} (h : Holds A f) (l r : ℕ) :
    (rangeLis (A.map some) l r : ℤ) = score (gridOf f) (0, 2 * l) (wide f, 2 * r + 2) := by
  have e := score_eq_T f 0 (2 * f.length) (2 * l) (2 * r + 2)
  rw [Nat.mul_div_cancel_left _ (by norm_num), List.take_length, Nat.zero_div, List.drop_zero, Nat.mul_div_cancel_left _ (by norm_num),
    show (2 * r + 2) / 2 = r + 1 by omega, wordIn_eq h] at e
  rw [Corridor.arrayStmt, ← e]
  simp [wide]

end RangeLIS.BelowHalf
