module

public import RangeLIS.BelowHalf.Grid

/-!
# Range LIS with both operations below `√n`, part 1: reflection, boxes, order of the scores

About any list of points `Z` sorted by column (`WaveLIS.Sorted`), so also about the grid of a file (`gridOf_sorted` in `GridPhase.lean`) and about its
reflection. Vertices are arbitrary: they may lie in the row or column of a point.

* `score_turn`: rotation by half a turn keeps scores and exchanges the two ends. `turn_turn`, `turn_erase`, `turn_even`: it is its own
  inverse, it takes a removed point to a removed point, and in a grid of even size it makes even points odd.
* `score_box`: a score needs only the points of its box. `boxOf_erase`, `boxOf_erase_off`: an event inside the box is an event of the local
  grid, one outside does not change it.
* `strip_monge`, `strip_start`, `strip_end`, `strip_join`: for `H(i, j)` in a strip of columns: increasing differences, one step of either
  end is worth 0 or 1, and two neighbouring strips compose by maximising over the height between them.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open WaveLIS (Point score interior Sorted)

variable {Z : List Point}

/-! ### Reflection -/

theorem turnP_turnP (X Y : ℤ) (z : Point) : turnP X Y (turnP X Y z) = z := by
  ext <;> simp [turnP]

theorem turnV_turnV (X Y : ℤ) (u : Point) : turnV X Y (turnV X Y u) = u := by
  ext <;> simp [turnV]

theorem sorted_turn (X Y : ℤ) (hZ : Sorted Z) : Sorted (turn X Y Z) := by
  unfold turn Sorted
  rw [List.pairwise_reverse, List.pairwise_map]
  refine List.Pairwise.imp (fun {a b} (h : a.1 < b.1) => ?_) hZ
  change X + 1 - b.1 < X + 1 - a.1
  omega

theorem turn_erase (X Y : ℤ) (hZ : Sorted Z) (z : Point) : turn X Y (Z.erase z) = (turn X Y Z).erase (turnP X Y z) := by
  have inj : Function.Injective (turnP X Y) := Function.LeftInverse.injective (turnP_turnP X Y)
  have nd : Z.Nodup := hZ.imp fun h e => h.ne (congrArg Prod.fst e)
  unfold turn
  rw [List.map_erase inj]
  exact (List.reverse_perm _).nodup_iff.1 (by simpa using (List.nodup_map_iff inj).2 nd) |> fun nd' => by
    rw [List.Nodup.erase_eq_filter nd', List.Nodup.erase_eq_filter (List.nodup_reverse.2 nd'), List.filter_reverse]

/-- **Reflection keeps scores**, with the two ends exchanged. -/
theorem score_turn (X Y : ℤ) (Z : List Point) (u v : Point) :
    score (turn X Y Z) (turnV X Y v) (turnV X Y u) = score Z u v := by
  have e : ∀ z, interior (turnV X Y v) (turnV X Y u) (turnP X Y z) = interior u v z := fun z => by
    rw [Bool.eq_iff_iff]
    simp only [WaveLIS.interior, decide_eq_true_eq]
    change (X - v.1 < X + 1 - z.1 ∧ Y - v.2 < Y + 1 - z.2 ∧ X + 1 - z.1 ≤ X - u.1 ∧ Y + 1 - z.2 ≤ Y - u.2) ↔ _
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith [Int.add_one_le_of_lt h1], by linarith [Int.add_one_le_of_lt h2]⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith [Int.add_one_le_of_lt h1], by linarith [Int.add_one_le_of_lt h2]⟩
  have f : (turn X Y Z).filter (interior (turnV X Y v) (turnV X Y u)) = turn X Y (Z.filter (interior u v)) := by
    unfold turn
    rw [List.filter_reverse, List.filter_map]
    congr 2
    exact List.filter_congr fun z _ => e z
  unfold score
  rw [f]
  congr 1
  have le : ∀ l : List ℤ, ∀ c : ℤ, DynLIS.lis l ≤ DynLIS.lis (l.map (c - ·)).reverse := fun l c => by
    obtain ⟨s, hs, hinc, hlen⟩ := DynLIS.exists_lis l
    have := DynLIS.le_lis (hs.map (c - ·)).reverse (by
      rw [List.pairwise_reverse, List.pairwise_map]
      exact hinc.imp fun h => by omega)
    simpa [hlen] using this
  have m : ∀ W : List Point, (turn X Y W).map Prod.snd = ((W.map Prod.snd).map (Y + 1 - ·)).reverse := fun W => by
    simp [turn, turnP, List.map_reverse, Function.comp_def]
  rw [m]
  refine le_antisymm ?_ (le _ _)
  refine (le _ (Y + 1)).trans (le_of_eq ?_)
  congr 1
  simp [List.map_reverse, Function.comp_def]

/-- In a grid of even size, reflected points have odd coordinates and reflected vertices even ones: they never meet. -/
theorem turn_even {X Y : ℤ} (hX : Even X) (hY : Even Y) (hZ : ∀ z ∈ Z, Even z.1 ∧ Even z.2) :
    (∀ z ∈ turn X Y Z, Odd z.1 ∧ Odd z.2) ∧ ∀ u : Point, Even u.1 → Even u.2 → Even (turnV X Y u).1 ∧ Even (turnV X Y u).2 := by
  refine ⟨fun z hz => ?_, fun u h1 h2 => ⟨hX.sub h1, hY.sub h2⟩⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hz)
  obtain ⟨h1, h2⟩ := hZ w hw
  exact ⟨(hX.add_odd odd_one).sub_even h1, (hY.add_odd odd_one).sub_even h2⟩

/-! ### Boxes -/

theorem score_box {u v p q : Point} (h1 : u ≤ p) (h2 : q ≤ v) : score (boxOf u v Z) p q = score Z p q := by
  unfold score boxOf
  rw [List.filter_filter]
  congr 3
  refine List.filter_congr fun z _ => ?_
  rw [Bool.and_eq_left_iff_imp]
  simp only [WaveLIS.interior, decide_eq_true_eq]
  rintro ⟨a, b, c, d⟩
  exact ⟨h1.1.trans_lt a, h1.2.trans_lt b, c.trans h2.1, d.trans h2.2⟩

theorem sorted_box (u v : Point) (hZ : Sorted Z) : Sorted (boxOf u v Z) := by
  exact hZ.filter _

theorem boxOf_erase (u v z : Point) (Z : List Point) : boxOf u v (Z.erase z) = (boxOf u v Z).erase z := by
  unfold boxOf
  induction Z with
  | nil => rfl
  | cons a Z ih =>
    by_cases h : a = z
    · subst h
      rw [List.erase_cons_head, List.filter_cons]
      split_ifs with h1
      · rw [List.erase_cons_head]
      · rw [List.erase_of_not_mem fun hm => h1 (List.mem_filter.1 hm).2]
    · rw [List.erase_cons_tail (by simpa using h), List.filter_cons, List.filter_cons, ih]
      split_ifs
      · rw [List.erase_cons_tail (by simpa using h)]
      · rfl

theorem boxOf_erase_off {u v z : Point} (h : interior u v z = false) (Z : List Point) : boxOf u v (Z.erase z) = boxOf u v Z := by
  rw [boxOf_erase, List.erase_of_not_mem fun hm => by simpa [h] using (List.mem_filter.1 hm).2]

/-! ### Scores in a strip of columns -/

/-- Increasing differences. -/
theorem strip_monge (hZ : Sorted Z) {a b i i' j j' : ℤ} (hab : a ≤ b) (h1 : i ≤ i') (h2 : i' ≤ j) (h3 : j ≤ j') :
    strip Z a b i j' + strip Z a b i' j ≤ strip Z a b i j + strip Z a b i' j' := by
  have := (WaveLIS.grid_monge (X := Z) (p := (a, i)) (u := (a, i')) (q := (b, j)) (v := (b, j')) hZ ⟨le_rfl, h1⟩ ⟨le_rfl, h3⟩
    ⟨hab, (h1.trans h2).trans h3⟩ ⟨hab, h2⟩).2.2
  exact this

theorem strip_start (hZ : Sorted Z) (a b i j : ℤ) : strip Z a b (i + 1) j ≤ strip Z a b i j ∧ strip Z a b i j ≤ strip Z a b (i + 1) j + 1 := by
  exact WaveLIS.key_step hZ a i (b, j)

theorem strip_end (hZ : Sorted Z) (a b i j : ℤ) : strip Z a b i j ≤ strip Z a b i (j + 1) ∧ strip Z a b i (j + 1) ≤ strip Z a b i j + 1 := by
  have h := WaveLIS.key_step (sorted_turn b (j + 1) hZ) 0 0 (b - a, j + 1 - i)
  have e1 := score_turn b (j + 1) Z (a, i) (b, j)
  have e2 := score_turn b (j + 1) Z (a, i) (b, j + 1)
  simp only [turnV, sub_self, add_sub_cancel_left] at e1 e2
  unfold strip
  rw [← e1, ← e2]
  simpa using h

/-- Two neighbouring strips. -/
theorem strip_join (hZ : Sorted Z) {a c b i j : ℤ} (h1 : a ≤ c) (h2 : c ≤ b) (hij : i ≤ j) :
    (∀ t, i ≤ t → t ≤ j → strip Z a c i t + strip Z c b t j ≤ strip Z a b i j) ∧
      ∃ t, i ≤ t ∧ t ≤ j ∧ strip Z a b i j = strip Z a c i t + strip Z c b t j := by
  refine ⟨fun t t1 t2 => WaveLIS.score_join hZ (show ((a, i) : Point) ≤ (c, t) from ⟨h1, t1⟩) (show ((c, t) : Point) ≤ (b, j) from ⟨h2, t2⟩), ?_⟩
  obtain ⟨C, hC, e⟩ := WaveLIS.realize hZ (a, i) (b, j)
  obtain ⟨s1, s2, s3⟩ := WaveLIS.split_vertical hZ hC e ⟨h1.trans h2, hij⟩ c h1 h2
  exact ⟨_, s1.2, s2.2, s3⟩

end RangeLIS.BelowHalf
