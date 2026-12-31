module

public import RangeLIS.CubeOuter.Contracts

/-!
# One column: profiles, and scores as a function of the threshold

The lemmas behind `CubeOuter/Column.lean`, for all outer parts. Namespace `DynLIS.CubeOuter.S5`.

* A profile is monotone, not negative, bounded, and zero far below.
* `score_low`: two thresholds between which no point of the strip has a value give the same score.
* `score_anti`, `score_zero`, `score_mono`: a higher threshold gives a smaller score; a threshold at or above the target gives zero;
  a target to the northeast gives a larger score.
* `cross`: the uncrossing inequality `grid_monge` for thresholds, with no hypothesis on feasibility at the start of the strip.
* `entry_low`, `entry_step`: moving a threshold up to a place just below the next row value, or over a step of the profile, does not lose.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.S5

open WaveLIS DirectLIS

variable {D : ℤ → ℤ} {X : Grid} {V : Finset ℤ} {l r i i' j j' : ℤ} {q q' : Point}

/-! ### Profiles -/

theorem profile_mono (h : IsProfile D) (ij : i ≤ j) : D i ≤ D j := by
  obtain ⟨s, hs⟩ := h
  rw [hs, hs]
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right s fun _ _ a => le_trans a ij)

theorem profile_bound (h : IsProfile D) : ∃ B : ℤ, ∀ i, D i ≤ B := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s.card, fun i => by rw [hs]; exact_mod_cast Finset.card_filter_le _ _⟩

theorem profile_floor (h : IsProfile D) : ∃ b : ℤ, ∀ i ≤ b, D i = 0 := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨b, hb⟩ := s.bddBelow
  refine ⟨b - 1, fun i hi => ?_⟩
  rw [hs, Finset.filter_eq_empty_iff.2]
  · simp
  · intro x hx hxi
    have := hb hx
    omega

/-- A function that does not step on `(i, j]` is constant there. -/
theorem const_of_steps (ij : i ≤ j) (h : ∀ k, i < k → k ≤ j → D k = D (k - 1)) : D j = D i := by
  induction j, ij using Int.leInduction with
  | base => rfl
  | succ j ij ih =>
    rw [h (j + 1) (by omega) le_rfl, add_sub_cancel_right]
    exact ih fun k a b => h k a (by omega)

/-! ### Scores -/

theorem score_bound (X : Grid) (p q : Point) : score X p q ≤ X.length := by
  unfold score
  have := lis_le_length ((X.filter (WaveLIS.interior p q)).map Prod.snd)
  rw [List.length_map] at this
  exact_mod_cast this.trans (List.length_filter_le _ _)

/-- Only the points that see a difference matter. -/
theorem score_congr {p p' : Point} (h : ∀ z ∈ X, (Dom p z ∧ z ≤ q) ↔ (Dom p' z ∧ z ≤ q')) : score X p q = score X p' q' := by
  have e : X.filter (WaveLIS.interior p q) = X.filter (WaveLIS.interior p' q') := by
    apply List.filter_congr
    intro z hz
    have := h z hz
    simp only [Dom, Prod.le_def] at this
    simp only [WaveLIS.interior, decide_eq_decide]
    omega
  unfold score
  rw [e]

/-- Thresholds that no value of the strip separates. -/
theorem score_low (h : ∀ z ∈ X, l < z.1 → z.1 ≤ q.1 → z.2 ≤ q.2 → (i < z.2 ↔ i' < z.2)) : score X (l, i) q = score X (l, i') q := by
  apply score_congr
  intro z hz
  have := h z hz
  simp only [Dom, Prod.le_def]
  constructor <;> rintro ⟨⟨a, b⟩, c, d⟩
  · exact ⟨⟨a, (this a c d).1 b⟩, c, d⟩
  · exact ⟨⟨a, (this a c d).2 b⟩, c, d⟩

theorem score_zero (h : q.2 ≤ i ∨ q.1 ≤ l) : score X (l, i) q = 0 := by
  unfold score
  rw [List.filter_eq_nil_iff.2]
  · rfl
  · intro z _
    simp only [WaveLIS.interior, decide_eq_true_eq]
    omega

theorem score_anti (X : Grid) (l : ℤ) (q : Point) (h : i ≤ i') : score X (l, i') q ≤ score X (l, i) q := by
  unfold score
  have : (X.filter (WaveLIS.interior (l, i') q)).Sublist (X.filter (WaveLIS.interior (l, i) q)) := by
    apply List.monotone_filter_right
    intro z hz
    simp only [WaveLIS.interior, decide_eq_true_eq] at hz ⊢
    omega
  exact_mod_cast lis_mono (this.map _)

/-- Uncrossing: `i ≤ i'` and a target `q'` to the northwest of `q`. -/
theorem cross (hX : Sorted X) (ii : i ≤ i') (hq : NW q q') (h : i' ≤ q.2) :
    entry D X l i q' + entry D X l i' q ≤ entry D X l i q + entry D X l i' q' := by
  unfold entry
  obtain ⟨h1, h2⟩ := hq
  rcases le_or_gt l q'.1 with k | k
  · have := (grid_monge (p := (l, i)) (u := (l, i')) hX ⟨le_rfl, ii⟩ ⟨h1, h2⟩ (⟨k, show i ≤ q'.2 by omega⟩ : ((l, i) : Point) ≤ q')
      ⟨show l ≤ q.1 by omega, h⟩).2.2
    omega
  · have := score_anti X l q ii
    rw [score_zero (q := q') (Or.inr k.le), score_zero (q := q') (Or.inr k.le)]
    omega

/-! ### Entries -/

/-- Values of the strip that lie above `i` lie above the row value `v - 1` too. -/
theorem score_row (hr : HasRows V X l q.1) (iv : i ≤ i') (hv : ∀ v ∈ V, i < v → i' < v) : score X (l, i) q = score X (l, i') q :=
  score_low fun z hz a b _ => ⟨hv z.2 (hr z hz a b), fun h => by omega⟩

theorem entry_low (hD : IsProfile D) (hr : HasRows V X l q.1) (iv : i ≤ i') (hv : ∀ v ∈ V, i < v → i' < v) :
    entry D X l i q ≤ entry D X l i' q := by
  unfold entry
  rw [score_row hr iv hv]
  have := profile_mono hD iv
  omega

/-- A step of the profile is worth it. -/
theorem entry_step (hD : IsProfile D) (hr : HasRows V X l q.1) {u : ℤ} (iu : i < u) (hu : D u = D (u - 1) + 1) (hv : ∀ v ∈ V, i < v → u < v) :
    entry D X l i q < entry D X l u q := by
  unfold entry
  rw [score_row hr iu.le hv]
  have := profile_mono hD (show i ≤ u - 1 by omega)
  omega

theorem entry_bump {D' : ℤ → ℤ} {o : Option Jump} (h : Raised D D' o) (X : Grid) (l i : ℤ) (q : Point) :
    entry D' X l i q = entry D X l i q + bump o i := by
  unfold entry
  rw [h i]; ring

theorem bump_cases (o : Option Jump) (i : ℤ) : bump o i = 0 ∨ bump o i = 1 := by
  unfold bump; split_ifs <;> simp

theorem bump_some {I : Jump} : bump (some I) i = if I.At i then 1 else 0 := by simp [bump]

theorem isBest_unique {a : Option ℤ} {g g' : ℤ} (h : IsBest a D X l q g) (h' : IsBest a D X l q g') : g = g' := by
  obtain ⟨i, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ := h
  obtain ⟨i', ⟨⟨h1', h2'⟩, h3'⟩, rfl⟩ := h'
  exact le_antisymm (h3' _ h1 h2) (h3 _ h1' h2')

end DynLIS.CubeOuter.S5
