module

public import RangeLIS.CubeOuter.ColumnBase

/-!
# One column: the statements `EndsStmt`, `RowsStmt`, `SweepStmt`, `ExternalStmt`, `SkipStmt`, `KeyStmt`, `FloorStmt`

**Proved here, with no hypotheses.**

* *Ends.* Entries are bounded integers, so a best one exists; the thresholds are bounded above, so there is a greatest winner. For `lo` take a
  winner with the fewest row values at or below it: a row value between a smaller winner and `lo` would give a smaller count.
* *Rows.* Up to the next row value the score does not change, and the profile only grows.
* *Sweep.* If the winners moved the wrong way, uncrossing (`cross`) makes the smaller threshold a winner for the first target too. For the
  greatest winner this contradicts maximality for the second target. For `lo` it is a smaller winner separated from `lo` by a row value, or
  by a step of the profile that is then worth one.
* *External.* The larger profile adds one exactly on the interval. The value drops iff all winners of the higher state are in it. A winner
  below `first` would be separated from `lo` by no row value, and `first` itself, where the higher profile steps, would beat it.
* *Keys, Floor.* Between two neighbouring keys neither the profile nor the points change.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS S5

namespace S5

variable {D : ℤ → ℤ} {X : Grid} {V : Finset ℤ} {a : Option ℤ} {l : ℤ} {q q' : Point}

/-- There is a winner as soon as one threshold is allowed. -/
theorem winner_exists (hD : IsProfile D) (X : Grid) (l : ℤ) (ha : ∀ x ∈ a, x ≤ q.2) : ∃ i, Winner a D X l q i := by
  obtain ⟨B, hB⟩ := profile_bound hD
  let S : Set ℤ := {g | ∃ i, ((∀ x ∈ a, x ≤ i) ∧ i ≤ q.2) ∧ entry D X l i q = g}
  have ne : S.Nonempty := ⟨_, q.2, ⟨ha, le_rfl⟩, rfl⟩
  have bd : BddAbove S := by
    refine ⟨B + X.length, ?_⟩
    rintro g ⟨i, -, rfl⟩
    exact add_le_add (hB i) (score_bound X _ _)
  obtain ⟨i, hi, e⟩ := Int.csSup_mem ne bd
  exact ⟨i, hi, fun i' h1 h2 => by rw [e]; exact le_csSup bd ⟨i', ⟨h1, h2⟩, rfl⟩⟩

theorem winner_eq {i i' : ℤ} (h : Winner a D X l q i) (h' : Winner a D X l q i') : entry D X l i q = entry D X l i' q :=
  le_antisymm (h'.2 i h.1.1 h.1.2) (h.2 i' h'.1.1 h'.1.2)

/-- Uncrossing two winners. -/
theorem uncross (hX : Sorted X) (hq : NW q q') {i k : ℤ} (ik : i ≤ k) (hi : Winner a D X l q' i) (hk : Winner a D X l q k) :
    Winner a D X l q i ∧ Winner a D X l q' k := by
  have c := cross (D := D) (l := l) hX ik hq hk.1.2
  have q2 := hq.2
  have h1 := hk.2 i hi.1.1 (ik.trans hk.1.2)
  have h2 := hi.2 k hk.1.1 (hk.1.2.trans q2)
  refine ⟨⟨⟨hi.1.1, ik.trans hk.1.2⟩, fun i' a b => ?_⟩, ⟨⟨hk.1.1, hk.1.2.trans q2⟩, fun i' a b => ?_⟩⟩
  · have := hk.2 i' a b
    omega
  · have := hi.2 i' a b
    omega

/-- A winner below a step of the profile that is at or below `lo` cannot exist. -/
theorem no_step_below (hD : IsProfile D) (hr : HasRows V X l q.1) {f : Found} (h : Ends a V D X l q f) {i u : ℤ}
    (hi : Winner a D X l q i) (iu : i < u) (uf : u ≤ f.lo) (hu : u ∈ V ∨ D u = D (u - 1) + 1) : False := by
  obtain ⟨hlo, _, _, hall⟩ := h
  rcases hu with hu | hu
  · have := (hall i hi).2 u hu iu
    omega
  · have lt := entry_step (q := q) hD hr iu hu fun v hv iv => by
      have := (hall i hi).2 v hv iv
      omega
    exact lt.not_ge (hi.2 u (fun x hx => (hi.1.1 x hx).trans iu.le) (uf.trans hlo.1.2))

end S5

theorem endsStmt : EndsStmt := by
  intro a V D X l q hD _ ha
  obtain ⟨i₀, h₀⟩ := winner_exists hD X l ha
  obtain ⟨hi, hw, hmax⟩ := Int.exists_greatest_of_bdd (P := Winner a D X l q) ⟨q.2, fun z hz => hz.1.2⟩ ⟨i₀, h₀⟩
  let W : Set ℤ := {i | Winner a D X l q i}
  obtain ⟨lo, hlo, hmin⟩ : ∃ lo, Winner a D X l q lo ∧ ∀ i, Winner a D X l q i → (V.filter (· ≤ lo)).card ≤ (V.filter (· ≤ i)).card := by
    have := WellFounded.has_min (measure fun i : ℤ => (V.filter (· ≤ i)).card).wf W ⟨i₀, h₀⟩
    obtain ⟨m, hm, h⟩ := this
    exact ⟨m, hm, fun i hi => not_lt.1 (h i hi)⟩
  refine ⟨⟨entry D X l lo q, lo, hi⟩, hlo, hw, rfl, fun i h => ⟨hmax i h, fun v hv iv => ?_⟩⟩
  by_contra hle
  have hle : v ≤ lo := not_lt.1 hle
  refine (hmin i h).not_gt (Finset.card_lt_card ⟨Finset.monotone_filter_right V fun _ _ a => le_trans a (iv.le.trans hle), fun sub => ?_⟩)
  have := (Finset.mem_filter.1 (sub (Finset.mem_filter.2 ⟨hv, hle⟩))).2
  omega

theorem rowsStmt : RowsStmt := by
  intro V D X l i v q hD hr iv _ hv
  exact entry_low hD hr (by omega) fun v' hv' h => by
    have := hv v' hv' h
    omega

theorem sweepStmt : SweepStmt := by
  intro a V D X l u q q' f f' hD hX hr hq h h'
  constructor
  · by_contra hlt
    have := (uncross hX hq (not_le.1 hlt).le h'.2.1 h.2.1).2
    exact hlt (h'.2.2.2 _ this).1
  · intro hu uf
    by_contra hlt
    have hlt := not_le.1 hlt
    exact no_step_below hD hr h (uncross hX hq (hlt.le.trans uf) h'.1 h.1).1 hlt uf hu

theorem externalStmt : ExternalStmt := by
  intro a V D D' I X l g q f hD hD' hr hX hV h hg
  obtain ⟨hlo, hhi, hval, hall⟩ := h
  obtain ⟨i, hi, rfl⟩ := hg
  have e := fun k => entry_bump hr X l k q
  have b := fun k => bump_cases (some I) k
  have u1 := hlo.2 i hi.1.1 hi.1.2
  have u2 := hi.2 f.lo hlo.1.1 hlo.1.2
  have u3 := hi.2 f.hi hhi.1.1 hhi.1.2
  have u4 := winner_eq hlo hhi
  have ei := e i
  have el := e f.lo
  have eh := e f.hi
  have bi := b i
  have bl := b f.lo
  have bh := b f.hi
  refine ⟨by omega, fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have x : ∀ k, bump (some I) k = 1 → I.At k := fun k hk => by
      rw [bump_some] at hk
      by_contra hn
      simp [hn] at hk
    exact ⟨x _ (by omega), x _ (by omega)⟩
  · by_contra hne
    have wi : Winner a D' X l q i := ⟨hi.1, fun k h3 h4 => (hlo.2 k h3 h4).trans (by omega)⟩
    have hb : bump (some I) i = 0 := by
      have := winner_eq wi hlo
      omega
    have ih := (hall i wi).1
    have low : i < I.first := by
      by_contra hn
      rw [bump_some, ite_eq_left (show I.At i from ⟨not_lt.1 hn, fun b hb => lt_of_le_of_lt ih (h2.2 b hb)⟩)] at hb
      omega
    have s1 : bump (some I) I.first = 1 := by
      rw [bump_some, ite_eq_left (show I.At I.first from ⟨le_rfl, fun b hb => lt_of_le_of_lt h1.1 (h1.2 b hb)⟩)]
    have s0 : bump (some I) (I.first - 1) = 0 := by
      rw [bump_some, ite_eq_right (fun h => absurd h.1 (by omega))]
    -- the higher profile steps at `first`, by one or two; the first of these steps is enough
    have lt : entry D' X l i q < entry D' X l I.first q := by
      unfold entry
      rw [score_row (i := i) (i' := I.first) hV low.le fun v hv iv => by
        have := (hall i wi).2 v hv iv
        have := h1.1
        omega, hr i, hr I.first, hb, s1]
      have := profile_mono hD low.le
      omega
    exact lt.not_ge (wi.2 _ (fun x hx => (hi.1.1 x hx).trans low.le) (h1.1.trans hlo.1.2))

theorem skipStmt : SkipStmt := by
  intro w I i i' h1 h2 ii hc
  have key : ∀ y, ¬ w.Holds y → (y ≤ i ↔ y ≤ i') := by
    intro y hy
    refine ⟨fun h => h.trans ii, fun h => ?_⟩
    by_contra hn
    exact hy ⟨fun a ha => lt_of_le_of_lt (hc.1 a ha) (not_le.1 hn), fun b hb => h.trans (hc.2 b hb)⟩
  rw [bump_some, bump_some]
  refine if_congr ?_ rfl rfl
  unfold Jump.At
  rw [key _ h1]
  refine and_congr_right fun _ => forall₂_congr fun b hb => ?_
  rw [← not_le, ← not_le, key b (h2 b hb)]

/-! ### What leaves a block -/

theorem keyStmt : KeyStmt := by
  intro S D X l r j j' g g' hD _ hS jj hs hg hg'
  have hc : ∀ k, j < k → k ≤ j' → D k = D (k - 1) := fun k h1 h2 => by
    by_contra hn
    exact hs k (hS.2.2 k (Or.inl hn)) ⟨h1, h2⟩
  have hsc : ∀ i, score X (l, i) (r, j) = score X (l, i) (r, j') := fun i => by
    apply score_congr
    intro z hz
    simp only [Dom, Prod.le_def]
    constructor <;> rintro ⟨h1, h2, h3⟩
    · exact ⟨h1, h2, h3.trans jj⟩
    · refine ⟨h1, h2, ?_⟩
      by_contra hn
      exact hs z.2 (hS.1 z hz h1.1 h2) ⟨not_le.1 hn, h3⟩
  obtain ⟨i, hi, rfl⟩ := hg
  obtain ⟨i', hi', rfl⟩ := hg'
  apply le_antisymm
  · have := hi'.2 i (by simp) (hi.1.2.trans jj)
    unfold entry at this ⊢
    rwa [hsc i]
  · rcases le_or_gt i' j with h | h
    · have := hi.2 i' (by simp) h
      unfold entry at this ⊢
      rwa [hsc i'] at this
    · have := hi.2 j (by simp) le_rfl
      refine le_trans (le_of_eq ?_) this
      unfold entry
      rw [score_low (i := i') (i' := j) (q := (r, j')) (X := X), hsc j, const_of_steps h.le fun k h1 h2 => hc k h1 (h2.trans hi'.1.2)]
      intro z hz h1 h2 h3
      refine ⟨fun h4 => by omega, fun h4 => ?_⟩
      exact absurd ⟨h4, h3⟩ (hs z.2 (hS.1 z hz h1 h2))

theorem floorStmt : FloorStmt := by
  intro S D X l r j g hD hS hs hg
  obtain ⟨i, hi, rfl⟩ := hg
  obtain ⟨b, hb⟩ := profile_floor hD
  have hij : i ≤ j := hi.1.2
  have h0 : D i = 0 := by
    rw [← hb (min b i) (min_le_left _ _)]
    apply const_of_steps (min_le_right _ _)
    intro k _ h2
    by_contra hn
    have := hs k (hS.2.2 k (Or.inl hn))
    omega
  unfold entry
  rw [h0, score_low (i := i) (i' := j) (q := (r, j)), score_zero (q := (r, j)) (Or.inl le_rfl), add_zero]
  intro z hz h1 h2 _
  have := hs z.2 (hS.1 z hz h1 h2)
  omega

end DynLIS.CubeOuter
