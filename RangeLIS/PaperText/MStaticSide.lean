import RangeLIS.PaperText.MStaticGrid

set_option linter.style.longLine false

/-!
# Appendix C of paper 1, 2: "West or south", and what the first references are

The new lemma `lem:side` of the text (`side_mono`, `side_link`), and that the test of the program is the one of the text (`test_right`).

Here `p` is a pivot in the coordinates that the program gets, `K4.dbl p` the same pivot in the coordinates of `V`, and `sc Z p u` is `σ_i(u)` for `p = p_i` and `u ≥ p_i`.
-/

namespace RangeLIS.PaperText.Cube.Static

open RangeLIS.PaperText DynLIS WaveLIS DirectLIS DynLIS.CubeOuter DynLIS.CubeBlock DynLIS.CubeBlock.K4 RangeLIS.Steps

/-- "We say that the source `i` *prefers west* at `u` if (i) `W(u)` exists and its position is at least that of `p_i`, and (ii) `Σ(u)` does not exist, or its key is less than that of
`p_i`, or `σ_i(W(u)) ≥ σ_i(Σ(u))`." -/
def PrefersWest (V : Set Point) (Z : DirectLIS.Grid) (p u : Point) : Prop :=
  ∃ w, IsWest V u w ∧ (K4.dbl p).1 ≤ w.1 ∧ ((∀ s, ¬ IsSouth V u s) ∨ ∃ s, IsSouth V u s ∧ (s.2 < (K4.dbl p).2 ∨ sc Z p s ≤ sc Z p w))

variable {V : Set Point} {n : ℕ} {src : List Point} {Z : DirectLIS.Grid} {p u w s : Point} {i j : ℕ}

theorem IsWest.eq (h : IsWest V u w) (h' : IsWest V u s) : w = s :=
  Prod.ext (le_antisymm (h'.2.2.2 w h.1 h.2.1 h.2.2.1) (h.2.2.2 s h'.1 h'.2.1 h'.2.2.1)) (h.2.1.trans h'.2.1.symm)

theorem IsSouth.eq (h : IsSouth V u w) (h' : IsSouth V u s) : w = s :=
  Prod.ext (h.2.1.trans h'.2.1.symm) (le_antisymm (h'.2.2.2 w h.1 h.2.1 h.2.2.1) (h.2.2.2 s h'.1 h'.2.1 h'.2.2.1))

/-- "The two scores are compared only if `p_i ≤ W(u)` and `p_i ≤ Σ(u)`: if (i) holds and the key of `Σ(u)` is at least that of `p_i`, then `W(u)` has the larger key `u₂`, and `Σ(u)`
has the larger position `u₁`." -/
theorem side_compared (hw : IsWest V u w) (hs : IsSouth V u s) (h1 : (K4.dbl p).1 ≤ w.1) (h2 : (K4.dbl p).2 ≤ s.2) : K4.dbl p ≤ w ∧ K4.dbl p ≤ s := by
  obtain ⟨-, w2, w3, -⟩ := hw
  obtain ⟨-, s2, s3, -⟩ := hs
  exact ⟨⟨h1, by omega⟩, ⟨by omega, h2⟩⟩

/-- **lem:side (a).** "If `i` prefers west at `u`, then so does every `i' > i`." -/
theorem side_mono (H : Plane src Z) (h : i < j) (hj : j < src.length) (hp : PrefersWest V Z (srcAt src i) u) : PrefersWest V Z (srcAt src j) u := by
  obtain ⟨a1, a2⟩ := srcAt_lt H.anti h hj
  obtain ⟨w, hw, h1, h2⟩ := hp
  refine ⟨w, hw, show 2 * _ ≤ _ by have : 2 * (srcAt src i).1 ≤ w.1 := h1; omega, h2.imp id ?_⟩
  rintro ⟨s, hs, h3⟩
  refine ⟨s, hs, ?_⟩
  by_cases h5 : s.2 < (K4.dbl (srcAt src j)).2
  · exact .inl h5
  · have k5 : 2 * (srcAt src j).2 ≤ s.2 := not_lt.1 h5
    obtain ⟨b1, b2⟩ := side_compared (p := srcAt src i) hw hs h1 (show 2 * _ ≤ _ by omega)
    have h1' : (K4.dbl (srcAt src j)).1 ≤ w.1 := show 2 * _ ≤ _ by have : 2 * (srcAt src i).1 ≤ w.1 := h1; omega
    obtain ⟨c1, c2⟩ := side_compared (p := srcAt src j) hw hs h1' (not_lt.1 h5)
    refine .inr (sc_later H.sorted ⟨a1.le, a2.le⟩ ⟨?_, ?_⟩ b1 c2 (h3.resolve_left (show ¬ s.2 < 2 * _ by omega)))
    · have := hw.2.2.1; have := hs.2.1; omega
    · have := hw.2.1; have := hs.2.2.1; omega

/-- The place `q` of the element before `u`, as the program carries it along. -/
theorem exists_prev (pre : List Spot) : ∃ q, Prev pre q := by
  rcases List.eq_nil_or_concat pre with rfl | ⟨l, s, rfl⟩
  · exact ⟨_, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨s.at, .inr ⟨l, s, by rw [List.concat_eq_append], rfl⟩⟩

/-- **The test is that of the text.** What the program knows of `u` (the position of `W(u)`, the key of `Σ(u)`) decides whether the source prefers west; `isWest` is what the pass computes
(`Fit.test`). "At a pivot or a point no source prefers west": there `isWest` is false. -/
theorem test_right (H : Plane src Z) (hb : Box n src Z) {pre ss : List Spot} {s : Spot} {q : Point} (hL : arrayOf n src Z = pre ++ s :: ss) (hq : Prev pre q) (hi : i < src.length) :
    (s.kind = 0 → (isWest Z (srcAt src i) (q, s) = true ↔ PrefersWest (Grid n src Z) Z (srcAt src i) s.at)) ∧ (s.kind ≠ 0 → isWest Z (srcAt src i) (q, s) = false) := by
  have hs : s ∈ arrayOf n src Z := by rw [hL]; simp
  have N := net H hb
  have low := H.low _ (srcAt_mem hi)
  constructor
  · intro h0
    obtain ⟨w1, w2⟩ := west_right H hb hs
    obtain ⟨s1, s2⟩ := south_right H hb hL hq
    simp only [isWest, decide_eq_true_eq]
    constructor
    · rintro ⟨-, h1, h2⟩
      refine ⟨_, w1 (by omega), h1, ?_⟩
      by_cases h : q.1 = s.pos
      · have hk : southKey (q, s) = q.2 := by simp [southKey, h]
        rw [hk] at h2
        refine .inr ⟨q, s1 h, h2.imp id fun h2 => ?_⟩
        rwa [show q = (s.pos, q.2) from Prod.ext h rfl]
      · exact .inl (s2 h)
    · rintro ⟨w, hw, h1, h2⟩
      have h3 : s.west ≠ -2 := fun h => w2 h w hw
      obtain rfl := hw.eq (w1 h3)
      have h4 : southKey (q, s) ≤ s.key := by
        unfold southKey; split_ifs with h
        · exact (s1 h).2.2.1.le
        · have := N.low s hs; omega
      refine ⟨⟨h0, hw.2.2.1, h4⟩, h1, ?_⟩
      by_cases h : q.1 = s.pos
      · have hk : southKey (q, s) = q.2 := by simp [southKey, h]
        rw [hk]
        rcases h2 with h2 | ⟨s', h2, h5⟩
        · exact absurd (s1 h) (h2 q)
        · obtain rfl := h2.eq (s1 h)
          refine h5.imp id fun h5 => ?_
          rwa [show s' = (s.pos, s'.2) from Prod.ext h rfl] at h5
      · have hk : southKey (q, s) = -2 := by simp [southKey, h]
        rw [hk]; exact .inl (by omega)
  · intro h0
    simp only [isWest, decide_eq_false_iff_not]
    exact fun h => h0 h.1.1

/-- **lem:side (b).** "Let `p_i ≤ u`. If `i` prefers west at `u`, then `p_i ≤ W(u)` and `σ_i(u) = σ_i(W(u))`. Otherwise `p_i ≤ Σ(u)` and `σ_i(u) = σ_i(Σ(u))`." -/
theorem side_link (H : Plane src Z) (hb : Box n src Z) {s : Spot} (hs : s ∈ arrayOf n src Z) (h0 : s.kind = 0) (hi : i < src.length) (ho : K4.dbl (srcAt src i) ≤ s.at) :
    (PrefersWest (Grid n src Z) Z (srcAt src i) s.at → ∃ w, IsWest (Grid n src Z) s.at w ∧ K4.dbl (srcAt src i) ≤ w ∧ sc Z (srcAt src i) s.at = sc Z (srcAt src i) w) ∧
    (¬ PrefersWest (Grid n src Z) Z (srcAt src i) s.at → ∃ w, IsSouth (Grid n src Z) s.at w ∧ K4.dbl (srcAt src i) ≤ w ∧ sc Z (srcAt src i) s.at = sc Z (srcAt src i) w) := by
  obtain ⟨pre, ss, hL⟩ := List.append_of_mem hs
  obtain ⟨q, hq⟩ := exists_prev pre
  have low := H.low _ (srcAt_mem hi)
  have two := from_two H (net H hb) hL hq h0 hi ho
  have le : ∀ {w}, K4.dbl (srcAt src i) ≤ w → w ≤ s.at → sc Z (srcAt src i) w ≤ sc Z (srcAt src i) s.at := fun h h' => sc_mono H.sorted h h'
  constructor
  · rintro ⟨w, hw, h1, h2⟩
    have hle : K4.dbl (srcAt src i) ≤ w := ⟨h1, by rw [hw.2.1]; exact ho.2⟩
    refine ⟨w, hw, hle, le_antisymm ?_ (le hle ⟨hw.2.2.1.le, hw.2.1.le⟩)⟩
    have hww : s.west ≠ -2 := fun h => (west_right H hb hs).2 h w hw
    obtain rfl := hw.eq ((west_right H hb hs).1 hww)
    rcases two with ⟨-, h⟩ | ⟨a, b, h⟩
    · exact h
    · have hS := (south_right H hb hL hq).1 a
      rcases h2 with h2 | ⟨s', h2, h5⟩
      · exact absurd hS (h2 q)
      · obtain rfl := h2.eq hS
        have h6 := h5.resolve_left (show ¬ _ < 2 * _ by omega)
        rw [show ((s.pos, s'.2) : Point) = s' from Prod.ext a.symm rfl] at h
        exact h.trans h6
  · intro hn
    rcases two with ⟨a, h⟩ | ⟨a, b, h⟩
    · have hW := (west_right H hb hs).1 (by omega)
      have h3 : ∃ s', IsSouth (Grid n src Z) s.at s' ∧ ¬ (s'.2 < (K4.dbl (srcAt src i)).2 ∨ sc Z (srcAt src i) s' ≤ sc Z (srcAt src i) (s.west, s.key)) := by
        by_contra hc
        refine hn ⟨_, hW, a, ?_⟩
        by_cases he : ∃ s', IsSouth (Grid n src Z) s.at s'
        · obtain ⟨s', hs'⟩ := he
          exact .inr ⟨s', hs', by_contra fun h => hc ⟨s', hs', h⟩⟩
        · exact .inl (not_exists.1 he)
      obtain ⟨s', h4, h5⟩ := h3
      rw [not_or, not_lt, not_le] at h5
      have h6 := (side_compared hW h4 a h5.1).2
      exact ⟨s', h4, h6, le_antisymm (h.trans h5.2.le) (le h6 ⟨h4.2.1.le, h4.2.2.1.le⟩)⟩
    · have hS := (south_right H hb hL hq).1 a
      have h6 : K4.dbl (srcAt src i) ≤ q := ⟨by rw [a]; exact ho.1, b⟩
      rw [show ((s.pos, q.2) : Point) = q from Prod.ext a.symm rfl] at h
      exact ⟨q, hS, h6, le_antisymm h (le h6 ⟨a.le, hS.2.2.1.le⟩)⟩

/-- "For a point `u` [the reference] is `(u-(1,1),1)`, by lem:grid": `u-(1,1)` is in `V`, `p_i ≤ u-(1,1)`, and `σ_i(u) = σ_i(u-(1,1)) + 1`. -/
theorem at_point (H : Plane src Z) (hb : Box n src Z) {s : Spot} (hs : s ∈ arrayOf n src Z) (h1 : s.kind = 1) (hi : i < src.length) (ho : K4.dbl (srcAt src i) ≤ s.at) :
    (s.pos - 1, s.key - 1) ∈ Grid n src Z ∧ K4.dbl (srcAt src i) ≤ (s.pos - 1, s.key - 1) ∧ sc Z (srcAt src i) s.at = sc Z (srcAt src i) (s.pos - 1, s.key - 1) + 1 := by
  obtain ⟨z, z1, z2, s', s1, s2⟩ := (net H hb).head s hs h1
  have hz := H.apart z z1 _ (srcAt_mem hi)
  rw [z2, dbl_le, half_dbl] at ho
  obtain ⟨p1, p2⟩ := score_head H.sorted H.keys z1 ho hz.1 hz.2
  have e1 : s.pos = 2 * z.1 := congrArg Prod.fst z2
  have e2 : s.key = 2 * z.2 := congrArg Prod.snd z2
  have hh : half (s.pos - 1, s.key - 1) = (z.1 - 1, z.2 - 1) := by rw [half]; simp only [Prod.mk.injEq]; omega
  exact ⟨(mem_grid H hb _).2 ⟨s', s1, s2⟩, dbl_le.2 (hh ▸ p1), by rw [sc, sc, hh, z2, half_dbl, p2]⟩

/-- "For a pivot `u` it is `(∅,0)`: as the pivots form an antichain, `p_i ≤ u` only for `u = p_i`." -/
theorem at_pivot (H : Plane src Z) (hb : Box n src Z) {s : Spot} (hs : s ∈ arrayOf n src Z) (h2 : s.kind = 2) (hi : i < src.length) (ho : K4.dbl (srcAt src i) ≤ s.at) :
    s.at = K4.dbl (srcAt src i) ∧ sc Z (srcAt src i) s.at = 0 := by
  obtain ⟨p, p1, p2⟩ := (net H hb).source s hs h2
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 p1
  have hj' := (List.getElem?_eq_some_iff.1 hj).1
  rw [p2, dbl_le, half_dbl, ← srcAt_eq hj] at ho
  have o1 : (srcAt src i).1 ≤ (srcAt src j).1 := ho.1
  have o2 : (srcAt src i).2 ≤ (srcAt src j).2 := ho.2
  have e : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have := srcAt_lt H.anti h hj'; omega
    · exact h
    · have := srcAt_lt H.anti h hi; omega
  have e' : s.at = K4.dbl (srcAt src i) := by rw [p2, e, srcAt_eq hj]
  exact ⟨e', by rw [e', sc, half_dbl, score_self H.sorted]⟩

/-- The first references: "At the top `I` contains all sources, and `F = V`. The references are `(W(u),0)` and `(Σ(u),0)`. For a point `u` the southern one is `(u-(1,1),1)`. For a pivot `u`
it is `(∅,0)`." The program writes `find - 1` for the place of an element and `j - 1` for the place of `Σ(u)`; `-2` where the text says that something does not exist. -/
theorem first_references (A : Array Spot) (j : ℕ) (q : Point) (s : Spot) :
    (s.kind = 0 → (link A j q s).val = ⟨s.west, southKey (q, s), (some ((find A s.west s.key).val - 1), 0), (some (j - 1), 0)⟩) ∧
    (s.kind = 1 → (link A j q s).val = ⟨-2, -2, (none, 0), (some ((find A (s.pos - 1) (s.key - 1)).val - 1), 1)⟩) ∧
    (s.kind = 2 → (link A j q s).val = ⟨-2, -2, (none, 0), (none, 0)⟩) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [link, h, southKey]

end RangeLIS.PaperText.Cube.Static
