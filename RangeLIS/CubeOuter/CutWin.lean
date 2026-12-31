module

public import RangeLIS.CubeOuter.CutLink

/-!
# Windows and layers: `CoverStmt`, `HitStmt`, `LoadStmt`, `PivotStmt`

**Proved here, with no hypotheses:** `coverStmt`, `hitStmt`, `loadStmt`, `pivotStmt`.

All four are theorems about the reference program (`Fixed.block`, `scored_bound`, `closed_bound`, `mass_windows`, `pairs_ok`, `antichain`),
carried over to windows with infinite ends by the links of `CutLink.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS

open O2

theorem coverStmt : CoverStmt := by
  intro T M R c X Y l r ω hT _ hY full i j ij
  obtain ⟨w, mw, ai, jb, how⟩ := Block.offered_iff.mp (full i j i j le_rfl ij le_rfl)
  obtain ⟨k, mk, h⟩ := Finset.mem_biUnion.mp mw
  obtain ⟨u, mu, rfl⟩ := Finset.mem_image.mp h
  have fit : (Win.of Y k u).Covers i j := by
    simp only [Fixed.window, Fixed.widenL, Fixed.widenR] at ai jb
    rw [covers_iff]
    split_ifs at ai jb <;> omega
  refine ⟨Win.of Y k u, mem_wins.mpr ⟨k, mk, u, mu, rfl⟩, fit, ?_⟩
  rcases how with ⟨short, _⟩ | ⟨s, z, mz, iz, zj, eq⟩
  · left
    have e : T * 2 ^ k = T * 1 := by simpa [Fixed.window] using short
    have := Nat.eq_of_mul_eq_mul_left hT e
    exact (Nat.pow_eq_one.mp this).resolve_left (by norm_num)
  · right
    rw [Fixed.anchors] at mz
    refine ⟨s, z, ?_, iz.2, zj.2, ?_⟩
    · unfold Win.pivots
      rw [layer_eq hY]
      exact mz
    · rw [← cast_height]; exact eq

theorem hitStmt : HitStmt := by
  intro T M k Y l r y hY hT
  have hc : 0 < 400 * (T * 2 ^ k) := by positivity
  have ch := chunks_of hY hc l r
  have card (P : Win → Prop) [DecidablePred P] (Q : ℤ × ℤ → Prop) [DecidablePred Q]
      (h : ∀ u ∈ Fixed.pairs Y l r (400 * (T * 2 ^ k)), P (Win.of Y k u) → Q u) :
      ((winsOf T M Y l r).filter fun w => w.k = k ∧ P w).card ≤ ((Fixed.pairs Y l r (400 * (T * 2 ^ k))).filter Q).card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := Win.of Y k))
    intro w m
    obtain ⟨m, e, hp⟩ := Finset.mem_filter.mp m
    obtain ⟨u, mu, rfl⟩ := Finset.mem_image.mp (scale_sub k (Finset.mem_filter.mpr ⟨m, e⟩))
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨mu, h u mu hp⟩)
  constructor
  · refine (card _ (Fixed.scored (max (Fixed.bottom Y + 1) (min (Fixed.top Y) y))) fun u mu h => ?_).trans (Fixed.scored_bound ch _).1
    obtain ⟨h1, h2⟩ := (holds_iff k u y).mp h
    obtain ⟨_, _, high⟩ := Fixed.inside ch u mu
    obtain ⟨_, lo, hi, -⟩ := pair_ends hY hc u mu
    exact ⟨show u.1 < _ by omega, show _ ≤ u.2 by omega⟩
  · refine (card _ (Fixed.closed (Fixed.clip Y y)) fun u mu h => ?_).trans (Fixed.closed_bound ch _).1
    obtain ⟨h1, h2⟩ := (covers_iff k u y y).mp h
    obtain ⟨low, mid, high⟩ := Fixed.inside ch u mu
    unfold Fixed.closed Fixed.clip
    omega

theorem loadStmt : LoadStmt := by
  intro T M k Y l r hY hT _
  have hc : 0 < 400 * (T * 2 ^ k) := by positivity
  calc _ ≤ ∑ w ∈ (Fixed.pairs Y l r (400 * (T * 2 ^ k))).image (Win.of Y k), (w.pts Y l r).length :=
        Finset.sum_le_sum_of_subset (scale_sub k)
    _ ≤ ∑ u ∈ Fixed.pairs Y l r (400 * (T * 2 ^ k)), ((Win.of Y k u).pts Y l r).length := Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
    _ = ∑ u ∈ Fixed.pairs Y l r (400 * (T * 2 ^ k)), (dots Y (l, u.1) (r, u.2)).card := Finset.sum_congr rfl fun u _ => pts_card hY k u
    _ ≤ _ := Fixed.mass_windows hY hc l r

theorem pivotStmt : PivotStmt := by
  intro T M c x Y l r hY hT w m
  obtain ⟨k, _, u, mu, rfl⟩ := mem_wins.mp m
  have hc : 0 < 400 * (T * 2 ^ k) := by positivity
  obtain ⟨lt, _, _, h1, h2⟩ := pair_ends hY hc u mu
  refine ⟨fun a h => ?_, ?_, ?_, ?_, fun ps _ mem s => ?_⟩
  · rcases h with h | h
    · by_cases le : u.1 ≤ Fixed.bottom Y
      · simp [Win.of, le] at h
      · have : u.1 = a := by simpa [Win.of, le] using h
        subst this
        exact h1 (not_le.mp le)
    · by_cases le : Fixed.top Y ≤ u.2
      · simp [Win.of, le] at h
      · have : u.2 = a := by simpa [Win.of, le] using h
        subst this
        exact h2 (not_le.mp le)
  · unfold Win.of
    dsimp only
    split_ifs
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr fun e => lt.ne (Option.some.inj e))
  · have := (Fixed.pairs_ok hY hc l r).1 u mu
    rw [pts_of]
    unfold slice height score at this
    rw [Int.toNat_natCast] at this
    exact this.trans (le_of_eq (by change 2 * (400 * (T * 2 ^ k)) = 800 * (T * 2 ^ k); ring))
  · unfold Win.layer
    dsimp only
    split_ifs with h
    · exact h
    · simp
  · have inside (p : Point) (h : p ∈ ps) : p ∈ DirectLIS.layer Y (l, u.1) (r, u.2) x := by
      have := (mem p).mp h
      rw [layer_eq hY] at this
      unfold kept at this
      split_ifs at this
      · exact this
      · exact absurd this (Finset.notMem_empty _)
    refine s.imp_of_mem fun {p q} mp mq h => ?_
    rcases h with h | h
    · refine ⟨h.le, ?_⟩
      have no := antichain hY (inside p mp) (inside q mq)
      by_contra! le
      rcases le.lt_or_eq with lt' | e
      · exact no ⟨lt', h⟩
      · have yp := (mem_dots.mp (Finset.mem_filter.mp (inside p mp)).1).1
        have yq := (mem_dots.mp (Finset.mem_filter.mp (inside q mq)).1).1
        rcases pairwise_total hY yp yq with rfl | t | t
        · exact lt_irrefl _ h
        · exact t.ne e
        · exact t.ne e.symm
    · exact ⟨h.1.le, h.2⟩

end DynLIS.CubeOuter
