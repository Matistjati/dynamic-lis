import RangeLIS.PaperText.CPlanDefs
import RangeLIS.PaperText.DShelf
import RangeLIS.CubeBlock.FaceLegsMain
import RangeLIS.CubeBlock.FaceShortMain

/-!
# (F1) and (F2) for the program of `thm:cube-amortised`, 1: points in `ℕ×ℕ` and points in `ℤ×ℤ`

Section "Score changes" (files `D*.lean`) has its points in `ℤ×ℤ`, the main theorem (files `C*.lean`) in `ℕ×ℕ`.  Here: `ch`, `len`, the
points of a window and an event are the same in both, and the same as `score`, `lis`, `Win.pts` and `Grew` of the library.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText DynLIS WaveLIS DynLIS.CubeOuter DynLIS.CubeBlock

/-- A pair of natural numbers as a pair of integers. -/
def cz (c : ℕ × ℕ) : Legs.Pair := ((c.1 : ℤ), (c.2 : ℤ))

theorem cz_inj {a b : ℕ × ℕ} : cz a = cz b ↔ a = b := by
  unfold cz; rw [Prod.mk.injEq, Prod.ext_iff]; norm_cast

theorem cz_le {a b : ℕ × ℕ} : cz a ≤ cz b ↔ a ≤ b := by
  unfold cz; rw [Prod.le_def, Prod.le_def]; dsimp only; norm_cast

theorem cz_lt {a b : ℕ × ℕ} : Legs.Slt (cz a) (cz b) ↔ SLt a b := by
  unfold cz Legs.Slt SLt; dsimp only; norm_cast

/-- The same points, as pairs of integers. -/
def pz (A : Finset (ℕ × ℕ)) : Finset Legs.Pair := A.image cz

theorem mem_pz {A : Finset (ℕ × ℕ)} {c : ℕ × ℕ} : cz c ∈ pz A ↔ c ∈ A := by
  unfold pz; rw [mem_image]
  exact ⟨fun ⟨a, ha, e⟩ => cz_inj.1 e ▸ ha, fun h => ⟨c, h, rfl⟩⟩

theorem card_pz (A : Finset (ℕ × ℕ)) : #(pz A) = #A := card_image_of_injective _ fun _ _ h => cz_inj.1 h

variable {M Y : ℕ} {A P : Finset (ℕ × ℕ)} {c : ℕ × ℕ} {W : ℕ × ℕ}

theorem pointSet (h : IsPts M Y A) : Legs.PointSet M Y (pz A) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro a' ha' <;> obtain ⟨a, ha, rfl⟩ := mem_image.1 ha'
  · have := h.pos a ha; unfold cz; dsimp only; omega
  · have := h.key a ha; unfold cz; dsimp only; omega
  all_goals
    intro b' hb' e
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hb'
    unfold cz at e; dsimp only at e
  · exact congrArg cz (h.inj_pos a ha b hb (by omega))
  · exact congrArg cz (h.inj_key a ha b hb (by omega))

/-- The length is the same. -/
theorem len_pz (A : Finset (ℕ × ℕ)) : Legs.len (pz A) = len A := by
  apply le_antisymm
  · rw [Legs.len_le_iff]
    intro C hC hc
    obtain ⟨B, hB, rfl⟩ := subset_image_iff.1 hC
    rw [card_image_of_injective _ fun _ _ h => cz_inj.1 h]
    refine card_le_len (fun a ha b hb ne => ?_) (by exact_mod_cast hB)
    have := hc (cz a) (mem_image_of_mem _ ha) (cz b) (mem_image_of_mem _ hb) (fun e => ne (cz_inj.1 e))
    rwa [cz_lt, cz_lt] at this
  · refine len_le fun B hB hc => ?_
    have := Legs.len_le_iff.1 (le_refl (Legs.len (pz A))) (B.image cz) (image_subset_image hB) fun a' ha' b' hb' ne => by
      obtain ⟨a, ha, rfl⟩ := mem_image.1 ha'; obtain ⟨b, hb, rfl⟩ := mem_image.1 hb'
      rw [cz_lt, cz_lt]; exact hc a ha b hb fun e => ne (by rw [e])
    rwa [card_image_of_injective _ fun _ _ h => cz_inj.1 h] at this

/-- The points of the window, sorted by position, as the library's programs take them. -/
def gz (A : Finset (ℕ × ℕ)) : List Legs.Pair := Legs.gridOf (pz A)

theorem mem_gz : cz c ∈ gz A ↔ c ∈ A := Legs.mem_gridOf.trans mem_pz

theorem of_mem_gz {z : Legs.Pair} (h : z ∈ gz A) : ∃ c ∈ A, cz c = z := mem_image.1 (Legs.mem_gridOf.1 h)

theorem gz_sorted (h : IsPts M Y A) : WaveLIS.Sorted (gz A) := Legs.gridOf_sorted (pointSet h).injPos

theorem length_gz : (gz A).length = #A := (Legs.length_gridOf _).trans (card_pz A)

/-- **The library's `score` is `ch`.** -/
theorem score_gz (h : IsPts M Y A) {u v : ℕ × ℕ} (huv : u ≤ v) : score (gz A) (cz u) (cz v) = ch A u v := by
  have h1 := Legs.ch_eq_ext (pointSet h).injPos (cz u) (cz v)
  have h2 : DynLIS.CubeBlock.ext (gz A) (cz u) (cz v) = score (gz A) (cz u) (cz v) := ite_eq_left (cz_le.2 huv)
  rw [← h2, gz, ← h1, ch_of_le huv]
  unfold Legs.ch
  rw [ite_eq_left (cz_le.2 huv), ← len_pz]
  congr 2
  ext z
  rw [mem_filter, pz, pz]
  constructor
  · rintro ⟨h3, h4, h5⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.1 h3
    exact mem_image_of_mem _ (mem_box.2 ⟨ha, cz_lt.1 h4, cz_le.1 h5⟩)
  · intro h3
    obtain ⟨a, ha, rfl⟩ := mem_image.1 h3
    obtain ⟨h4, h5, h6⟩ := mem_box.1 ha
    exact ⟨mem_image_of_mem _ h4, cz_lt.2 h5, cz_le.2 h6⟩

/-- The library's `lis` is at most the length. -/
theorem lis_gz (h : IsPts M Y A) : DynLIS.lis ((gz A).map Prod.snd) ≤ len A := (Legs.lis_le (pointSet h)).trans (len_pz A).le

/-- The window `(α,β]` of scale `S 2^k`, for the library. -/
def wz (W : ℕ × ℕ) (k : ℕ) : DynLIS.CubeOuter.Win := ⟨some (W.1 : ℤ), some (W.2 : ℤ), k⟩

theorem wz_covers {k : ℕ} {i j : ℤ} : (wz W k).Covers i j ↔ (W.1 : ℤ) ≤ i ∧ j ≤ W.2 := by simp [Win.Covers, wz]
theorem wz_holds {k : ℕ} {i : ℤ} : (wz W k).Holds i ↔ (W.1 : ℤ) < i ∧ i ≤ W.2 := by simp [Win.Holds, wz]

theorem inWin_pts (h : IsPts M Y P) : IsPts M Y (inWin P W) := h.mono (filter_subset _ _)

/-- All points of the window are in it. -/
theorem pts_gz (h : IsPts M Y (inWin P W)) (k : ℕ) : (wz W k).pts (gz (inWin P W)) 0 M = gz (inWin P W) := by
  unfold DynLIS.CubeOuter.Win.pts
  refine List.filter_eq_self.2 fun z hz => ?_
  obtain ⟨a, ha, rfl⟩ := of_mem_gz hz
  have h1 := h.pos a ha
  obtain ⟨-, h2, h3⟩ := mem_filter.1 ha
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, wz_holds]
  unfold cz; dsimp only; omega

/-- The bound for all coordinates. -/
theorem fit_gz (h : IsPts M Y A) {z : Legs.Pair} (hz : z ∈ gz A) : Fit (M + Y) z.2 := by
  obtain ⟨a, ha, rfl⟩ := of_mem_gz hz
  have := h.key a ha
  unfold Fit cz; dsimp only; omega

theorem small_gz (h : IsPts M Y A) : DynLIS.CubeBlock.Small (M + Y) 0 M (gz A) :=
  ⟨by omega, by push_cast; omega, fun _ hz _ _ => fit_gz h hz⟩

/-- The list of the points of the window by increasing position is the one of the library. -/
theorem list_gz (h : IsPts M Y A) {l : List (ℕ × ℕ)} (e : l.toFinset = A) (hl : l.Pairwise fun a b => a.1 < b.1) : l.map cz = gz A := by
  have s1 : (l.map cz).Pairwise fun a b => a.1 < b.1 := List.pairwise_map.2 (hl.imp fun h => by unfold cz; dsimp only; omega)
  have s2 : (gz A).Pairwise fun a b => a.1 < b.1 := gz_sorted h
  have n1 : (l.map cz).Nodup := s1.imp fun h e => by rw [e] at h; exact lt_irrefl _ h
  have n2 : (gz A).Nodup := s2.imp fun h e => by rw [e] at h; exact lt_irrefl _ h
  refine ((List.perm_ext_iff_of_nodup n1 n2).2 fun z => ?_).eq_of_pairwise (fun a b _ _ h1 h2 => absurd h1 (by omega)) s1 s2
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact mem_gz.2 (e ▸ List.mem_toFinset.2 ha)
  · intro hz; obtain ⟨a, ha, rfl⟩ := of_mem_gz hz; exact ⟨a, List.mem_toFinset.1 (e.symm ▸ ha), rfl⟩

/-- A point appears: the library's `Grew`. -/
theorem grew_gz (hc : c ∉ A) (h : IsPts M Y (insert c A)) : Grew (gz A) (gz (insert c A)) (cz c) 0 M := by
  have hp := h.pos c (mem_insert_self _ _)
  refine ⟨gz_sorted h, mem_gz.2 (mem_insert_self _ _), ?_, by unfold cz; dsimp only; omega, by unfold cz; dsimp only; omega⟩
  have e : (pz (insert c A)).erase (cz c) = pz A := by
    unfold pz; rw [image_insert]; exact erase_insert fun h' => hc (mem_pz.1 h')
  unfold gz; rw [Legs.gridOf_erase (pointSet h).injPos, e]

/-- An event in the window is an event for the points of the window. -/
theorem Toggle.inWin {P' : Finset (ℕ × ℕ)} (h : Toggle c P P') (h1 : W.1 < c.2) (h2 : c.2 ≤ W.2) : Toggle c (inWin P W) (inWin P' W) := by
  have key : ∀ A : Finset (ℕ × ℕ), c ∉ A → c ∉ Cube.inWin A W ∧ Cube.inWin (insert c A) W = insert c (Cube.inWin A W) := fun A hA =>
    ⟨fun h' => hA (mem_filter.1 h').1, by unfold Cube.inWin; rw [filter_insert, ite_eq_left ⟨h1, h2⟩]⟩
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact Or.inl (key P h)
  · exact Or.inr (key P' h)

end RangeLIS.PaperText.Cube
