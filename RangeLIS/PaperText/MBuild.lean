import RangeLIS.PaperText.MStaticRead
import RangeLIS.PaperText.NBuild
import RangeLIS.PaperText.CPlanPts
import RangeLIS.PaperText.DLayerSteps

set_option linter.style.longLine false

/-!
# Section 8 of paper 1, "The build of a copy": the static scores in it, the side ranks, the points of a window

Most sentences of this paragraph and of the procedure `Build` are theorems of the library; `MAP_M.md` lists them. Here are the three that were missing.
* `legs_use_static`, `side_ranks_static`: the static scores of a layer, and the structure from which the side ranks are read, are `staticT` (`MStaticRead.lean`).
* `side_rank_text`: "The side rank of a relevant point `c` is `1+ch((0,0),c-(1,1))`, … We read these numbers from a structure of `lem:static-scores` with the single
  source `(0,0)`."
* `window_points`, `window_two`: "a window gets the points of its one or two intervals and sorts them by position."
-/

open Finset

namespace RangeLIS.PaperText.Cube.Static

open RangeLIS.PaperText RangeLIS.PaperText.Cube RangeLIS.Steps DynLIS WaveLIS DynLIS.CubeOuter DynLIS.CubeBlock

/-! ### Static scores in the structure for the legs -/

/-- "static scores" in `Build`: the program for the legs of `lem:layer` takes them from `staticT`. -/
theorem legs_use_static : Legs.legsProg = legsOps domOps staticT (K5.selOps mapOps) (stripOps domOps) waveOps := rfl

variable {τ σ δ : Type} {X Y : ℤ} {Z : DirectLIS.Grid} {n : ℕ}

/-- "The side rank of a relevant point `c` is `1+ch((0,0),c-(1,1))`, where only the relevant points of the layer on the same side count. We read these numbers from a structure of
`lem:static-scores` with the single source `(0,0)`." `Z` is the list of the relevant points on this side; `DynLIS.CubeBlock.rank` is one more than the longest chain of points of `Z` below `z`. The build
takes `Õ(|Z|+1)` steps and each number `Õ(1)`. -/
theorem side_rank_text (h : InGrid X Y Z) (hn : X + Y ≤ n) (hY : 0 ≤ Y) :
    (staticT.build n [(0, 0)] Z).cost ≤ snapGood.1.unit n 0 * (Z.length + 2) ∧
    ∀ z ∈ Z, (DynLIS.CubeBlock.rank Z z : ℤ) = 1 + WaveLIS.score Z (0, 0) (z.1 - 1, z.2 - 1) ∧
      (staticT.read (staticT.build n [(0, 0)] Z).val 0 (z.1 - 1, z.2 - 1)).val = WaveLIS.score Z (0, 0) (z.1 - 1, z.2 - 1) ∧
      (staticT.read (staticT.build n [(0, 0)] Z).val 0 (z.1 - 1, z.2 - 1)).cost ≤ snapGood.1.unit n 0 := by
  obtain ⟨s1, s2⟩ := snapGood.2 n [(0, 0)] Z h.sorted h.keys (List.pairwise_singleton _ _) (fun z hz => by
    rcases List.mem_append.1 hz with hz | hz
    · have := h.box z hz; omega
    · rw [List.mem_singleton] at hz; subst hz; dsimp only; omega) (fun z hz p hp => by
      rw [List.mem_singleton] at hp; subst hp; have := h.box z hz; dsimp only; omega)
  refine ⟨s1, fun z hz => ?_⟩
  have b := h.box z hz
  obtain ⟨r1, r2⟩ := s2 0 (0, 0) (z.1 - 1, z.2 - 1) rfl ⟨by dsimp only; omega, by dsimp only; omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  refine ⟨?_, r1, r2⟩
  rw [K8.score_lv h, K8.rank_lv]; push_cast; ring

/-- The whole program that computes the side ranks of a side and cuts it into pieces of `T` ranks: a build of `staticT` with the single source `(0,0)`, one read at `z-(1,1)` for each point `z`
(the rank from zero), and then each point goes into the piece `⌊rank/T⌋`. This is `Layer.piecesT` (`NBuild.lean`), for all parts whose static scores are `staticT` (such as those of `legsT`). One cell more than there are pieces: the staircase above the last piece is made from it. -/
theorem side_ranks_static {A : K8.Parts K4.Snap τ σ δ} (hA : A.snap = staticT) (n T : ℕ) (Z : DirectLIS.Grid) : Layer.piecesT A n T Z = (do
    let one ← staticT.build n [(0, 0)] Z
    let l ← traverseL (fun z => do
      let r ← staticT.read one 0 (z.1 - 1, z.2 - 1)
      return (r.toNat, z)) Z
    let h ← K8.topS l
    let B ← replicateL (h / T + 2) []
    let B ← toArrayL B
    let B ← K8.fillS T l B
    return (h / T, B)) := by
  unfold Layer.piecesT; rw [hA]

/-! ### The points of a window -/

variable {M Yk : ℕ} {P : Finset (ℕ × ℕ)} {K : List (ℕ × ℕ)}

/-- "a window gets the points of its one or two intervals": the points of the intervals `(a,b]` and `(b,c]`, one list behind the other, are the points of `(a,c]`, by increasing key. -/
theorem window_two (hK : ByKey K) {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) : slice K (a, b) ++ slice K (b, c) = slice K (a, c) ∧ ByKey (slice K (a, c)) :=
  ⟨slice_append hK h1 h2, hK.filter _⟩

/-- "and sorts them by position": the list `L` in `winP`. It has the points of the block with keys in `W`, by increasing position, and it takes `O(m_W log M)` steps. -/
theorem window_points (hP : IsPts M Yk P) (hK : ByKey K) (hKP : K.toFinset = P) (W : ℕ × ℕ) :
    let L := Charges.msortS (fun a b : ℕ × ℕ => decide (a.1 ≤ b.1)) (slice K W).length (slice K W)
    ByPos L.val ∧ L.val.toFinset = inWin P W ∧ L.val.length = #(inWin P W) ∧ L.cost ≤ 12 * lg M * #(inWin P W) + 3 := by
  classical
  intro L
  have mK : ∀ p, p ∈ slice K W ↔ p ∈ inWin P W := fun p => by
    unfold slice inWin; rw [List.mem_filter, mem_filter, ← hKP, List.mem_toFinset, decide_eq_true_eq]
  have hKs : ByKey (slice K W) := hK.filter _
  have eK : (slice K W).toFinset = inWin P W := by ext p; rw [List.mem_toFinset, mK]
  have hm : (slice K W).length = #(inWin P W) := by rw [← eK, List.toFinset_card_of_nodup hKs.nodup]
  have hmM : (slice K W).length ≤ M := by rw [hm]; exact (card_le_card (filter_subset _ _)).trans (card_pts hP)
  have hP' : ∀ p ∈ slice K W, p ∈ P := fun p hp => (mem_filter.1 ((mK p).1 hp)).1
  obtain ⟨s1, s2, s3, s4⟩ := sort_by Prod.fst (slice K W) (fun a ha b hb e => hP.inj_pos a (hP' a ha) b (hP' b hb) e) hKs.nodup hmM
  exact ⟨s1, by rw [← eK]; ext p; rw [List.mem_toFinset, List.mem_toFinset]; exact s2 p, s3.trans hm, by rw [← hm]; exact s4⟩

end RangeLIS.PaperText.Cube.Static
