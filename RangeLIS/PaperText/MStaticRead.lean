import RangeLIS.PaperText.MStaticRec

set_option linter.style.longLine false

/-!
# Appendix C of paper 1, 5: "Reading" at any vertex, and `lem:static-scores` for the program `staticT`

`staticT` is the program of the new text. It is the library's `snapOps`, which the program of `thm_cube_program` already uses for the legs of every layer (`legs_use_static`), so nothing changes
there. `build_text` lists the steps of its build, and `lem_static_scores_text` is `lem:static-scores` for it.
-/

namespace RangeLIS.PaperText.Cube.Static

open RangeLIS.PaperText Legs DynLIS WaveLIS DirectLIS DynLIS.CubeOuter DynLIS.CubeBlock DynLIS.CubeBlock.K4 RangeLIS.Steps

/-- **The structure of `lem:static-scores`, as Appendix C of paper 1 describes it.**
Build: "We replace every coordinate…" (`terminals`); "Let `V` be the set of all `(j',k)`…", "We note it [the position of `W(u)`] when we make `V`" (`gather`); "We store `V` in an array, sorted by
position and then by key" (`msort`); "The references are `(W(u),0)` and `(Σ(u),0)`…" (`links`); "Let `i₀` be the middle source of `I`. The node makes a list `F⁻` … and a list `F⁺` …. It goes
through `F` *once*, from the front" (`halve`, `pass`).
Reading: "For each position `j' ≤ u₁` in `anc(u₁)`, a binary search finds the last element of `V` that is not behind `(j',u₂)` in the array. If it has the position `j'` and is `≥ p_i`, we read
its score. The largest of these scores is `σ_i(u)`" (`best`, `probe`, `ask`). -/
def staticT : SnapOps K4.Snap := snapOps

/-- `lem:static-scores` in the form of the contract that the legs use. -/
theorem staticT_good : ∃ P, SnapGood staticT P := ⟨snapGood.1, snapGood.2⟩

variable {n : ℕ} {src : List Point} {Z : DirectLIS.Grid}

/-- What the build stores: the array `V`, and the recursion over the sources on it. -/
theorem build_text (n : ℕ) (src Z : List Point) :
    (staticT.build n src Z).val.spots = (arrayOf n src Z).toArray ∧ (staticT.build n src Z).val.src = (src.map K4.dbl).toArray ∧
    (staticT.build n src Z).val.tree = (halve (src.map K4.dbl).toArray 0 (src.map K4.dbl).toArray.size (links (arrayOf n src Z).toArray 0 (-2, -2) (arrayOf n src Z)).val).val := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [staticT, snapOps, build, val_bind, val_pure, val_lenL, val_ofPair, val_toArrayL, val_mapL]
  rfl

theorem src_eq (src : List Point) (i : ℕ) : (src.map K4.dbl).toArray.getD i (0, 0) = K4.dbl (srcAt src i) := getD_dbl src i

/-- The recursion of the build is right in every node, with "`F = V`" at the top. -/
theorem build_nodes (H : Plane src Z) (hb : Box n src Z) : AllNodes H 0 src.length (trail (-2, -2) (arrayOf n src Z)) (staticT.build n src Z).val.tree := by
  rw [(build_text n src Z).2.2]
  have := recursion_right (H := H) hb (src.map K4.dbl).toArray (src_eq src) src.length 0 src.length _ _ (by omega) le_rfl (top_right (H := H) hb)
  rwa [show (src.map K4.dbl).toArray.size = src.length by simp]

/-- "Let first `u ∈ V` and `u ≥ p_i`": the score of the element number `v` of the array, read in the recursion. -/
theorem score_in_grid (H : Plane src Z) (hb : Box n src Z) {i v : ℕ} {s : Spot} (hi : i < src.length) (hv : (arrayOf n src Z)[v]? = some s) (ho : K4.dbl (srcAt src i) ≤ s.at) :
    (ask (staticT.build n src Z).val.tree i v).val = sc Z (srcAt src i) s.at := by
  obtain ⟨q, hq⟩ := get_of_snd (dn := trail (-2, -2) (arrayOf n src Z)) (by rw [trail_snd]; exact hv)
  exact ask_right H _ _ _ _ (build_nodes H hb) i v (q, s) (Nat.zero_le _) hi hq ho

/-! ### Reading at any vertex -/

/-- "A binary search finds the last element of `V` that is not behind `(j',u₂)` in the array." -/
theorem last_text (H : Plane src Z) (hb : Box n src Z) (d y : ℤ) :
    (0 < (find (arrayOf n src Z).toArray d y).val → ∃ s, (arrayOf n src Z)[(find (arrayOf n src Z).toArray d y).val - 1]? = some s ∧ ¬ Lt2 (d, y) s.at ∧
      ∀ s' ∈ arrayOf n src Z, ¬ Lt2 (d, y) s'.at → ¬ Lt2 s.at s'.at) ∧
    ((find (arrayOf n src Z).toArray d y).val = 0 → ∀ s ∈ arrayOf n src Z, Lt2 (d, y) s.at) := by
  refine ⟨fun h => find_last (grid_sorted H hb) h, fun h s hs => ?_⟩
  by_contra h'
  have := find_pos (grid_sorted H hb) hs h'
  omega

/-- "For each position `j' ≤ u₁` in `anc(u₁)`, … If it has the position `j'` and is `≥ p_i`, we read its score." The number 0 stands for nothing; all scores are at least 0. -/
theorem probe_text (S : Snap) (i : ℕ) (p : Point) (x y d : ℤ) : (probe S i p x y d).val =
    if d ≤ x then (let t := (find S.spots d y).val; let s := S.spots.getD (t - 1) default; if 0 < t ∧ s.pos = d ∧ p ≤ s.at then (ask S.tree i (t - 1)).val else 0) else 0 := by
  unfold probe
  split_ifs with h1
  · simp only [val_bind, val_ite, val_pure]; rfl
  · rfl

/-- "The largest of these scores is `σ_i(u)`." -/
theorem best_text (S : Snap) (i : ℕ) (p : Point) (x y : ℤ) : ∀ ds : List ℤ, (best S i p x y ds).val = (ds.map fun d => (probe S i p x y d).val).foldr max 0
  | [] => rfl
  | d :: ds => by simp only [K4.best, val_bind, val_pure, List.map_cons, List.foldr_cons, best_text S i p x y ds]

/-- The reading is the last claim of `lem:grid`, over `anc(u₁)`. -/
theorem read_text (n : ℕ) (src Z : List Point) (i : ℕ) (v : Point) :
    let S := (staticT.build n src Z).val
    (staticT.read S i v).val = ((anc n (2 * v.1)).map fun d => (probe S i (K4.dbl (srcAt src i)) (2 * v.1) (2 * v.2) d).val).foldr max 0 := by
  intro S
  have h1 : (staticT.read S i v).val = (best S i (S.src.getD i (0, 0)) (2 * v.1) (2 * v.2) (climb (-1) S.top (2 * v.1)).val).val := by
    simp only [staticT, snapOps, K4.read, val_bind]
  rw [h1, best_text, show S.src.getD i (0, 0) = K4.dbl (srcAt src i) from getD_dbl src i]; rfl

/-! ### The lemma -/

variable {M Y r : ℕ}

/-- The structure for the pivots `p` and the points `P` of a block; the points come sorted by position. -/
noncomputable def buildT (M Y : ℕ) {r : ℕ} (p : Fin r → Pair) (P : Finset Pair) : Steps K4.Snap :=
  staticT.build (2 * (M + Y) + 1) (List.ofFn fun i => dblV (p i)) (gridOf (P.image dblP))

/-- **lem:static-scores** for the program of the text. "Let `p₁,…,p_r` be an antichain of vertices, and let `m` points be given. One can build in `Õ(m+r)` time a structure that returns
`ch(p_i,u)` for any `i` and any vertex `u ≥ p_i` in `Õ(1)` time." -/
theorem lem_static_scores_text : ∃ c e : ℕ, ∀ (M Y r : ℕ) (p : Fin r → Pair) (P : Finset Pair), Pivots M Y p → PointSet M Y P →
    (buildT M Y p P).cost ≤ c * lg (2 * (M + Y) + 1) ^ e * (P.card + r + 1) ∧
    ∀ i u, IsVertex M Y u → p i ≤ u →
      (staticT.read (buildT M Y p P).val i (dblV u)).val = ch P (p i) u ∧ (staticT.read (buildT M Y p P).val i (dblV u)).cost ≤ c * lg (2 * (M + Y) + 1) ^ e :=
  lem_static_scores

/-- The hypotheses of the theorems about `V` and the recursion (`Plane`, `Box`) hold for the pivots and points of a block. -/
theorem block_plane {p : Fin r → Pair} {P : Finset Pair} (hp : Pivots M Y p) (hP : PointSet M Y P) :
    Plane (List.ofFn fun i => dblV (p i)) (gridOf (P.image dblP)) ∧ Box (2 * (M + Y) + 1) (List.ofFn fun i => dblV (p i)) (gridOf (P.image dblP)) := by
  have hinj : InjPos (P.image dblP) := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    simp only [dblP] at hxy
    rw [hP.injPos a ha b hb (by omega)]
  have hsrc : ∀ q ∈ (List.ofFn fun i => dblV (p i)), ∃ i, q = dblV (p i) := fun q hq => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hq; exact ⟨i, rfl⟩
  have hpt : ∀ z ∈ gridOf (P.image dblP), ∃ c ∈ P, z = dblP c := fun z hz => by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (mem_gridOf.1 hz); exact ⟨c, hc, rfl⟩
  refine ⟨⟨gridOf_sorted hinj, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine List.Nodup.map_on (fun x hx y hy e => ?_) (gridOf_nodup _)
    obtain ⟨a, ha, rfl⟩ := hpt x hx
    obtain ⟨b, hb, rfl⟩ := hpt y hy
    simp only [dblP] at e
    rw [hP.injKey a ha b hb (by omega)]
  · unfold Antichain
    rw [List.pairwise_ofFn]
    intro i j hij
    obtain ⟨h1, h2⟩ := hp.anti i j hij
    exact ⟨by simp only [dblV]; omega, by simp only [dblV]; omega⟩
  · intro q hq
    obtain ⟨i, rfl⟩ := hsrc q hq
    have := hp.vert i
    obtain ⟨a1, -, a3, -⟩ := this
    simp only [dblV]; omega
  · intro z hz q hq
    obtain ⟨c, -, rfl⟩ := hpt z hz
    obtain ⟨i, rfl⟩ := hsrc q hq
    simp only [dblV, dblP]; omega
  · intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨c, hc, rfl⟩ := hpt z hz
      have h1 := hP.pos c hc; have h2 := hP.key c hc
      simp only [dblP]; push_cast; omega
    · obtain ⟨i, rfl⟩ := hsrc z hz
      obtain ⟨a1, a2, a3, a4⟩ := hp.vert i
      simp only [dblV]; push_cast; omega

end RangeLIS.PaperText.Cube.Static
