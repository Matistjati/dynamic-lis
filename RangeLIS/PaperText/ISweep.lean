import RangeLIS.CubeBlock.FaceShortMain

/-!
# The event of a short window, sentence by sentence (the text follows the library: `K9.pairS`, `K9.sweepS`)

`D s t = K↑(s,t) - K↓(s,t)`.  The library counts steps from below: the step from row `e` to row `e + 1` has the number `e`, so `e = ξ - 1`, and the rows `u < s ≤ v` are `[r₀,r₁]` with `u = r₀ - 1`, `v = r₁`.
A move `(e, c, c')` is a changed step: `π↓ = c`, `π↑ = c'`.  `A` is the list of the moves sorted by `π↑`, `B` the one sorted by `π↓`, both made by `msort` in `K9.shortEventS`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open WaveLIS DynLIS.CubeOuter DynLIS.CubeBlock DynLIS.CubeBlock.K9 RangeLIS.Steps
open DirectLIS (Grid)

variable {X Y : ℤ} {P Q : ℤ → ℤ} {lo hi : Grid} {z : Point} {mv A B : List (ℤ × ℤ × ℤ)}

/-- "`π↑` and `π↓` … map `𝒳` onto the same set of columns.  We sort `𝒳` once by `π↑` and once by `π↓`.  In each of the two orders no column occurs twice, so there are no ties, and the `j`-th entries
`ξ_j`, `ξ'_j` of the two lists have the same column.  … `ξ_j ≠ ξ'_j`." -/
theorem sweep_lists (S : Scene X Y P Q lo hi z) (U : UnitStmt) (hm : Moved X Y (raw (mat P Q lo)) (raw (mat P Q hi)) mv)
    (pA : A.Perm mv) (pB : B.Perm mv) (sA : A.Pairwise fun a b => a.2.2 ≤ b.2.2) (sB : B.Pairwise fun a b => a.2.1 ≤ b.2.1) :
    (A.map fun m => m.2.2) = (B.map fun m => m.2.1) ∧ (A.map fun m => m.2.2).Pairwise (· < ·) ∧ (B.map fun m => m.2.1).Pairwise (· < ·) ∧
      ∀ (j : ℕ) (a b : ℤ × ℤ × ℤ), A[j]? = some a → B[j]? = some b → a.2.2 = b.2.1 ∧ a.1 ≠ b.1 := by
  obtain ⟨C, C'⟩ := S.cells U
  have nA : (A.map fun m => m.2.2).Nodup := (pA.map _).nodup_iff.2 (hm.targets C C')
  have nB : (B.map fun m => m.2.1).Nodup := (pB.map _).nodup_iff.2 (by simpa [List.map_map, Function.comp_def] using hm.swap.targets C' C)
  have eq := sorted_eq (f := fun m => m.2.2) (g := fun m => m.2.1) sA sB nA nB fun c => by
    rw [(pA.map _).mem_iff, (pB.map _).mem_iff]
    exact ⟨hm.same C C', fun h => by
      have := hm.swap.same C' C (c := c) (by simpa [List.map_map, Function.comp_def] using h)
      simpa [List.map_map, Function.comp_def] using this⟩
  have up : (A.map fun m => m.2.2).Pairwise (· < ·) := (List.pairwise_map.2 sA).imp₂ (fun _ _ a b => lt_of_le_of_ne a b) nA
  refine ⟨eq, up, eq ▸ up, fun j a b ha hb => ?_⟩
  have e : a.2.2 = b.2.1 := by
    have h := congrArg (fun l => l[j]?) eq
    simpa [List.getElem?_map, ha, hb] using h
  refine ⟨e, fun q => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := (hm.2 a.1 a.2.1 a.2.2).1 (pA.mem_iff.1 (List.mem_of_getElem? ha))
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := (hm.2 b.1 b.2.1 b.2.2).1 (pB.mem_iff.1 (List.mem_of_getElem? hb))
  rw [← e, ← q] at b5
  exact a4 (C.row a1 a2 a3 a5 b5)

/-- "If `𝒳` is empty, then no value changes, and there is no product": the program returns the empty list, and `D` is 0 everywhere. -/
theorem sweep_empty (S : Scene X Y P Q lo hi z) (U : UnitStmt) (G : ToggleStmt) (hm : Moved X Y (raw (mat P Q lo)) (raw (mat P Q hi)) []) (F : Frame) (a : Option ℤ) (c u v : ℤ) :
    (pairS [] []).val = [] ∧ (sweepS F a [] c u v).val = [] ∧ ∀ s t, IsV X Y s → IsV X Y t → mat P Q hi s t = mat P Q lo s t := by
  refine ⟨rfl, rfl, fun s t hs ht => ?_⟩
  have T := turns_of S U G hm (List.Perm.refl _) (List.Perm.refl _) List.Pairwise.nil List.Pairwise.nil
  have e := still T ht.1 ht.2 le_rfl (by simp [pairS]) hs
  have l := (gain_of S G).last s hs
  unfold gain at e l
  omega

/-- "By `eq:kernel`, `D(s,t) - D(s,t-1) = [ξ_j ≤ s] - [ξ'_j ≤ s]` at `t = t_j`, and it is 0 at all other columns.  Before `t₁` the interval is empty": in the numbers of the library, for the list that `pairS` makes. -/
theorem sweep_columns (S : Scene X Y P Q lo hi z) (U : UnitStmt) (G : ToggleStmt) (hm : Moved X Y (raw (mat P Q lo)) (raw (mat P Q hi)) mv)
    (pA : A.Perm mv) (pB : B.Perm mv) (sA : A.Pairwise fun a b => a.2.2 ≤ b.2.2) (sB : B.Pairwise fun a b => a.2.1 ≤ b.2.1) {s : ℤ} (hs : IsV X Y s) :
    (∀ m ∈ (pairS A B).val, gain P Q lo hi s (m.1 + 1) - gain P Q lo hi s m.1 = (if m.2.1 + 1 ≤ s then 1 else 0) - if m.2.2 + 1 ≤ s then 1 else 0) ∧
    (∀ t, -X ≤ t → t < Y → (∀ m ∈ (pairS A B).val, m.1 ≠ t) → gain P Q lo hi s (t + 1) = gain P Q lo hi s t) ∧
    (-X ≤ Y → gain P Q lo hi s (-X) = 0) ∧ gain P Q lo hi s Y = 0 := by
  have T := turns_of S U G hm pA pB sA sB
  refine ⟨fun m h => ?_, fun t h1 h2 h3 => T.rest t h1 h2 h3 s hs, fun h => ?_, (gain_of S G).last s hs⟩
  · have := (T.mem m h).2.2.2.2 s hs
    unfold one at this
    simp only [Int.add_one_le_iff]
    omega
  · have := gain_first S G h s hs
    omega

/-- **The three rules**: "(i) if the interval is empty, the new one is `[ξ_j, ξ'_j - 1]`; (ii) if it is `[r₀,r₁]` and `ξ_j = r₁ + 1`, the new one is `[r₀, ξ'_j - 1]`; (iii) otherwise it is `[ξ_j, r₁]`."
That is what `nextU`, `nextV` compute (`u = r₀ - 1`, `v = r₁`, `e' = ξ_j - 1`, `e = ξ'_j - 1`). -/
theorem sweep_rule (u v e' e : ℤ) :
    (u = v → (nextU u v e', nextV u v e' e) = (e', e)) ∧ (u ≠ v → e' = v → (nextU u v e', nextV u v e' e) = (u, e)) ∧
      (u ≠ v → e' ≠ v → (nextU u v e', nextV u v e' e) = (e', v)) := by
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_⟩
  · simp [nextU, nextV, h]
  · simp [nextU, nextV, h, h']
  · simp [nextU, nextV, h, h']

/-- "… the function of `s` goes up at most once.  … In case (iii) `ξ'_j = r₀`": the rule gives the interval of the next column, and in case (iii) the other end is the one that is taken away. -/
theorem sweep_right {D : ℤ → ℤ → ℤ} {t u v e' e : ℤ} (G : Gain X Y D) (ht : IsV X Y (t + 1)) (S : Stretch X Y D t u v) (hu : IsE X Y u) (he' : IsE X Y e') (he : IsE X Y e) (ne : e' ≠ e)
    (step : ∀ s, IsV X Y s → D s (t + 1) = D s t + one e' s - one e s) :
    Stretch X Y D (t + 1) (nextU u v e') (nextV u v e' e) ∧ (u ≠ v → e' ≠ v → e = u) ∧ ∀ s, IsV X Y s → (D s (t + 1) = 1 ↔ nextU u v e' < s ∧ s ≤ nextV u v e' e) := by
  have N := stretch_next G ht S hu he' ne step
  refine ⟨N, fun h1 h2 => ?_, fun s hs => N.iff hs⟩
  have key : ∀ s, IsV X Y s → one e s = one u s := fun s hs => by
    have a := N s hs; have b := step s hs; have c := S s hs
    have r := (sweep_rule u v e' e).2.2 h1 h2
    have r1 : nextU u v e' = e' := congrArg Prod.fst r
    have r2 : nextV u v e' e = v := congrArg Prod.snd r
    rw [r1, r2] at a
    omega
  have a := key (e + 1) ⟨by have := he.1; omega, he.2⟩
  have b := key (u + 1) ⟨by have := hu.1; omega, hu.2⟩
  unfold one at a b
  split_ifs at a b <;> omega

/-- "The interval on the columns `t_{j-1} ≤ t < t_j` gives one product, if it is not empty": one step of `sweepS`; `F.strip` turns numbers of steps into keys and is `none` for an empty interval. -/
theorem sweep_product (F : Frame) (hM : 0 ≤ F.M) (a : Option ℤ) (m : ℤ × ℤ × ℤ) (ms : List (ℤ × ℤ × ℤ)) (c u v : ℤ) :
    (sweepS F a (m :: ms) c u v).val = (F.strip a c m.1 u v).toList ++ (sweepS F a ms (m.1 + 1) (nextU u v m.2.1) (nextV u v m.2.1 m.2.2)).val ∧
      (v ≤ u → F.strip a c m.1 u v = none) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [sweepS_cons]; cases F.strip a c m.1 u v <;> rfl
  · have := ceil_mono hM (show v + 1 ≤ u + 1 by omega)
    unfold Frame.strip
    exact ite_eq_right (by omega)

end RangeLIS.PaperText.Below
