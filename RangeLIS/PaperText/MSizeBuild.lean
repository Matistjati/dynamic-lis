import RangeLIS.PaperText.MSizeCopy
import RangeLIS.PaperText.CSmallBuild

/-!
# The numbers in a new copy are small, for the program of the text

As the second part of `CSmallBuild.lean`, for the builds `scoreBuildT` (`partsT`): **`build_kept`**: a new copy has `copyK b (2M) 0`, and its search tree of keys has keys up to `b`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Whole.Sizes

open RangeLIS.PaperText RangeLIS.PaperText.Cube.Sizes Steps DynLIS.CubeOuter

variable {Q S M Y τ : ℕ} {b m k : ℕ}

/-! ### Windows, scales, the plan -/

section
variable {hS : 1 ≤ S} {hτ : partsT_k * DynLIS.CubeOuter.lg (M + Y) ^ partsT_e ≤ τ} (hb : 2 * (M + Y) + 3 ≤ b) (hQ : Q ≤ b) (hm : m ≤ b) (χ : Fin Q → ℕ)
include hb hQ hm

/-- What a window of the plan has to satisfy: no event so far. -/
abbrev fresh (b m : ℕ) (hS : 1 ≤ S) (hτ : partsT_k * DynLIS.CubeOuter.lg (M + Y) ^ partsT_e ≤ τ) (w : PWin Q (scoresT hS hτ).σ1 (scoresT hS hτ).σ2) : Prop := pwin (Sc := scoresT hS hτ) (shortK b m 0) (legsK b m 0) b w

theorem winP_kept {D : ℕ} (hD : D ≤ b) (pd : ℕ) {e : (ℕ × ℕ) × List (ℕ × ℕ)} (h : part b m Y e) : fresh b m hS hτ (winP (scoreBuildT hS hτ) χ D pd e).val := by
  obtain ⟨W, G⟩ := e
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  have L := sort_few (fun a b : ℕ × ℕ => decide (a.1 ≤ b.1)) G.length h3
  have xs : ∀ x ∈ G.map (fun p => p.2 - 1), x ≤ b := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have := (h3.2 p hp).2; omega
  have w : span b W := ⟨by omega, by omega⟩
  unfold winP
  simp only [val_bind, val_lenL, val_mapL, val_ite]
  split_ifs
  · exact ⟨hD, w, xs, build1_kept hb L.1 w.1 w.2⟩
  · refine ⟨hD, w, xs, ?_⟩
    intro e he
    simp only [val_bind, val_traverseL] at he
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 he
    obtain ⟨r1, r2⟩ := rankL_few (Charges.msortS (fun a b : ℕ × ℕ => decide (a.1 ≤ b.1)) G.length G).val .nil []
    have R := pickL_few (m := m) D pd G.length (rs := (rankL .nil (Charges.msortS (fun a b : ℕ × ℕ => decide (a.1 ≤ b.1)) G.length G).val []).val) (by rw [r1, List.length_nil, add_zero]; exact L.1)
      (fun e he => (r2 e he).elim (L.2 e.1) (fun h => absurd h List.not_mem_nil)) (χ q)
    exact ⟨q.2.le.trans hQ, R.2, R.1.trans hm, buildLT_kept hb L.1 R.1 L.2 R.2 W D⟩
end

section
variable {hS : 1 ≤ S} {hτ : partsT_k * DynLIS.CubeOuter.lg (M + Y) ^ partsT_e ≤ τ} (hb : 2 * (M + Y) + 3 ≤ b) (hQ : Q ≤ b) (hm : 2 * m ≤ b) (χ : Fin Q → ℕ)
include hb hQ hm

theorem scalesL_kept (rt : ℕ → ℕ → Steps ℕ) {K : List (ℕ × ℕ)} (hK : few b m K) : ∀ (f D pd : ℕ), ∀ l ∈ (scalesL (scoreBuildT hS hτ) χ rt K f D pd).val, ∀ w ∈ l, fresh b (2 * m) hS hτ w
  | 0, _, _, l, hl => by simp [scalesL] at hl
  | f+1, D, pd, l, hl => by
    simp only [scalesL, val_bind, val_ite, val_pure] at hl
    split_ifs at hl with hD
    · rcases List.mem_cons.1 hl with rfl | hl
      · intro w hw
        unfold rowP at hw
        simp only [val_bind, val_traverseL] at hw
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
        exact winP_kept hb hQ hm χ (by omega) pd (windowsL_part (piecesL_part rt D Y _ _ hK) e he)
      · exact scalesL_kept rt hK f _ _ l hl
    · simp at hl
end

variable {c : Par} {A : Arr} {a : Array (Option ℤ)}

/-- **A build makes a small copy**, for every array with values up to `U`, all random numbers `χ`, and every tree `t` of the tails, right or not. -/
theorem build_kept (hS : 1 ≤ c.S) (hA : Small c.n c.U A) (ha : Cells c A a) (hb : 2 * (c.M + c.Y) + 3 ≤ b) (hQ : Q ≤ b) (χ : Fin Q → ℕ) (k : ℕ) (t : Ordnode ℤ) :
    copyK b (2 * c.M) 0 ((cubeBuilder partsT c hS Q).build χ a k t).val.1 ∧ Keys b ((cubeBuilder partsT c hS Q).build χ a k t).val.2 := by
  have L := ptsL_few hA ha (by omega : c.M + c.Y ≤ b) ((k-1) * c.M)
  constructor
  · exact mkCopy_kept (Sc := cubeScores partsT c hS) (f1 := shortK b (2 * c.M) 0) (f2 := legsK b (2 * c.M) 0) _
      (scalesL_kept (hτ := le_max_right _ _) hb hQ (by omega) χ _ (sort_few (fun a b : ℕ × ℕ => decide (a.2 ≤ b.2)) (ptsL c.n c.U a ((k-1) * c.M) c.M 1).val.length L) (c.M + 1) c.S _)
  · refine insK_kept _ (fun x hx => ?_) (Words.tails_nil b)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (L.2 p hp).2

end RangeLIS.PaperText.Cube.Whole.Sizes
