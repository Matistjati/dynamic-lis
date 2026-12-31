import RangeLIS.PaperText.DShelf

/-!
# The time part of `lem:strip-selector`: the library's program `selOps` computes the objects of the text

`K5.selGood` (`CubeBlock/SelMain.lean`) counts the steps of the program, which stores the functions `θ_κ` in a tree over the
rows as in the text.
-/

namespace RangeLIS.PaperText

open Legs DynLIS DynLIS.CubeOuter DynLIS.CubeBlock

namespace Legs

variable {M Y r : ℕ} {p : Fin r → Pair} {P₀ A B : Finset Pair} {S g ν : ℕ} {Γ : ℕ → Staircase M Y} {c : Pair}

/-- The answer for source `q`, column `t` and the rows `[a,b]`: the maximum of `v` over the feasible rows in `[a,b]`, and
nothing if there is no such row. -/
def Answer (G G' : Staircase M Y) (q : Pair) (v : ℕ → ℤ) (t a b : ℕ) : Option ℤ → Prop
  | none => ∀ s ∈ feas q G G' t, ¬ (a ≤ s ∧ s ≤ b)
  | some x => (∃ s ∈ feas q G G' t, (a ≤ s ∧ s ≤ b) ∧ v s = x) ∧ ∀ s ∈ feas q G G' t, a ≤ s ∧ s ≤ b → v s ≤ x

/-- How the program reads the staircases, the weights `d(i,s) = ch(p_i,Γ_{ν-1}(s))` among the points `Q i`, and the matrix
of the strip with the points `B`; every reading takes at most `κ` steps. -/
structure Sees (p : Fin r → Pair) (Γ : ℕ → Staircase M Y) (ν : ℕ) (Q : Fin r → Finset Pair) (B : Finset Pair) (o : Eyes)
    (κ : ℕ) : Prop where
  low : Reads (cutOf (Γ (ν - 1))) o.P κ
  high : Reads (cutOf (Γ ν)) o.Q κ
  weight : ∀ i : Fin r, ∀ s ≤ M + Y, p i ≤ Γ (ν - 1) s →
    (o.f i ((s : ℤ) - M)).val = dd p Γ (Q i) (ν - 1) i s ∧ (o.f i ((s : ℤ) - M)).cost ≤ κ
  mat : ∀ s ≤ M + Y, ∀ t ≤ M + Y,
    (o.A ((s : ℤ) - M) ((t : ℤ) - M)).val = KM B (Γ (ν - 1)) (Γ ν) s t ∧ (o.A ((s : ℤ) - M) ((t : ℤ) - M)).cost ≤ κ

theorem Sees.see {Q : Fin r → Finset Pair} {o : Eyes} {κ : ℕ} (h : Sees p Γ ν Q B o κ) {f : ℕ → ℤ → ℤ}
    (hf : Weights p Γ ν Q B f) (hB : IsStrip (Γ (ν - 1)) (Γ ν) B) : (shelf p Γ P₀ ν B f).See o κ := by
  refine ⟨h.low, h.high, fun i q w hq hw hle => ?_, fun w t hw ht => ?_⟩
  · obtain ⟨hi, rfl⟩ := src_get hq
    obtain ⟨s, hs, rfl⟩ := vertex_row hw
    change p _ ≤ vertex (cutOf (Γ (ν - 1))) _ at hle
    rw [vertex_cutOf hs] at hle
    obtain ⟨a, b⟩ := h.weight ⟨i, hi⟩ s hs hle
    exact ⟨a.trans (hf.val ⟨i, hi⟩ s hs hle).symm, b⟩
  · obtain ⟨s, hs, rfl⟩ := vertex_row hw
    obtain ⟨t', ht', rfl⟩ := vertex_row ht
    obtain ⟨a, b⟩ := h.mat s hs t' ht'
    exact ⟨a.trans (KM_eq_mat hB hs ht').symm, b⟩

/-- Such readings exist for every strip and all sets of points, so `Sees` is not an empty hypothesis. -/
theorem sees_exists (p : Fin r → Pair) (Γ : ℕ → Staircase M Y) (ν : ℕ) (Q : Fin r → Finset Pair) (B : Finset Pair) :
    ∃ o, Sees p Γ ν Q B o 0 := by
  refine ⟨⟨fun s => pure (cutOf (Γ (ν - 1)) s), fun s => pure (cutOf (Γ ν) s),
    fun i s => pure (if h : i < r then dd p Γ (Q ⟨i, h⟩) (ν - 1) ⟨i, h⟩ (s + M).toNat else 0),
    fun s t => pure (KM B (Γ (ν - 1)) (Γ ν) (s + M).toNat (t + M).toNat)⟩, fun _ => ⟨rfl, le_rfl⟩, fun _ => ⟨rfl, le_rfl⟩,
    fun i s _ _ => ⟨?_, le_rfl⟩, fun s _ t _ => ⟨?_, le_rfl⟩⟩
  · change (if h : (i : ℕ) < r then _ else _) = _
    rw [dif_pos i.2, show ((s : ℤ) - M + M).toNat = s by omega]
  · change KM B _ _ _ _ = _
    rw [show ((s : ℤ) - M + M).toNat = s by omega, show ((t : ℤ) - M + M).toNat = t by omega]

/-- The library's `Best` is the answer of the text. -/
theorem answer_of_best {Q : Fin r → Finset Pair} {f : ℕ → ℤ → ℤ} (hf : Weights p Γ ν Q B f)
    (hB : IsStrip (Γ (ν - 1)) (Γ ν) B) (i : Fin r) {t : ℕ} (ht : t ≤ M + Y) (a b : ℕ) {x : Option ℤ}
    (h : (shelf p Γ P₀ ν B f).Best i ((t : ℤ) - M) ((a : ℤ) - M) ((b : ℤ) - M) x) :
    Answer (Γ (ν - 1)) (Γ ν) (p i) (fun s => dd p Γ (Q i) (ν - 1) i s + KM B (Γ (ν - 1)) (Γ ν) s t) t a b x := by
  have row : ∀ s ∈ feas (p i) (Γ (ν - 1)) (Γ ν) t, a ≤ s ∧ s ≤ b →
      (shelf p Γ P₀ ν B f).Row i ((t : ℤ) - M) ((a : ℤ) - M) ((b : ℤ) - M) ((s : ℤ) - M) := by
    rintro s hs ⟨h1, h2⟩
    obtain ⟨hs1, hs2, hs3⟩ := Finset.mem_filter.mp hs
    have hs' : s ≤ M + Y := by have := Finset.mem_range.mp hs1; omega
    refine ⟨⟨by change -(M : ℤ) ≤ _; omega, by change _ ≤ (Y : ℤ); omega⟩, by omega, by omega, p i, src_some i, ?_, ?_⟩
    · change _ ≤ vertex (cutOf (Γ (ν - 1))) _; rwa [vertex_cutOf hs']
    · change vertex (cutOf (Γ (ν - 1))) _ ≤ vertex (cutOf (Γ ν)) _; rwa [vertex_cutOf hs', vertex_cutOf ht]
  have value : ∀ s ∈ feas (p i) (Γ (ν - 1)) (Γ ν) t, f i ((s : ℤ) - M) +
      DynLIS.CubeBlock.mat (cutOf (Γ (ν - 1))) (cutOf (Γ ν)) (gridOf B) ((s : ℤ) - M) ((t : ℤ) - M) =
        dd p Γ (Q i) (ν - 1) i s + KM B (Γ (ν - 1)) (Γ ν) s t := by
    intro s hs
    obtain ⟨hs1, hs2, _⟩ := Finset.mem_filter.mp hs
    have hs' : s ≤ M + Y := by have := Finset.mem_range.mp hs1; omega
    rw [hf.val i s hs' hs2, KM_eq_mat hB hs' ht]
  cases x with
  | none => exact fun s hs h' => h _ (row s hs h')
  | some x =>
    obtain ⟨⟨w, ⟨hw, h1, h2, q, hq, h3, h4⟩, h5⟩, h6⟩ := h
    obtain ⟨s, hs, rfl⟩ := vertex_row hw
    obtain ⟨_, rfl⟩ := src_get hq
    change p i ≤ vertex (cutOf (Γ (ν - 1))) _ at h3
    change vertex (cutOf (Γ (ν - 1))) _ ≤ vertex (cutOf (Γ ν)) _ at h4
    rw [vertex_cutOf hs] at h3
    rw [vertex_cutOf hs, vertex_cutOf ht] at h4
    have hmem : s ∈ feas (p i) (Γ (ν - 1)) (Γ ν) t :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h3, h4⟩
    refine ⟨⟨s, hmem, ⟨by omega, by omega⟩, ?_⟩, fun s' hs' h' => ?_⟩
    · exact (value s hmem).symm.trans h5
    · exact (value s' hs').symm.le.trans (h6 _ (row s' hs' h'))

/-- "at most two for each point": the list of the cells of marked steps. -/
theorem cells_length (hB : IsStrip (Γ (ν - 1)) (Γ ν) B) (hle : StLe (Γ (ν - 1)) (Γ ν)) {cs : Cells}
    (h : IsCells M Y (cutOf (Γ (ν - 1))) (cutOf (Γ ν)) (gridOf B) cs) : cs.length ≤ 2 * B.card := by
  classical
  obtain ⟨π, hπ⟩ := exists_kernel hle hB
  refine (length_le_steps h.1 ((Finset.Icc 1 (M + Y)).filter fun ξ => Marked (Γ (ν - 1)) B ξ)
    (fun ξ => ((ξ : ℤ) - 1 - M, (π ξ : ℤ) - 1 - M)) ?_).trans (marked_count _ fun _ h => h)
  rintro ⟨e, d⟩ hx
  obtain ⟨⟨e1, e2⟩, ⟨d1, d2⟩, h3, h4⟩ := (h.2 e d).mp hx
  obtain ⟨ξ, rfl⟩ : ∃ ξ : ℕ, e = (ξ : ℤ) - 1 - M := ⟨(e + 1 + M).toNat, by omega⟩
  obtain ⟨η, rfl⟩ : ∃ η : ℕ, d = (η : ℤ) - 1 - M := ⟨(d + 1 + M).toNat, by omega⟩
  refine ⟨ξ, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (label_iff (by omega) (by omega)).mp h3⟩, ?_⟩
  rw [(cell_iff hB hπ (by omega) (by omega) (by omega) (by omega)).mp h4]

end Legs

end RangeLIS.PaperText
