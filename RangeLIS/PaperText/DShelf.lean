import RangeLIS.PaperText.DStripSteps
import RangeLIS.PaperText.DPieces
import RangeLIS.PaperText.DSelCorner

/-!
# The selector of a strip as a `Shelf` of the library

`Shelf` (`CubeBlock/Programs.lean`) is the library's record of what a selector works on.  Here: the shelf of strip `ν ≥ 2`
of a layer satisfies the hypotheses `Shelf.Good` of the library, and the lists that the library's programs exchange are
short.
-/

namespace RangeLIS.PaperText.Legs

open DynLIS DynLIS.CubeOuter DynLIS.CubeBlock

variable {M Y r : ℕ} {p : Fin r → Pair} {P₀ P A B : Finset Pair} {S g ν : ℕ} {Γ : ℕ → Staircase M Y} {c : Pair}
  {G G' : Staircase M Y}

/-- The shelf of strip `ν` with the points `B`, with weights `f`. -/
noncomputable def shelf (p : Fin r → Pair) (Γ : ℕ → Staircase M Y) (P₀ : Finset Pair) (ν : ℕ) (B : Finset Pair)
    (f : ℕ → ℤ → ℤ) : Shelf where
  X := M
  Y := Y
  P := cutOf (Γ (ν - 1))
  Q := cutOf (Γ ν)
  Z₀ := gridOf (strip p Γ P₀ ν)
  Z := gridOf B
  src := List.ofFn p
  f := f

/-- Source `i` sees the points `Q i`; all of them see the points `B` in strip `ν`; and `f i` are the weights
`d(i,s) = ch(p_i,Γ_{ν-1}(s))` on the rows `s` with `p_i ≤ Γ_{ν-1}(s)`.  (During an event the sources are treated one after
the other, so they need not all see the same points.) -/
structure Weights (p : Fin r → Pair) (Γ : ℕ → Staircase M Y) (ν : ℕ) (Q : Fin r → Finset Pair) (B : Finset Pair)
    (f : ℕ → ℤ → ℤ) : Prop where
  pts : ∀ i, PointSet M Y (Q i)
  same : ∀ i, strip p Γ (Q i) ν = B
  val : ∀ i : Fin r, ∀ s ≤ M + Y, p i ≤ Γ (ν - 1) s → f i ((s : ℤ) - M) = dd p Γ (Q i) (ν - 1) i s

theorem gridOf_filter (h : InjPos A) (q : Pair → Prop) [DecidablePred q] :
    (gridOf A).filter (fun x => decide (q x)) = gridOf (A.filter q) := by
  have h2 : ((gridOf A).filter fun x => decide (q x)).Perm (gridOf (A.filter q)) := by
    rw [List.perm_ext_iff_of_nodup ((gridOf_nodup A).filter _) (gridOf_nodup _)]
    intro a
    rw [List.mem_filter, mem_gridOf, mem_gridOf, Finset.mem_filter, decide_eq_true_eq]
  exact h2.eq_of_pairwise (fun a b _ _ (h3 : a.1 < b.1) (h4 : b.1 < a.1) => absurd h3 (by omega))
    ((gridOf_sorted h).sublist List.filter_sublist) (gridOf_sorted (h.mono (Finset.filter_subset _ _)))

/-- The points of strip `ν` are the relevant points between the two cuts. -/
theorem between_strip (hP : PointSet M Y P) :
    between (cutOf (Γ (ν - 1))) (cutOf (Γ ν)) (gridOf (rel p P)) = gridOf (strip p Γ P ν) := by
  classical
  have hr : PointSet M Y (rel p P) := hP.mono (Finset.filter_subset _ _)
  unfold between
  rw [gridOf_filter hr.injPos]
  congr 1
  ext x
  unfold strip rel
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have hv := hP.isVertex h1
    exact ⟨h1, h2, (past_iff hv).mp h3, not_not.mp fun h => h4 ((past_iff hv).mpr h)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hv := hP.isVertex h1
    exact ⟨⟨h1, h2⟩, (past_iff hv).mpr h3, fun h => (past_iff hv).mp h h4⟩

theorem vertex_row {w : ℤ} (hw : IsV (M : ℤ) Y w) : ∃ s : ℕ, s ≤ M + Y ∧ w = (s : ℤ) - M :=
  ⟨(w + M).toNat, by obtain ⟨a, b⟩ := hw; omega, by obtain ⟨a, b⟩ := hw; omega⟩

theorem src_get {i : ℕ} {q : Pair} (h : (List.ofFn p)[i]? = some q) : ∃ hi : i < r, q = p ⟨i, hi⟩ := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.length_ofFn] at hi
  exact ⟨hi, by rw [← e]; simp⟩

theorem src_some (i : Fin r) : (List.ofFn p)[(i : ℕ)]? = some (p i) := by
  rw [List.getElem?_eq_getElem (by simp)]; simp

/-- Every source sees a grid. -/
theorem shelf_from {Q : Fin r → Finset Pair} {f : ℕ → ℤ → ℤ} (h : Weights p Γ ν Q B f) (i : Fin r) :
    (shelf p Γ P₀ ν B f).From i (gridOf (rel p (Q i))) := by
  have hr : PointSet M Y (rel p (Q i)) := (h.pts i).mono (Finset.filter_subset _ _)
  refine ⟨inGrid hr, ?_, fun q hq w hw hle => ?_⟩
  · change between (cutOf (Γ (ν - 1))) (cutOf (Γ ν)) _ = gridOf B
    rw [between_strip (h.pts i), h.same i]
  · obtain ⟨hi, rfl⟩ := src_get hq
    obtain ⟨s, hs, rfl⟩ := vertex_row hw
    change p i ≤ vertex (cutOf (Γ (ν - 1))) _ at hle
    change f i _ = WaveLIS.score _ (p i) (vertex (cutOf (Γ (ν - 1))) _)
    rw [vertex_cutOf hs] at hle ⊢
    have h1 : ext (gridOf (rel p (Q i))) (p i) (Γ (ν - 1) s) = _ := ite_eq_left hle
    rw [h.val i s hs hle, ← h1, ← ch_eq_ext hr.injPos]
    exact ch_congr fun x hx _ => ⟨fun h => Finset.mem_filter.mpr ⟨h, i, hx⟩, fun h => (Finset.mem_filter.mp h).1⟩

/-- "Because `Γ_{ν-1}` is the highest staircase that has certain points past it, `u+(1,1)` is one of these points": the
library's hypothesis `Tight`. -/
theorem shelf_tight (hp : Pivots M Y p) (h₀ : PointSet M Y P₀) (hS : 1 ≤ S) (hΓ : LayerStairs p P₀ S g Γ) (h1 : 2 ≤ ν)
    (h2 : ν ≤ g) : Tight (M : ℤ) Y (cutOf (Γ (ν - 1))) (gridOf (strip p Γ P₀ ν)) := by
  intro w w1 w2 e1 e2
  obtain ⟨s, hs⟩ : ∃ s : ℕ, w = (s : ℤ) - M := ⟨(w + M).toNat, by omega⟩
  subst hs
  have a1 : cutOf (Γ (ν - 1)) ((s : ℤ) - M - 1) = (Γ (ν - 1) (s - 1)).1 := by
    rw [show (s : ℤ) - M - 1 = ((s - 1 : ℕ) : ℤ) - M by omega, cutOf_at]
  have a2 : cutOf (Γ (ν - 1)) ((s : ℤ) - M + 1) = (Γ (ν - 1) (s + 1)).1 := by
    rw [show (s : ℤ) - M + 1 = ((s + 1 : ℕ) : ℤ) - M by push_cast; ring, cutOf_at]
  rw [a1, cutOf_at] at e1
  rw [a2, cutOf_at] at e2
  have d := (Γ (ν - 1)).diag (show s ≤ M + Y by omega)
  have st1 := (Γ (ν - 1)).step (s - 1) (by omega)
  have st2 := (Γ (ν - 1)).step s (by omega)
  rw [show s - 1 + 1 = s by omega] at st1
  have hw := st1.resolve_right fun e => by rw [e] at e1; exact lt_irrefl _ e1
  have hn := st2.resolve_left fun e => by rw [e] at e2; simp only at e2; omega
  have := (selector_turn hp h₀ hS hΓ h1 h2 (by omega) (by omega) hw hn).1
  rw [cutOf_at, mem_gridOf]
  have e : (Γ (ν - 1) s).1 + ((s : ℤ) - M) + 1 = (Γ (ν - 1) s).2 + 1 := by omega
  rwa [e]

/-- The shelf of a strip `ν ≥ 2` satisfies the library's hypotheses. -/
theorem shelf_good (hp : Pivots M Y p) (h₀ : PointSet M Y P₀) (hS : 1 ≤ S) (hΓ : LayerStairs p P₀ S g Γ) (h1 : 2 ≤ ν)
    (h2 : ν ≤ g) (hr : r ≤ M + 1) {Q : Fin r → Finset Pair} {f : ℕ → ℤ → ℤ} (h : Weights p Γ ν Q B f) :
    (shelf p Γ P₀ ν B f).Good (M + Y + 1) := by
  have mono : ∀ {μ ν' : ℕ}, μ ≤ ν' → ν' ≤ g → StLe (Γ μ) (Γ ν') := fun a b => stairs_mono hp h₀ hΓ a b
  refine ⟨⟨?_, ?_⟩, isCut, isCut, cut_under (mono (by omega) h2), shelf_tight hp h₀ hS hΓ h1 h2,
    ⟨inGrid (strip_pts h₀), between_all (isStrip_strip h₀)⟩, ?_, ?_, fun i hi => ?_⟩
  · change (M : ℤ) + Y ≤ ((M + Y + 1 : ℕ) : ℤ); push_cast; omega
  · change (List.ofFn p).length ≤ _; rw [List.length_ofFn]; omega
  · change (List.ofFn p).Pairwise _
    rw [List.pairwise_ofFn]; exact fun i j hij => hp.anti i j hij
  · intro q hq
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hq
    obtain ⟨a1, _, a3, _⟩ := hp.vert i
    obtain ⟨s, hs, e⟩ := hΓ.low_on i
    refine ⟨a1, a3, (s : ℤ) - M, ⟨by change -(M : ℤ) ≤ _; omega, by change _ ≤ (Y : ℤ); omega⟩, ?_⟩
    change p i ≤ vertex (cutOf (Γ (ν - 1))) _
    rw [vertex_cutOf hs, ← e]
    exact mono (Nat.zero_le _) (by omega) s hs
  · change i < (List.ofFn p).length at hi
    rw [List.length_ofFn] at hi
    exact ⟨_, shelf_from h ⟨i, hi⟩⟩

/-! ### The lists of cells -/

/-- An edge of the library has the label of a point iff the step is marked. -/
theorem label_iff {ξ : ℕ} (h1 : 1 ≤ ξ) (h2 : ξ ≤ M + Y) :
    label (cutOf G) ((ξ : ℤ) - 1 - M) ∈ labels (gridOf A) ↔ Marked G A ξ := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le' h1
  have a1 : cutOf G (((x + 1 : ℕ) : ℤ) - 1 - M) = (G x).1 := by
    rw [show ((x + 1 : ℕ) : ℤ) - 1 - M = (x : ℤ) - M by push_cast; ring, cutOf_at]
  have a2 : cutOf G (((x + 1 : ℕ) : ℤ) - 1 - M + 1) = (G (x + 1)).1 := by
    rw [show ((x + 1 : ℕ) : ℤ) - 1 - M + 1 = ((x + 1 : ℕ) : ℤ) - M by ring, cutOf_at]
  have d := G.diag (show x ≤ M + Y by omega)
  rw [K1.mem_labels]
  unfold label Marked WestAt NorthAt
  rw [a1, a2]
  simp only [Nat.add_sub_cancel, mem_gridOf]
  rcases G.step x (by omega) with e | e <;> rw [e]
  · rw [ite_eq_left (show (G x).1 - 1 < (G x).1 by omega)]
    simp only [Prod.mk.injEq, true_and, Bool.false_eq_true, false_and, or_false]
    constructor
    · rintro ⟨z, hz, e'⟩; exact Or.inl ⟨z, hz, h1, h2, e', by omega⟩
    · rintro (⟨z, hz, _, _, e', _⟩ | ⟨z, hz, _, _, e', e''⟩)
      · exact ⟨z, hz, e'⟩
      · omega
  · rw [ite_eq_right (lt_irrefl _)]
    simp only [Prod.mk.injEq, true_and, Bool.true_eq_false, false_and, false_or]
    constructor
    · rintro ⟨z, hz, e'⟩; exact Or.inr ⟨z, hz, h1, h2, by push_cast at e'; omega, by push_cast at e'; omega⟩
    · rintro (⟨z, hz, _, _, e', e''⟩ | ⟨z, hz, _, _, e', _⟩)
      · omega
      · exact ⟨z, hz, by push_cast; omega⟩

end RangeLIS.PaperText.Legs
