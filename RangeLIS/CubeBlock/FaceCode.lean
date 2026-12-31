module

public import RangeLIS.CubeBlock.Contracts

/-!
# Values with ties become distinct even integers: `CodeStmt`

A key `slot v s` with `0 ≤ s ≤ 2M` is a number with two digits, so keys are compared like pairs `(v, s)` (`slot_lt`). The second digits of
points lie in `0 … M − 1`, those of pivots in `M … 2M − 1`, that of a threshold is `2M`. So a point is above a pivot or a threshold exactly
if its value is larger, and of two points, the later one is above exactly if its value is larger (`Held.*`). Hence a rectangle contains the
same points before and after the coding, and they have the same increasing subsequences (`score_map`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS CubeOuter
open DirectLIS (Grid)

namespace K9

variable {M U l : ℤ} {z p : Point}

/-! ### Two digits -/

theorem slot_lt {v v' s s' : ℤ} (h0 : 0 ≤ s) (h1 : s ≤ 2 * M) (h0' : 0 ≤ s') (h1' : s' ≤ 2 * M) :
    slot M U v s < slot M U v' s' ↔ v < v' ∨ (v = v' ∧ s < s') := by
  unfold slot
  rcases lt_trichotomy v v' with h | rfl | h
  · have : (v + U) * (2 * M + 1) + (2 * M + 1) ≤ (v' + U) * (2 * M + 1) := by nlinarith
    omega
  · omega
  · have : (v' + U) * (2 * M + 1) + (2 * M + 1) ≤ (v + U) * (2 * M + 1) := by nlinarith
    omega

theorem slot_le {v v' s s' : ℤ} (h0 : 0 ≤ s) (h1 : s ≤ 2 * M) (h0' : 0 ≤ s') (h1' : s' ≤ 2 * M) :
    slot M U v s ≤ slot M U v' s' ↔ v < v' ∨ (v = v' ∧ s ≤ s') := by
  rw [← not_lt, slot_lt h0' h1' h0 h1]; omega

/-- The least and the greatest key. -/
theorem slot_zero : slot M U (-U) 0 = 2 := by unfold slot; ring

theorem slot_top : slot M U U (2 * M) = 2 * (2 * M + 1) * (2 * U + 1) := by unfold slot; ring

theorem codeValue_eq (i : ℤ) : codeValue M U i = (4 * M + 2) * (i + U + 1) := by unfold codeValue slot; ring

/-- A point of the strip with values from `-U` to `U`. -/
structure Held (M U l : ℤ) (z : Point) : Prop where
  left : l < z.1
  right : z.1 ≤ l + M
  low : -U ≤ z.2
  high : z.2 ≤ U

/-! ### Comparing coded points, pivots and thresholds -/

theorem Held.value_lt (h : Held M U l z) (i : ℤ) : codeValue M U i < (codePoint M U l z).2 ↔ i < z.2 := by
  have := h.left; have := h.right
  simp only [codeValue, codePoint]; rw [slot_lt (by omega) (by omega) (by omega) (by omega)]; omega

theorem Held.le_value (h : Held M U l z) (j : ℤ) : (codePoint M U l z).2 ≤ codeValue M U j ↔ z.2 ≤ j := by
  have := h.value_lt j; omega

theorem Held.pivot_lt (h : Held M U l z) (hp : Held M U l p) : (codePivot M U l p).2 < (codePoint M U l z).2 ↔ p.2 < z.2 := by
  have := h.left; have := h.right; have := hp.left; have := hp.right
  simp only [codePivot, codePoint]; rw [slot_lt (by omega) (by omega) (by omega) (by omega)]; omega

theorem Held.pivot_ne (h : Held M U l z) (hp : Held M U l p) : (codePoint M U l z).2 ≠ (codePivot M U l p).2 := by
  have := h.left; have := h.right; have := hp.left; have := hp.right
  intro e
  have a := slot_le (M := M) (U := U) (v := z.2) (v' := p.2) (s := M - (z.1 - l)) (s' := 2 * M - (p.1 - l))
      (by omega) (by omega) (by omega) (by omega)
  have b := slot_le (M := M) (U := U) (v := p.2) (v' := z.2) (s := 2 * M - (p.1 - l)) (s' := M - (z.1 - l))
      (by omega) (by omega) (by omega) (by omega)
  simp only [codePivot, codePoint] at e
  rw [e] at a b
  have := a.1 le_rfl; have := b.1 le_rfl; omega

/-- The key of a threshold and that of a pivot. -/
theorem Held.pivot_value (hp : Held M U l p) (i : ℤ) : (codePivot M U l p).2 < codeValue M U i ↔ p.2 ≤ i := by
  have := hp.left; have := hp.right
  simp only [codePivot, codeValue]; rw [slot_lt (by omega) (by omega) (by omega) (by omega)]; omega

/-- Of two points, the later one has the larger key exactly if it has the larger value. -/
theorem Held.key_lt {a b : Point} (ha : Held M U l a) (hb : Held M U l b) (h : a.1 < b.1) :
    (codePoint M U l a).2 < (codePoint M U l b).2 ↔ a.2 < b.2 := by
  have := ha.left; have := ha.right; have := hb.left; have := hb.right
  simp only [codePoint]; rw [slot_lt (by omega) (by omega) (by omega) (by omega)]; omega

theorem codePoint_inj : Function.Injective (codePoint M U l) := fun a b h => by
  simp only [codePoint, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e : a.1 = b.1 := by omega
  rw [e] at h2
  refine Prod.ext e ?_
  unfold slot at h2
  have h3 : (a.2 - b.2) * (2 * M + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h <;> omega

theorem Held.box (h : Held M U l z) : 1 ≤ (codePoint M U l z).1 ∧ (codePoint M U l z).1 ≤ 2 * M ∧ 1 ≤ (codePoint M U l z).2 ∧
    (codePoint M U l z).2 ≤ 2 * (2 * M + 1) * (2 * U + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have a := (slot_le (M := M) (U := U) (v := -U) (v' := z.2) (s := 0) (s' := M - (z.1 - l)) (by omega) (by omega) (by omega) (by omega)).2 (by omega)
  have b := (slot_le (M := M) (U := U) (v := z.2) (v' := U) (s := M - (z.1 - l)) (s' := 2 * M)
      (by omega) (by omega) (by omega) (by omega)).2 (by omega)
  rw [slot_zero] at a; rw [slot_top] at b
  simp only [codePoint]; omega

theorem Held.pivot_box (h : Held M U l p) : 1 ≤ (codePivot M U l p).1 ∧ (codePivot M U l p).1 ≤ 2 * M ∧ 1 ≤ (codePivot M U l p).2 ∧
    (codePivot M U l p).2 ≤ 2 * (2 * M + 1) * (2 * U + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have a := (slot_le (M := M) (U := U) (v := -U) (v' := p.2) (s := 0) (s' := 2 * M - (p.1 - l))
      (by omega) (by omega) (by omega) (by omega)).2 (by omega)
  have b := (slot_le (M := M) (U := U) (v := p.2) (v' := U) (s := 2 * M - (p.1 - l)) (s' := 2 * M)
      (by omega) (by omega) (by omega) (by omega)).2 (by omega)
  rw [slot_zero] at a; rw [slot_top] at b
  simp only [codePivot]; omega

/-! ### Scores -/

theorem lis_le_of_imp {α : Type} {K : List α} {f g : α → ℤ} (h : K.Pairwise fun a b => f a < f b → g a < g b) : lis (K.map f) ≤ lis (K.map g) := by
  obtain ⟨s, hs, inc, len⟩ := exists_lis (K.map f)
  obtain ⟨t, ht, rfl⟩ := List.sublist_map_iff.1 hs
  rw [← len, List.length_map, ← List.length_map (f := g)]
  exact le_lis (ht.map g) (List.pairwise_map.2 ((List.pairwise_map.1 inc).imp₂ (fun _ _ a b => b a) (h.sublist ht)))

/-- A map that keeps the order of the points and the points of a rectangle keeps its score. -/
theorem score_map {Z : Grid} {f : Point → Point} {u v u' v' : Point} (h : Z.Pairwise fun a b => ((f a).2 < (f b).2 ↔ a.2 < b.2))
    (hr : ∀ z ∈ Z, WaveLIS.interior u' v' (f z) = WaveLIS.interior u v z) : score (Z.map f) u' v' = score Z u v := by
  have e : (Z.map f).filter (WaveLIS.interior u' v') = (Z.filter (WaveLIS.interior u v)).map f := by
    rw [List.filter_map]; congr 1
    exact List.filter_congr fun z hz => hr z hz
  unfold score
  rw [e, List.map_map]
  have h' := h.sublist (List.filter_sublist (p := WaveLIS.interior u v))
  congr 1
  exact le_antisymm (lis_le_of_imp (h'.imp fun a => a.1)) (lis_le_of_imp (h'.imp fun a => a.2))

theorem code_order {Z : Grid} (hs : Sorted Z) (hZ : ∀ z ∈ Z, Held M U l z) :
    Z.Pairwise fun a b => ((codePoint M U l a).2 < (codePoint M U l b).2 ↔ a.2 < b.2) :=
  hs.imp_of_mem fun ha hb h => (hZ _ ha).key_lt (hZ _ hb) h

theorem code_grid {Z : Grid} (hs : Sorted Z) (hZ : ∀ z ∈ Z, Held M U l z) :
    InGrid (2 * M) (2 * (2 * M + 1) * (2 * U + 1)) (Z.map (codePoint M U l)) := by
  refine ⟨List.pairwise_map.2 (hs.imp fun h => ?_), ?_, fun z hz => ?_⟩
  · simp only [codePoint]; omega
  · rw [List.map_map]
    refine List.pairwise_map.2 (hs.imp_of_mem fun {a b} ha hb h => ?_)
    have := (hZ _ ha).left; have := (hZ _ ha).right; have := (hZ _ hb).left; have := (hZ _ hb).right
    have k := (hZ _ ha).key_lt (hZ _ hb) h
    have k' : (codePoint M U l b).2 < (codePoint M U l a).2 ↔ b.2 < a.2 ∨ (b.2 = a.2 ∧ M - (b.1 - l) < M - (a.1 - l)) := by
      simp only [codePoint]; exact slot_lt (by omega) (by omega) (by omega) (by omega)
    simp only [Function.comp]; omega
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    exact (hZ y hy).box

theorem score_values {Z : Grid} (hs : Sorted Z) (hZ : ∀ z ∈ Z, Held M U l z) (i j : ℤ) :
    score (Z.map (codePoint M U l)) (0, codeValue M U i) (2 * M, codeValue M U j) = score Z (l, i) (l + M, j) :=
  score_map (code_order hs hZ) fun z hz => by
    have h := hZ z hz
    have := h.value_lt i; have := h.le_value j; have := h.left; have := h.right; have := h.box
    have e : (codePoint M U l z).1 = 2 * (z.1 - l) := rfl
    simp only [WaveLIS.interior, decide_eq_decide]; omega

theorem score_below {Z : Grid} (hs : Sorted Z) (hZ : ∀ z ∈ Z, Held M U l z) (hp : Held M U l p) (i : ℤ) :
    score (Z.map (codePoint M U l)) (0, codeValue M U i) (codePivot M U l p) = score Z (l, i) p :=
  score_map (code_order hs hZ) fun z hz => by
    have h := hZ z hz
    have := h.value_lt i; have := h.pivot_lt hp; have := h.left
    have e : (codePoint M U l z).1 = 2 * (z.1 - l) := rfl
    have e' : (codePivot M U l p).1 = 2 * (p.1 - l) := rfl
    simp only [WaveLIS.interior, decide_eq_decide]; omega

theorem score_after {Z : Grid} (hs : Sorted Z) (hZ : ∀ z ∈ Z, Held M U l z) (hp : Held M U l p) (j : ℤ) :
    score (Z.map (codePoint M U l)) (codePivot M U l p) (2 * M, codeValue M U j) = score Z p (l + M, j) :=
  score_map (code_order hs hZ) fun z hz => by
    have h := hZ z hz
    have := h.le_value j; have := h.pivot_lt hp; have := h.right
    have e : (codePoint M U l z).1 = 2 * (z.1 - l) := rfl
    have e' : (codePivot M U l p).1 = 2 * (p.1 - l) := rfl
    simp only [WaveLIS.interior, decide_eq_decide]; omega

theorem code_anti {ps : List Point} (h : Stairs ps) (hp : ∀ p ∈ ps, Held M U l p) :
    (ps.map (codePivot M U l)).Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2 := by
  refine List.pairwise_map.2 (h.imp_of_mem fun {a b} ha hb h => ?_)
  have := (hp _ ha).left; have := (hp _ ha).right; have := (hp _ hb).left; have := (hp _ hb).right
  simp only [codePivot]
  rw [slot_lt (by omega) (by omega) (by omega) (by omega)]; omega

end K9

open K9

end DynLIS.CubeBlock
