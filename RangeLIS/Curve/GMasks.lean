import RangeLIS.Curve.GGiven

/-!
# One group: tree, clips and masks as H asks for them

**Paper:** `thm:ordered-maxima`.

`group_tree`, `group_low`, `group_way`, `group_shared`, `group_events`.  Every request has its own correction list here (`ls = [(0,0), (1,1), …]`), so the sum of the lists is listing plus internal variation.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.Curve.High (mx First Legs low low_eq sumL sumL_le sumL_const sumL_add sumL_congr sumL_map Way)
open RangeLIS.Curve.Pass (Probe)

variable {σ τ α : Type} {N : Nums} {V : View σ τ} {G : Stand σ τ} {Φ : Family} {M : Mat} {n k r q miss κ B : ℕ} {L : List Probe} {C : Call σ τ} {t : ℕ} {Ds : List (CellS σ τ)}

/-- The cell of the layer `c`. -/
def cellOf (C : Call σ τ) (Ds : List (CellS σ τ)) (c : ℕ) : Option (CellS σ τ) := (C.A[c]?).bind fun Y => Ds[Y.cell]?

/-- The tree of the cells, for the numbers of the layers. -/
def treeOf (G : Stand σ τ) (C : Call σ τ) (Ds : List (CellS σ τ)) : High.Tree ℕ :=
  ⟨fun c => (cellOf C Ds c).elim 0 G.node.dep, fun c => (cellOf C Ds c).elim 0 G.node.lo, fun c => (cellOf C Ds c).elim 0 G.node.hi⟩

theorem At.of_cell {c : ℕ} {Y : Seen σ τ} {D : CellS σ τ} (h : At Φ V G M C Ds c Y D) : cellOf C Ds c = some D := by
  unfold cellOf; rw [h.at_]; exact h.cell

theorem group_tree (hB : Base N V G Φ M n k r q miss κ B) (hc : Called N G Φ n r L C t Ds) : (groupOf Φ G M V C).InTree (treeOf G C Ds) r (r * r) := by
  classical
  constructor
  · intro c h
    obtain ⟨Y, D, a⟩ := vis_at hc h
    simp only [treeOf, a.of_cell, Option.elim]
    exact hB.view.deep D a.mem
  · intro c h
    obtain ⟨Y, D, a⟩ := vis_at hc h
    simp only [treeOf, a.of_cell, Option.elim, a.box]
    exact hB.view.inside D a.mem
  · intro c h c' h' e
    obtain ⟨Y, D, a⟩ := vis_at hc h
    obtain ⟨Y', D', a'⟩ := vis_at hc h'
    simp only [treeOf, a.of_cell, a'.of_cell, Option.elim] at e ⊢
    exact hB.view.apart D a.mem D' a'.mem e
  · intro c h
    obtain ⟨Y, D, a⟩ := vis_at hc h
    have e := vis_count (Φ := Φ) (V := V) (M := M) hc (fun Y' => ∃ D', Ds[Y'.cell]? = some D' ∧ (G.node.dep D' = G.node.dep D ∧ G.node.lo D' = G.node.lo D ∧ G.node.hi D' = G.node.hi D))
      (fun c' => (treeOf G C Ds).dep c' = (treeOf G C Ds).dep c ∧ (treeOf G C Ds).lo c' = (treeOf G C Ds).lo c ∧ (treeOf G C Ds).hi c' = (treeOf G C Ds).hi c) fun c' Y' hY' => by
        obtain ⟨D', a'⟩ := at_of (Φ := Φ) (V := V) (M := M) hc hY'
        simp only [treeOf, a.of_cell, a'.of_cell, Option.elim, a'.cell, Option.some.injEq, exists_eq_left']
    have e' := cells_count hc (fun D hD => (hB.view.layers D hD).2) fun D' => G.node.dep D' = G.node.dep D ∧ G.node.lo D' = G.node.lo D ∧ G.node.hi D' = G.node.hi D
    refine le_trans (le_of_eq ?_) (e.le.trans (e'.trans (Nat.mul_le_mul_left _ (le_trans (le_of_eq ?_) (hB.view.sharing D a.mem)))))
    · congr 1
    · congr 1

/-- The clip of a request. -/
def clipOf (Φ : Family) (C : Call σ τ) (i : ℤ) : ℤ := Φ.l (C.req i).i

theorem clip_rng (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) {i : ℤ} (h1 : 0 ≤ i) (h2 : i < (groupOf Φ G M V C).b) : Φ.d ≤ clipOf Φ C i ∧ clipOf Φ C i ≤ Φ.e := by
  have a := (ask_at hL hc h1 h2).2.1.name
  have := hB.family.clip _ _ a.1 le_rfl a.2
  exact ⟨this.1, this.2.2⟩

theorem clip_up (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) {i i' : ℤ} (h1 : 0 ≤ i) (h : i ≤ i') (h2 : i' < (groupOf Φ G M V C).b) : clipOf Φ C i ≤ clipOf Φ C i' := by
  have a := (ask_at hL hc h1 (h.trans_lt h2)).2.1.name
  have b := ask_at hL hc (h1.trans h) h2
  exact (hB.family.clip _ _ a.1 (ask_mono hL hc h1 h b.2.2).1 b.2.1.name.2).2.1

theorem group_low (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) : (groupOf Φ G M V C).Low (clipOf Φ C) Φ.Λ := by
  constructor
  · intro i h1 h2
    have := clip_rng hB hL hc h1 h2
    exact ⟨by show V.d ≤ _; rw [hB.ends.1]; exact this.1, by show _ ≤ V.e; rw [hB.ends.2]; exact this.2⟩
  · exact fun i i' h1 h h2 => clip_up hB hL hc h1 h h2
  · exact fun i x _ _ _ h => low_eq h
  · exact fun i x _ _ _ h => low_eq h
  · intro c h x p h1 h2 h3 h4
    obtain ⟨Y, D, a⟩ := vis_at hc h
    rw [a.box] at h1 h2 h3 h4
    rw [a.leg]
    exact hB.view.slope D a.mem Y.lay a.lay x p h1 h2 h3 h4

theorem group_way (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) : Way ((groupOf Φ G M V C).dom (clipOf Φ C)) k (groupOf Φ G M V C).fh (groupOf Φ G M V C).f := by
  refine way_map (S := Φ.dom) (φ := fun i => (C.req i).i) (T := fun F i x => low Φ.l Φ.Λ F (C.req i).i x) ⟨?_, ?_, fun s _ => rfl, ?_, ?_⟩ ?_ hB.family.way
  · intro s h
    have a := (ask_at (V := V) hL hc h.1 h.2).2.1.name
    exact ⟨a.1, by show (C.req s).i < Φ.n₁ + 1; have := a.2; omega⟩
  · intro s t h h' st
    exact (ask_mono hL hc h.1 st (ask_at (V := V) hL hc h'.1 h'.2).2.2).1
  · show V.e + 1 = Φ.e + 1; rw [hB.ends.2]
  · intro s t h h' st
    exact (hB.family.clip s t h.1 st (by have : t < Φ.n₁ + 1 := h'.2; omega)).2.1
  · intro F s x h
    exact low_above h.2.1

/-! ### The corrections -/

/-- The list of the requests, by their numbers. -/
theorem list_req (hc : Called N G Φ n r L C t Ds) : (List.range L.length).map (fun i : ℕ => C.req i) = L := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map]
  by_cases h : i < L.length
  · have := hc.get i (by omega) (by omega)
    rw [Int.toNat_natCast] at this
    rw [this, List.getElem?_range h]; rfl
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega), List.getElem?_eq_none (by omega)]; rfl

/-- The correction of a request is the correction of its name. -/
theorem turn_eq (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) {i x : ℤ} (h1 : 0 ≤ i) (h2 : i < (groupOf Φ G M V C).b) (hx : (C.req i).x₀ ≤ x) :
    (groupOf Φ G M V C).f i x - (groupOf Φ G M V C).fh i x = Φ.turn (C.req i).i x := by
  have a := (ask_at hL hc h1 h2).2.1.sites.1
  show low Φ.l Φ.Λ Φ.f₁ (C.req i).i x - low Φ.l Φ.Λ Φ.f₀ (C.req i).i x = _
  rw [low_above (a.trans hx), low_above (a.trans hx)]; rfl

theorem weights_sum (L : List Probe) : (sumL L fun p => 1 + vary (Φ.turn p.i) p.x₀ p.x₁) ≤ L.length + (L.map Φ.weight).sum := by
  rw [sumL_add, sumL_const, Nat.mul_one]
  exact Nat.add_le_add_left (sumL_le fun p _ => Nat.le_add_left _ _) _

theorem group_shared (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) :
    (groupOf Φ G M V C).Shared ((List.range L.length).map fun i : ℕ => ((i : ℤ), (i : ℤ))) (L.length + (L.map Φ.weight).sum) := by
  have hb : (groupOf Φ G M V C).b = L.length := by show ((C.J.size : ℕ) : ℤ) = _; rw [hc.size]
  constructor
  · intro i h1 h2
    exact ⟨(i, i), List.mem_map.2 ⟨i.toNat, List.mem_range.2 (by omega), by rw [Int.toNat_of_nonneg h1]⟩, le_rfl, le_rfl⟩
  · intro w hw i _ _ h3 h4
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hw
    obtain rfl : i = m := le_antisymm h4 h3
    exact ⟨⟨rfl, rfl⟩, fun _ _ _ => rfl⟩
  · refine le_trans (le_of_eq ?_) (weights_sum (Φ := Φ) L)
    conv_rhs => rw [← list_req hc]
    rw [sumL_map, sumL_map]
    refine sumL_congr fun i hi => ?_
    have hi := List.mem_range.1 hi
    congr 1
    exact vary_congr fun x x1 _ => turn_eq hL hc (by omega) (by omega) x1

/-- The events of a layer since its references: at most its age, and at most the age that the program knows. -/
def eventsOf (G : Stand σ τ) (C : Call σ τ) (c : ℕ) : ℕ := (C.A[c]?).elim 0 fun Y => min (G.w Y.lay.name) G.age

theorem group_events (hB : Base N V G Φ M n k r q miss κ B) (hc : Called N G Φ n r L C t Ds) : (groupOf Φ G M V C).Events (eventsOf G C) := by
  intro c h
  obtain ⟨Y, D, a⟩ := vis_at hc h
  have g := hB.view.good D a.mem Y.lay a.lay
  obtain ⟨c₁, a1, a2, a3⟩ := g.first.path
  obtain ⟨c₂, b1, b2, b3⟩ := g.path
  have e : eventsOf G C c = min (G.w Y.lay.name) G.age := by unfold eventsOf; rw [a.at_]; rfl
  rw [a.box, a.leg, e]
  exact ⟨path_le a3 (le_min a1 a2), path_le b3 (le_min b1 b2)⟩

/-- **The allowances of the visited terms**: a base for each and `B` for all together. -/
theorem loads_sum (hB : Base N V G Φ M n k r q miss κ B) (hc : Called N G Φ n r L C t Ds) :
    (sumL C.A.toList fun Y => G.w Y.lay.name) + (sumL C.O.toList fun Z => G.w' Z.name) ≤ κ * (C.A.size + C.O.size) + B := by
  have s1 : (sumL C.A.toList fun Y => G.w Y.lay.name - κ) ≤ ((G.cells.flatMap CellS.layers).map fun Y => G.w Y.name - κ).sum := by
    have := sumL_subperm (subperm_flatMap hc.sub CellS.layers) fun Y => G.w Y.name - κ
    rw [← hc.lay, sumL_map] at this; exact this
  have s2 : (sumL C.O.toList fun Z => G.w' Z.name - κ) ≤ (G.lows.map fun Z => G.w' Z.name - κ).sum := sumL_subperm hc.low fun Z => G.w' Z.name - κ
  have t1 : (sumL C.A.toList fun Y => G.w Y.lay.name) ≤ C.A.size * κ + sumL C.A.toList fun Y => G.w Y.lay.name - κ := by
    calc _ ≤ sumL C.A.toList fun Y => κ + (G.w Y.lay.name - κ) := sumL_le fun Y _ => by omega
      _ = _ := by rw [sumL_add, sumL_const, Array.length_toList]
  have t2 : (sumL C.O.toList fun Z => G.w' Z.name) ≤ C.O.size * κ + sumL C.O.toList fun Z => G.w' Z.name - κ := by
    calc _ ≤ sumL C.O.toList fun Z => κ + (G.w' Z.name - κ) := sumL_le fun Y _ => by omega
      _ = _ := by rw [sumL_add, sumL_const, Array.length_toList]
  have := hB.view.load
  rw [Nat.mul_add, Nat.mul_comm κ, Nat.mul_comm κ]
  omega

end RangeLIS.Curve.One
