import RangeLIS.CubeBlock.FaceLegsMain

/-!
# The two structures for the legs of an antichain, sentence by sentence (the text follows the library: `K9.splitS`, `K9.legEventS`)

`Γ₀` is the highest staircase through all pivots (`cutV`), and for the first legs the turned one (`cutT`).  `F.point`, `F.pivot` are the doubled coordinates of the library.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open WaveLIS DynLIS.CubeOuter DynLIS.CubeBlock DynLIS.CubeBlock.K9 RangeLIS.Steps
open DirectLIS (Grid)

variable {F : Frame} {ps : List Point} {z : Point} {σ : Type}

/-- "The points past `Γ₀` are exactly those that are greater than some pivot. … A point is past `Γ₀` if and only if the turned point is not past the turned `Γ₀`." -/
theorem legs_past (hz : In F z) (hp : ∀ p ∈ ps, In F p) :
    (Past (cutV F (ps.map F.pivot)) (F.point z) ↔ ∃ p ∈ ps, p.1 < z.1 ∧ p.2 < z.2) ∧
      (Past (cutT F (ps.map F.pivot)) (F.turn (F.point z)) ↔ ¬ ∃ p ∈ ps, p.1 < z.1 ∧ p.2 < z.2) :=
  ⟨past_point hz hp, past_turn.trans (not_congr (past_point hz hp))⟩

/-- "So every point of the window is in exactly one of the two structures": the lists that the build gives to them, with one search among the pivots for each point. -/
theorem legs_split (hs : Stairs ps) (Z : List Point) :
    (splitS F ps.toArray Z []).val = (upper F ps Z, lower F ps Z) ∧ (∀ z, (sideS ps.toArray z).val = decide (∃ p ∈ ps, p.1 < z.1 ∧ p.2 < z.2)) ∧
      ∀ z ∈ Z, (F.point z ∈ upper F ps Z ∧ F.turn (F.point z) ∉ lower F ps Z) ∨ (F.point z ∉ upper F ps Z ∧ F.turn (F.point z) ∈ lower F ps Z) := by
  refine ⟨by rw [splitS_val hs, List.append_nil], fun z => sideS_val hs z, fun z hz => ?_⟩
  rw [mem_upper, mem_lower]
  tauto

/-- "The pivots are vertices of `Γ₀`", and the turned ones of the turned staircase. -/
theorem legs_vertices {n : ℕ} {l r : ℤ} {w : Win} (h : Base n l r w ps) : let F := frame n l r
    (∀ p ∈ ps, vertex (cutV F (ps.map F.pivot)) ((F.pivot p).2 - (F.pivot p).1) = F.pivot p) ∧
      ∀ p ∈ ps, vertex (cutT F (ps.map F.pivot)) ((F.back (F.pivot p)).2 - (F.back (F.pivot p)).1) = F.back (F.pivot p) := by
  intro F
  have up := up_ready h
  exact ⟨fun p hp => (up.2.2.2 _ (List.mem_map_of_mem hp)).1, fun p hp => vertex_cutT (up.2.2.2 _ (List.mem_map_of_mem hp)).1⟩

/-- "A chain that ends at or below a pivot has no point past `Γ₀`, and one that begins at a pivot has only such points.  Points that cannot be compared with any pivot are in the structure for the first legs.
They change no score there": both legs are the scores among all points `W` of the window. -/
theorem legs_scores {W : List Point} {p : Point} (hs : Sorted W) (hW : ∀ z ∈ W, In F z) (anti : Stairs ps) (hp : p ∈ ps) (hp' : In F p) :
    (∀ i, score (lower F ps W) (F.back (F.pivot p)) (F.X, F.Y - F.key i) = score W (F.l, i) p) ∧
      ∀ j, score (upper F ps W) (F.pivot p) (F.X, F.key j) = score W p (F.l + F.M, j) :=
  ⟨fun i => score_lower hs hW anti hp hp' i, fun j => score_upper hs hW hp hp' j⟩

/-- "A local event changes only one of the two structures", the one whose points it belongs to; the state before the event is kept. -/
theorem legs_event (O : SideOps σ) (F : Frame) (s : Face σ) (z : Point) : let r := (legEventS O F s z).val
    r.1 = s ∧ r.2.1.piv = s.piv ∧ ((sideS s.piv z).val = true → r.2.1.dn = s.dn ∧ r.2.1.up = (O.toggle s.up (F.point z)).val.1) ∧
      ((sideS s.piv z).val = false → r.2.1.up = s.up ∧ r.2.1.dn = (O.toggle s.dn (F.turn (F.point z))).val.1) := by
  cases h : (sideS s.piv z).val <;> simp [legEventS, h]

/-- "The length of the points in each of the two is at most `800 D` at the build", as that of all points. -/
theorem legs_length {n : ℕ} {l r : ℤ} {X : Grid} (h : Pts n l r X) : let F := frame n l r
    DynLIS.lis ((upper F ps X).map Prod.snd) ≤ DynLIS.lis (X.map Prod.snd) ∧ DynLIS.lis ((lower F ps X).map Prod.snd) ≤ DynLIS.lis (X.map Prod.snd) := by
  intro F
  exact ⟨lis_part h _, (lis_turned F (code_grid (h.sorted.filter _) fun z hz => h.held z (List.mem_filter.1 hz).1)).trans_le (lis_part h _)⟩

end RangeLIS.PaperText.Below
