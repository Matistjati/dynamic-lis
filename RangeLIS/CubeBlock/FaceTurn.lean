module

public import RangeLIS.CubeBlock.FaceCode
public import RangeLIS.CubeBlock.FaceDefs
public import RangeLIS.CubeBlock.CutsRank

/-!
# The two sides of a layer: the cut through the pivots, turning, and which points a pivot sees

* `cutV`: the highest cut through the coded pivots. A point is past it exactly if it is above and to the right of some pivot (`High`, `past_cutV`).
* `score_turn`: turning points by `z ↦ (X + 1 - x, Y + 1 - y)` and corners by `u ↦ (X - x, Y - y)` exchanges the two corners of a rectangle and
  keeps its points: `u.1 < z.1` becomes `X + 1 - z.1 ≤ X - u.1`.
* `upper`, `lower`: the points on each side as part 7 gets them. A pivot sees only upper points after it (`score_upper`) and only lower
  points before it (`score_lower`), and one new point changes one of the two lists by one point.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS CubeOuter
open DirectLIS (Grid)

namespace K9

/-! ### Scores that agree -/

theorem score_congr {Z : Grid} {u v u' v' : Point} (h : ∀ z ∈ Z, WaveLIS.interior u v z = WaveLIS.interior u' v' z) :
    score Z u v = score Z u' v' := by
  unfold score; rw [List.filter_congr h]

theorem score_filter {Z : Grid} {u v : Point} {q : Point → Bool} (h : ∀ z ∈ Z, WaveLIS.interior u v z = true → q z = true) :
    score (Z.filter q) u v = score Z u v := by
  unfold score
  rw [List.filter_filter]
  congr 3
  refine List.filter_congr fun z hz => ?_
  have := h z hz
  cases hi : WaveLIS.interior u v z <;> simp_all

theorem score_turn_le {X Y : ℤ} {Z Z' : Grid} (hZ : Sorted Z) (hZ' : Sorted Z') (h : ∀ z ∈ Z, (X + 1 - z.1, Y + 1 - z.2) ∈ Z') (u v : Point) :
    score Z u v ≤ score Z' (X - v.1, Y - v.2) (X - u.1, Y - u.2) := by
  obtain ⟨C, hC, e⟩ := realize hZ u v
  have := fits_le (C := (C.map fun z => (X + 1 - z.1, Y + 1 - z.2)).reverse) (p := (X - v.1, Y - v.2)) (q := (X - u.1, Y - u.2)) hZ' ⟨?_, ?_⟩
  · rwa [e, ← List.length_map (f := fun z : Point => (X + 1 - z.1, Y + 1 - z.2)), ← List.length_reverse]
  · refine List.pairwise_reverse.2 (List.pairwise_map.2 (hC.1.imp fun d => ?_))
    obtain ⟨d1, d2⟩ := d; constructor <;> dsimp only <;> omega
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hy)
    obtain ⟨m, ⟨a1, a2⟩, b1, b2⟩ := hC.2 z hz
    refine ⟨h z m, ⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> omega

variable (F : Frame)

/-- The points in the opposite order, turned. -/
def turned (Z : Grid) : Grid := (Z.map F.turn).reverse

variable {F}

theorem turn_inj : Function.Injective F.turn := fun a b h => by
  simp only [Frame.turn, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)

theorem point_inj : Function.Injective F.point := codePoint_inj

theorem turned_sorted {Z : Grid} (h : Sorted Z) : Sorted (turned F Z) :=
  List.pairwise_reverse.2 (List.pairwise_map.2 (h.imp fun h => by simp only [Frame.turn]; omega))

theorem turned_grid {Z : Grid} (h : InGrid F.X F.Y Z) : InGrid F.X F.Y (turned F Z) := by
  refine ⟨turned_sorted h.sorted, ?_, fun y hy => ?_⟩
  · unfold turned
    rw [List.map_reverse, List.nodup_reverse, List.map_map]
    refine List.pairwise_map.2 ((List.pairwise_map.1 h.keys).imp fun h => ?_)
    simp only [Function.comp, Frame.turn, ne_eq]; omega
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hy)
    have := h.box z hz
    simp only [Frame.turn]; omega

theorem score_turn {Z : Grid} (h : Sorted Z) (u v : Point) : score (turned F Z) (F.back v) (F.back u) = score Z u v := by
  refine le_antisymm ?_ (score_turn_le h (turned_sorted h) (fun z hz => List.mem_reverse.2 (List.mem_map_of_mem hz)) u v)
  have sub : ∀ y ∈ turned F Z, (F.X + 1 - y.1, F.Y + 1 - y.2) ∈ Z := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hy)
    simpa only [Frame.turn, sub_sub_cancel] using hz
  simpa only [Frame.back, sub_sub_cancel] using score_turn_le (turned_sorted h) h sub (F.back v) (F.back u)

theorem turned_erase {Z : Grid} (h : Z.Nodup) (z : Point) : turned F (Z.erase z) = (turned F Z).erase (F.turn z) := by
  unfold turned
  have nd : (Z.map F.turn).Nodup := h.map turn_inj
  rw [List.map_erase turn_inj, nd.erase_eq_filter, (List.nodup_reverse.2 nd).erase_eq_filter, List.filter_reverse]

/-! ### The cut through the pivots -/

variable (F)

def cutV (src : List Point) : ℤ → ℤ := above F.X F.Y (src.map fun p => (p.1 + 1, p.2 + 1))

def cutT (src : List Point) (s : ℤ) : ℤ := F.X - cutV F src (F.Y - F.X - s)

variable {F}
variable {src : List Point} {p z : Point}

theorem cutV_cut (hX : 0 ≤ F.X) (hY : 0 ≤ F.Y) : IsCut F.X F.Y (cutV F src) := K2.above_cut hX hY _

theorem cutT_cut (hX : 0 ≤ F.X) (hY : 0 ≤ F.Y) : IsCut F.X F.Y (cutT F src) := by
  have h := cutV_cut (src := src) hX hY
  refine ⟨?_, ?_, fun s h1 h2 => ?_⟩
  · have := h.last; unfold cutT; rw [show F.Y - F.X - -F.X = F.Y by ring, this]; omega
  · have := h.first; unfold cutT; rw [show F.Y - F.X - F.Y = -F.X by ring, this]; omega
  · have := h.step (F.Y - F.X - (s + 1)) (by omega) (by omega)
    unfold cutT
    rw [show F.Y - F.X - s = F.Y - F.X - (s + 1) + 1 by ring]; omega

theorem past_cutV (hz : 1 ≤ z.1 ∧ z.1 ≤ F.X ∧ 1 ≤ z.2 ∧ z.2 ≤ F.Y) : Past (cutV F src) z ↔ ∃ p ∈ src, p.1 < z.1 ∧ p.2 < z.2 := by
  unfold cutV
  rw [K2.past_above hz]
  simp only [List.mem_map, exists_exists_and_eq_and, Prod.le_def, Int.add_one_le_iff]

theorem past_turn : Past (cutT F src) (F.turn z) ↔ ¬ Past (cutV F src) z := by
  unfold Past cutT Frame.turn
  dsimp only
  rw [show F.Y - F.X - (F.Y + 1 - z.2 - (F.X + 1 - z.1)) = z.2 - z.1 by ring]; omega

/-- The pivots are vertices of the cut. -/
theorem vertex_cutV (anti : Antichain src) (hp : p ∈ src) (box : 0 ≤ p.1 ∧ p.1 ≤ F.X ∧ 0 ≤ p.2 ∧ p.2 ≤ F.Y) :
    vertex (cutV F src) (p.2 - p.1) = p := by
  have key : cutV F src (p.2 - p.1) = p.1 := by
    unfold cutV
    rw [K2.above_eq]
    have a := K2.roof_le F.X F.Y (p.2 - p.1) (List.mem_map_of_mem (f := fun p : Point => (p.1 + 1, p.2 + 1)) hp)
    dsimp only at a
    rcases K2.roof_attained F.X F.Y (src.map fun p => (p.1 + 1, p.2 + 1)) (p.2 - p.1) with e | ⟨y, hy, e⟩
    · omega
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
      dsimp only at e
      rcases pairwise_total anti hp hq with rfl | h | h <;> omega
  unfold vertex
  rw [key]; exact Prod.ext rfl (by dsimp only; ring)

theorem vertex_cutT (h : vertex (cutV F src) (p.2 - p.1) = p) : vertex (cutT F src) ((F.back p).2 - (F.back p).1) = F.back p := by
  have e : cutV F src (p.2 - p.1) = p.1 := congrArg Prod.fst h
  unfold vertex cutT Frame.back
  dsimp only
  rw [show F.Y - F.X - (F.Y - p.2 - (F.X - p.1)) = p.2 - p.1 by ring, e]
  exact Prod.ext rfl (by dsimp only; ring)

/-! ### The two lists of points -/

/-- The point is above and to the right of some pivot. -/
def High (ps : List Point) (z : Point) : Prop := ∃ p ∈ ps, p.1 < z.1 ∧ p.2 < z.2

instance (ps : List Point) (z : Point) : Decidable (High ps z) := inferInstanceAs (Decidable (∃ p ∈ ps, _))

variable (F) in
def upper (ps W : List Point) : Grid := (W.filter fun z => decide (High ps z)).map F.point

variable (F) in
def lower (ps W : List Point) : Grid := turned F ((W.filter fun z => !decide (High ps z)).map F.point)

variable {ps W : List Point}

abbrev In (F : Frame) : Point → Prop := Held F.M F.U F.l

theorem upper_grid (hs : Sorted W) (hW : ∀ z ∈ W, In F z) : InGrid F.X F.Y (upper F ps W) :=
  code_grid (hs.filter _) fun z hz => hW z (List.mem_filter.1 hz).1

theorem lower_grid (hs : Sorted W) (hW : ∀ z ∈ W, In F z) : InGrid F.X F.Y (lower F ps W) :=
  turned_grid (code_grid (hs.filter _) fun z hz => hW z (List.mem_filter.1 hz).1)

/-- Coding keeps the side of a point. -/
theorem past_point (hz : In F z) (hp : ∀ p ∈ ps, In F p) : Past (cutV F (ps.map F.pivot)) (F.point z) ↔ High ps z := by
  rw [past_cutV (z := F.point z) hz.box]
  simp only [List.mem_map, exists_exists_and_eq_and, High]
  refine exists_congr fun p => and_congr_right fun m => ?_
  have h := hz.pivot_lt (hp p m)
  have e : (F.point z).1 = 2 * (z.1 - F.l) := rfl
  have e' : (F.pivot p).1 = 2 * (p.1 - F.l) := rfl
  exact and_congr (by omega) h

theorem score_upper (hs : Sorted W) (hW : ∀ z ∈ W, In F z) (hp : p ∈ ps) (hp' : In F p) (j : ℤ) :
    score (upper F ps W) (F.pivot p) (F.X, F.key j) = score W p (F.l + F.M, j) := by
  refine (score_after (hs.filter _) (fun z hz => hW z (List.mem_filter.1 hz).1) hp' j).trans (score_filter fun z _ h => ?_)
  simp only [WaveLIS.interior, decide_eq_true_eq] at h ⊢
  exact ⟨p, hp, h.1, h.2.1⟩

theorem score_lower (hs : Sorted W) (hW : ∀ z ∈ W, In F z) (anti : Stairs ps) (hp : p ∈ ps) (hp' : In F p) (i : ℤ) :
    score (lower F ps W) (F.back (F.pivot p)) (F.X, F.Y - F.key i) = score W (F.l, i) p := by
  have g := code_grid (hs.filter fun z => !decide (High ps z)) fun z hz => hW z (List.mem_filter.1 hz).1
  have e : (F.X, F.Y - F.key i) = F.back (0, F.key i) := by simp [Frame.back]
  rw [e]
  refine (score_turn g.sorted _ _).trans ((score_below (hs.filter _) (fun z hz => hW z (List.mem_filter.1 hz).1) hp' i).trans
    (score_filter fun z _ h => ?_))
  simp only [WaveLIS.interior, decide_eq_true_eq] at h
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  rintro ⟨q, hq, h1, h2⟩
  rcases pairwise_total anti hp hq with rfl | h | h <;> omega

theorem upper_erase (z : Point) : upper F ps (W.erase z) = (upper F ps W).erase (F.point z) := by
  unfold upper
  rw [← List.erase_filter]; exact List.map_erase point_inj _

theorem lower_erase (h : W.Nodup) (z : Point) : lower F ps (W.erase z) = (lower F ps W).erase (F.turn (F.point z)) := by
  unfold lower
  rw [← turned_erase ((h.filter _).map point_inj), ← List.erase_filter]; congr 1; exact List.map_erase point_inj _

theorem mem_upper : F.point z ∈ upper F ps W ↔ z ∈ W ∧ High ps z := by
  unfold upper
  rw [List.mem_map_of_injective point_inj, List.mem_filter, decide_eq_true_eq]

theorem mem_lower : F.turn (F.point z) ∈ lower F ps W ↔ z ∈ W ∧ ¬ High ps z := by
  unfold lower turned
  rw [List.mem_reverse, List.mem_map_of_injective turn_inj, List.mem_map_of_injective point_inj, List.mem_filter, Bool.not_eq_true',
    decide_eq_false_iff_not]

end K9

end DynLIS.CubeBlock
