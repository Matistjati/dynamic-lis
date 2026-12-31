module

public import RangeLIS.CubeBlock.LegsProg
public import RangeLIS.CubeBlock.CutsRank

/-!
# Reading a cut, and the cut through the sources

* `cutS_reads`: `cutS` reads `above X Y L` in `rc n` steps if positions grow and keys fall along `L` (`Fall`). At the diagonal `s` the bound of a
  point is `max (x − 1) (y − 1 − s)`. Before the search result the second term is the larger one and falls along the list, from there on the
  first one is and it grows; so the least bound is that of one of the two points at the result.
* `low_*`: `above X Y` of the corners between the sources is the lowest cut through them. It lies under every cut `V` through them, by an
  induction along the list: the corner at which `s` lies between two sources is `≤` the vertex of `V`.
* `layer_fall`: points of one rank form such a list.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K8

open WaveLIS CubeOuter RangeLIS Steps K3
open DirectLIS (Grid)

variable {X Y : ℤ} {L : List Point} {n : ℕ}

/-- Positions grow, keys fall. -/
def Fall (L : List Point) : Prop := L.Pairwise fun p q => p.1 ≤ q.1 ∧ q.2 ≤ p.2

/-- The cost of one reading of a cut. -/
def rc (n : ℕ) : ℕ := lg n * 2 + 1

theorem getD_mem (a : Cut) {i : ℕ} (h : i < a.size) : a.getD i (0, 0) ∈ a.toList := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]
  exact Array.getElem_mem_toList h

theorem mem_getD {a : Cut} {z : Point} (h : z ∈ a.toList) : ∃ i < a.size, a.getD i (0, 0) = z := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 h
  have hi' : i < a.size := by simpa using hi
  refine ⟨i, hi', ?_⟩
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some, ← e, Array.getElem_toList]

theorem fall_getD {a : Cut} (h : Fall a.toList) {i j : ℕ} (ij : i ≤ j) (hj : j < a.size) :
    (a.getD i (0, 0)).1 ≤ (a.getD j (0, 0)).1 ∧ (a.getD j (0, 0)).2 ≤ (a.getD i (0, 0)).2 := by
  rcases ij.eq_or_lt with rfl | lt
  · exact ⟨le_rfl, le_rfl⟩
  have hi : i < a.size := lt.trans hj
  have := List.pairwise_iff_getElem.1 h i j (by simpa using hi) (by simpa using hj) lt
  simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hj] using this

theorem cutS_val (a : Cut) (h : Fall a.toList) (s : ℤ) : (cutS X Y a s).val = above X Y a.toList s := by
  rw [K2.above_eq]
  simp only [cutS, val_bind, val_pure]
  set p : ℤ → Steps Bool := fun i => do
    tick
    return decide ((a.getD i.toNat (0, 0)).2 ≤ (a.getD i.toNat (0, 0)).1 + s) with hp
  have pv : ∀ i, (p i).val = true ↔ (a.getD i.toNat (0, 0)).2 ≤ (a.getD i.toNat (0, 0)).1 + s := fun i => by simp [hp]
  have up : Up 0 (a.size - 1) p := fun i j h0 ij hj hi => by
    rw [pv] at hi ⊢
    have := fall_getD h (i := i.toNat) (j := j.toNat) (by omega) (by omega)
    omega
  have it := fun i h1 h2 => first_iff up (i := i) h1 h2
  obtain ⟨r1, r2⟩ := first_range p (lo := 0) (hi := (a.size : ℤ) - 1) (by omega)
  generalize (first 0 (↑a.size - 1) p).val = i at it r1 r2
  congr 1
  apply le_antisymm
  · rcases K2.roof_attained X Y a.toList s with e | ⟨z, m, e⟩
    · rw [e]; split_ifs <;> omega
    · obtain ⟨j, hj, rfl⟩ := mem_getD m
      rw [e]
      have t := it j (by omega) (by omega)
      rw [pv, Int.toNat_natCast] at t
      by_cases ij : i ≤ j
      · have a1 := (fall_getD h (i := i.toNat) (j := j) (by omega) hj).1
        have a2 := t.2 ij
        clear t it
        generalize a.getD j (0, 0) = w at a1 a2 ⊢
        generalize a.getD i.toNat (0, 0) = u at a1 ⊢
        refine le_trans ?_ (le_max_left _ _)
        split_ifs <;> omega
      · have a1 := (fall_getD h (i := j) (j := i.toNat - 1) (by omega) (by omega)).2
        have a2 := mt t.1 ij
        clear t it
        generalize a.getD j (0, 0) = w at a1 a2 ⊢
        generalize a.getD (i.toNat - 1) (0, 0) = u at a1 ⊢
        refine le_trans ?_ (le_max_right _ _)
        split_ifs <;> omega
  · have b := K2.roof_box X Y a.toList s
    have c1 : i < a.size → K2.roof X Y a.toList s ≤ (a.getD i.toNat (0, 0)).1 - 1 := fun hi => by
      have := K2.roof_le X Y s (getD_mem a (i := i.toNat) (by omega))
      have t := (it i r1 (by omega)).2 le_rfl
      rw [pv] at t; omega
    have c2 : 1 ≤ i → K2.roof X Y a.toList s ≤ (a.getD (i.toNat - 1) (0, 0)).2 - 1 - s := fun hi => by
      have := K2.roof_le X Y s (getD_mem a (i := i.toNat - 1) (by omega))
      have t := mt (it (i - 1) (by omega) (by omega)).1 (by omega)
      rw [pv, show (i - 1).toNat = i.toNat - 1 by omega] at t; omega
    split_ifs with h1 h2 h2
    · exact le_min (le_min b (c1 h2)) (c2 h1)
    · exact le_min b (c2 h1)
    · exact le_min b (c1 h2)
    · exact b

theorem cutS_cost (a : Cut) (h : a.size ≤ n + 1) (s : ℤ) : (cutS X Y a s).cost ≤ rc n := by
  simp only [cutS, cost_bind, cost_pure, add_zero]
  exact first_cost_le (κ := 1) (by omega) fun i _ _ => by simp

theorem cutS_reads (a : Cut) (h : Fall a.toList) (hn : a.size ≤ n + 1) : Reads (above X Y a.toList) (cutS X Y a) (rc n) :=
  fun s => ⟨cutS_val a h s, cutS_cost a hn s⟩

/-! ### The lowest cut through the sources -/

/-- The corners between the sources, in their order. -/
def corners : List Point → ℤ → List Point
  | [], y => [(1, y + 1)]
  | p :: ps, y => (p.1 + 1, y + 1) :: corners ps p.2

theorem cornersS_val (ps : List Point) : ∀ (y : ℤ) (acc : List Point), (cornersS ps y acc).val = (corners ps y).reverse ++ acc := by
  induction ps with
  | nil => intro y acc; simp [cornersS, corners]
  | cons p ps ih => intro y acc; simp [cornersS, corners, ih]

theorem cornersS_cost (ps : List Point) : ∀ (y : ℤ) (acc : List Point), (cornersS ps y acc).cost = ps.length + 1 := by
  induction ps with
  | nil => intro y acc; simp [cornersS]
  | cons p ps ih => intro y acc; simp [cornersS, ih]; omega

theorem corners_length (ps : List Point) : ∀ y, (corners ps y).length = ps.length + 1 := by
  induction ps with
  | nil => intro y; rfl
  | cons p ps ih => intro y; simp [corners, ih]

theorem corners_key {ps : List Point} : ∀ {y : ℤ} {z : Point}, z ∈ corners ps y → (∀ p ∈ ps, y ≤ p.2) → Antichain ps → y + 1 ≤ z.2 := by
  induction ps with
  | nil => intro y z h _ _; simp only [corners, List.mem_singleton] at h; subst h; exact le_rfl
  | cons p ps ih =>
    intro y z h hy ha
    rcases List.mem_cons.1 h with rfl | h
    · exact le_rfl
    · have hp := List.pairwise_cons.1 ha
      have := ih h (fun q hq => (hp.1 q hq).2.le) hp.2
      have := hy p (by simp)
      omega

theorem corners_pos {ps : List Point} : ∀ {y : ℤ} {z : Point}, z ∈ corners ps y → z.1 = 1 ∨ ∃ p ∈ ps, z.1 = p.1 + 1 := by
  induction ps with
  | nil => intro y z h; simp only [corners, List.mem_singleton] at h; subst h; simp
  | cons p ps ih =>
    intro y z h
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inr ⟨p, by simp, rfl⟩
    · exact (ih h).imp id fun ⟨q, hq, e⟩ => ⟨q, by simp [hq], e⟩

theorem corners_fall {ps : List Point} : ∀ {y : ℤ}, (∀ p ∈ ps, y ≤ p.2 ∧ 0 ≤ p.1) → Antichain ps → Fall (corners ps y).reverse := by
  unfold Fall
  induction ps with
  | nil => intro y _ _; simp [corners]
  | cons p ps ih =>
    intro y hy ha
    have hp := List.pairwise_cons.1 ha
    rw [List.pairwise_reverse]
    refine List.pairwise_cons.2 ⟨fun z hz => ?_, List.pairwise_reverse.1 (ih (fun q hq => ⟨(hp.1 q hq).2.le, (hy q (by simp [hq])).2⟩) hp.2)⟩
    have h1 := corners_key hz (fun q hq => (hp.1 q hq).2.le) hp.2
    have h2 := hy p (by simp)
    rcases corners_pos hz with e | ⟨q, hq, e⟩
    · dsimp only; omega
    · have := (hp.1 q hq).1
      dsimp only; omega

/-- On every diagonal some corner is at most the vertex of `V`. -/
theorem corners_low {V : ℤ → ℤ} (hV : IsCut X Y V) {s : ℤ} (hs : IsV X Y s) {ps : List Point} : ∀ {y : ℤ}, y ≤ V s + s →
    (∀ p ∈ ps, V (p.2 - p.1) = p.1 ∧ IsV X Y (p.2 - p.1)) → ∃ z ∈ corners ps y, max (z.1 - 1) (z.2 - 1 - s) ≤ V s := by
  have v0 := K2.cut_mono hV hs.1 hs.2 le_rfl
  rw [hV.last] at v0
  induction ps with
  | nil => intro y hy _; exact ⟨_, List.mem_singleton_self _, by dsimp only; omega⟩
  | cons p ps ih =>
    intro y hy hp
    obtain ⟨e, d⟩ := hp p (by simp)
    rcases le_total s (p.2 - p.1) with h | h
    · have := K2.cut_mono hV hs.1 h d.2
      exact ⟨_, List.mem_cons_self .., by dsimp only; omega⟩
    · have := K2.cut_mono hV d.1 h hs.2
      obtain ⟨z, hz, le⟩ := ih (y := p.2) (by omega) fun q hq => hp q (by simp [hq])
      exact ⟨z, List.mem_cons_of_mem _ hz, le⟩

/-- No corner is past a source. -/
theorem corners_free {ps : List Point} : ∀ {y : ℤ} {z p : Point}, z ∈ corners ps y → p ∈ ps → Antichain ps → p.1 ≤ z.1 - 1 ∨ p.2 ≤ z.2 - 1 := by
  induction ps with
  | nil => intro y z p _ h; simp at h
  | cons q ps ih =>
    intro y z p hz hp ha
    have hq := List.pairwise_cons.1 ha
    rcases List.mem_cons.1 hz with rfl | hz <;> rcases List.mem_cons.1 hp with rfl | hp
    · exact Or.inl (by dsimp only; omega)
    · have := (hq.1 p hp).1
      exact Or.inl (by dsimp only; omega)
    · have := corners_key hz (fun r hr => (hq.1 r hr).2.le) hq.2
      exact Or.inr (by omega)
    · exact ih hz hp hq.2

/-- The lowest cut through the sources. -/
def low (X Y : ℤ) (src : List Point) : ℤ → ℤ := above X Y (corners src 0).reverse

theorem low_cut (hX : 0 ≤ X) (hY : 0 ≤ Y) (src : List Point) : IsCut X Y (low X Y src) := K2.above_cut hX hY _

section

variable {V : ℤ → ℤ} {src : List Point}
  (hs : ∀ p ∈ src, vertex V (p.2 - p.1) = p ∧ 0 ≤ p.1 ∧ p.1 ≤ X ∧ 0 ≤ p.2 ∧ p.2 ≤ Y)

include hs

theorem low_under (hV : IsCut X Y V) : Under X Y (low X Y src) V := by
  intro s h
  have v0 := K2.cut_mono hV h.1 h.2 le_rfl
  have v1 := K2.cut_mono hV le_rfl h.1 h.2
  rw [hV.last] at v0
  rw [hV.first] at v1
  obtain ⟨z, hz, le⟩ := corners_low (y := 0) hV h (by omega) fun p hp => by
    obtain ⟨e, a⟩ := hs p hp
    exact ⟨congrArg Prod.fst e, by unfold IsV; omega⟩
  have := K2.roof_le X Y s (List.mem_reverse.2 hz)
  rw [low, K2.above_eq]
  omega

theorem low_past (hV : IsCut X Y V) {z : Point} (hz : 1 ≤ z.1 ∧ z.1 ≤ X ∧ 1 ≤ z.2 ∧ z.2 ≤ Y) (h : Past V z) : Past (low X Y src) z :=
  lt_of_le_of_lt (low_under hs hV _ (by unfold IsV; omega)) h

theorem low_src (hV : IsCut X Y V) (ha : Antichain src) {p : Point} (hp : p ∈ src) : vertex (low X Y src) (p.2 - p.1) = p := by
  obtain ⟨e, a⟩ := hs p hp
  have e' : V (p.2 - p.1) = p.1 := congrArg Prod.fst e
  have h1 := low_under hs hV (p.2 - p.1) (by unfold IsV; omega)
  have h2 : p.1 ≤ low X Y src (p.2 - p.1) := by
    rw [low, K2.above_eq]
    rcases K2.roof_attained X Y (corners src 0).reverse (p.2 - p.1) with r | ⟨z, hz, r⟩
    · omega
    · have := corners_free (List.mem_reverse.1 hz) hp ha
      omega
  have h3 : low X Y src (p.2 - p.1) = p.1 := by omega
  exact Prod.ext h3 (by simp only [vertex, h3]; omega)

theorem low_reads {n : ℕ} (ha : Antichain src) (hn : src.length ≤ n) {a : Cut} (h : a.toList = (corners src 0).reverse) :
    Reads (low X Y src) (cutS X Y a) (rc n) := by
  rw [low, ← h]
  refine cutS_reads a (h ▸ corners_fall (fun p hp => ⟨(hs p hp).2.2.2.1, (hs p hp).2.1⟩) ha) ?_
  rw [← Array.length_toList, h, List.length_reverse, corners_length]; omega

end

/-! ### The points of one rank -/

theorem layer_fall {Z : Grid} (hZ : Sorted Z) (r : ℕ) : Fall (Z.filter fun z => decide (rank Z z = r)) := by
  refine (hZ.filter _).imp_of_mem fun {p q} hp hq lt => ⟨lt.le, ?_⟩
  by_contra h
  have hp := List.mem_filter.1 hp
  have hq := List.mem_filter.1 hq
  have := K2.rank_lt hZ hp.1 (q := q) ⟨lt, by omega⟩
  simp only [decide_eq_true_eq] at hp hq
  omega

theorem length_le_width {Z : Grid} (h : InGrid X Y Z) : (Z.length : ℤ) ≤ max 0 X := by
  have nd : (Z.map Prod.fst).Nodup := (List.pairwise_map.2 h.sorted).imp fun h => ne_of_lt h
  have sub : (Z.map Prod.fst).toFinset ⊆ Finset.Icc 1 X := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    have := h.box z hz
    exact Finset.mem_Icc.2 ⟨this.1, this.2.1⟩
  have := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd, List.length_map, Int.card_Icc] at this
  omega

end DynLIS.CubeBlock.K8
