module

public import RangeLIS.CubeBlock.SnapHalve
public import RangeLIS.CubeBlock.SnapSpots

/-!
# Static scores from an antichain of sources: the links are right

`Net` collects what is used of the sorted list of vertices: every point has the corner just below it as a vertex; and if a source or a
point `t` is below an ordinary vertex `s`, then `t` is not east of the west neighbour of `s`, or there is a vertex on the line of `s`, below `s`,
that is not below `t` (`near`). So a best chain to `s`, which ends in such a `t`, comes from one of the two neighbours.

`worldOf` is the plane as a `World`: a vertex comes with the place `q` of the vertex before it, and `west` is the comparison of the two
neighbours. By `sc_later` it stays true for later sources. `links_inv`: the entries made by `links` fit.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K4

open DynLIS WaveLIS DirectLIS CubeOuter RangeLIS RangeLIS.Steps

structure Net (src : List Point) (Z : Grid) (L : List Spot) : Prop where
  order : InOrder L
  low : ∀ s ∈ L, -1 ≤ s.pos ∧ -1 ≤ s.key
  kinds : ∀ s ∈ L, s.kind = 0 ∨ s.kind = 1 ∨ s.kind = 2
  source : ∀ s ∈ L, s.kind = 2 → ∃ p ∈ src, s.at = dbl p
  head : ∀ s ∈ L, s.kind = 1 → ∃ z ∈ Z, s.at = dbl z ∧ ∃ s' ∈ L, s'.at = (s.pos - 1, s.key - 1)
  west : ∀ s ∈ L, s.kind = 0 → s.west < s.pos ∧ (s.west = -2 ∨ ∃ s' ∈ L, s'.at = (s.west, s.key))
  near : ∀ s ∈ L, s.kind = 0 → ∀ t, (t ∈ src ∨ t ∈ Z) → dbl t ≤ s.at →
    2 * t.1 ≤ s.west ∨ ∃ s' ∈ L, s'.pos = s.pos ∧ 2 * t.2 ≤ s'.key ∧ s'.key < s.key

/-- What the contract promises about the points and the sources. -/
structure Plane (src : List Point) (Z : Grid) : Prop where
  sorted : Sorted Z
  keys : (Z.map Prod.snd).Nodup
  anti : Antichain src
  low : ∀ p ∈ src, 0 ≤ p.1 ∧ 0 ≤ p.2
  apart : ∀ z ∈ Z, ∀ p ∈ src, z.1 ≠ p.1 ∧ z.2 ≠ p.2

/-- The key of the south neighbour (`-2`: none). -/
def southKey (v : Point × Spot) : ℤ := if v.1.1 = v.2.pos then v.1.2 else -2

/-- Source number `i`. -/
def srcAt (src : List Point) (i : ℕ) : Point := src.getD i (0, 0)

theorem srcAt_eq {src : List Point} {i : ℕ} {p : Point} (h : src[i]? = some p) : srcAt src i = p := by
  simp [srcAt, List.getD_eq_getElem?_getD, h]

theorem srcAt_mem {src : List Point} {i : ℕ} (h : i < src.length) : srcAt src i ∈ src := by
  rw [srcAt_eq (List.getElem?_eq_getElem h)]; exact List.getElem_mem h

theorem srcAt_lt {src : List Point} (ha : Antichain src) {i j : ℕ} (h : i < j) (hj : j < src.length) :
    (srcAt src j).1 < (srcAt src i).1 ∧ (srcAt src i).2 < (srcAt src j).2 := by
  rw [srcAt_eq (List.getElem?_eq_getElem hj), srcAt_eq (List.getElem?_eq_getElem (h.trans hj))]
  exact List.pairwise_iff_getElem.1 ha i j _ hj h

/-- Is the west neighbour at least as good for the source `p`? The first three conditions hold for all vertices that occur. -/
def isWest (Z : Grid) (p : Point) (v : Point × Spot) : Bool :=
  decide ((v.2.kind = 0 ∧ v.2.west < v.2.pos ∧ southKey v ≤ v.2.key) ∧ 2 * p.1 ≤ v.2.west ∧
    (southKey v < 2 * p.2 ∨ sc Z p (v.2.pos, southKey v) ≤ sc Z p (v.2.west, v.2.key)))

def worldOf {src : List Point} {Z : Grid} (H : Plane src Z) : World (Point × Spot) where
  k := src.length
  src i := dbl (srcAt src i)
  ok i v := dbl (srcAt src i) ≤ v.2.at
  F i v := sc Z (srcAt src i) v.2.at
  west i v := isWest Z (srcAt src i) v
  mono i j v hij hj h := by
    rcases hij.eq_or_lt with rfl | hij
    · exact h
    obtain ⟨a1, a2⟩ := srcAt_lt H.anti hij hj
    simp only [isWest, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨h0, h1, h2⟩, h3, h4⟩ := h
    refine ⟨⟨h0, h1, h2⟩, by omega, ?_⟩
    by_cases h5 : southKey v < 2 * (srcAt src j).2
    · exact .inl h5
    · refine .inr (sc_later H.sorted (p := srcAt src i) ⟨a1.le, a2.le⟩ ⟨h1.le, h2⟩ ?_ ?_ (h4.resolve_left (by omega)))
      · exact ⟨h3, show 2 * (srcAt src i).2 ≤ v.2.key by omega⟩
      · exact ⟨show 2 * (srcAt src j).1 ≤ v.2.pos by omega, show 2 * (srcAt src j).2 ≤ southKey v by omega⟩

/-- The vertices, each with the place of the one before it. -/
def trail : Point → List Spot → List (Point × Spot)
  | _, [] => []
  | q, s :: ss => (q, s) :: trail s.at ss

theorem trail_snd : ∀ (l : List Spot) (q : Point), (trail q l).map Prod.snd = l
  | [], _ => rfl
  | s :: l, q => by simp [trail, trail_snd l]

theorem get_of_snd {dn : List (Point × Spot)} {t : ℕ} {s : Spot} (h : (dn.map Prod.snd)[t]? = some s) : ∃ q, dn[t]? = some (q, s) := by
  rw [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨⟨q, s'⟩, h1, rfl⟩ := h
  exact ⟨q, h1⟩

/-- `q` is the place of the last vertex of `pre`. -/
def Prev (pre : List Spot) (q : Point) : Prop := (pre = [] ∧ q = (-2, -2)) ∨ ∃ pre' s, pre = pre' ++ [s] ∧ q = s.at

section
variable {src : List Point} {Z : Grid} {L pre ss : List Spot} {s : Spot} {q : Point} {dn : List (Point × Spot)} {i : ℕ}

theorem south_get (N : Net src Z L) (hL : L = pre ++ s :: ss) (hq : Prev pre q) (h : q.1 = s.pos) :
    ∃ s', pre[pre.length - 1]? = some s' ∧ s'.at = (s.pos, q.2) ∧ q.2 < s.key := by
  rcases hq with ⟨rfl, rfl⟩ | ⟨pre', s', rfl, rfl⟩
  · have := N.low s (by simp [hL]); simp only at h; omega
  · refine ⟨s', by simp, Prod.ext h rfl, ?_⟩
    have := (List.pairwise_append.1 (hL ▸ N.order : InOrder _)).2.2 s' (by simp) s (by simp)
    simp only [Lt2, Spot.at] at this h ⊢; omega

theorem south_max (N : Net src Z L) (hL : L = pre ++ s :: ss) (hq : Prev pre q) {s' : Spot} (hs : s' ∈ L) (h1 : s'.pos = s.pos)
    (h2 : s'.key < s.key) : q.1 = s.pos ∧ s'.key ≤ q.2 := by
  have ho : InOrder (pre ++ s :: ss) := hL ▸ N.order
  obtain ⟨o1, o2, o3⟩ := List.pairwise_append.1 ho
  have hm : s' ∈ pre := by
    rcases List.mem_append.1 (hL ▸ hs) with h | h
    · exact h
    · rcases List.mem_cons.1 h with rfl | h
      · omega
      · have := (List.pairwise_cons.1 o2).1 s' h
        simp only [Lt2, Spot.at] at this; omega
  rcases hq with ⟨rfl, rfl⟩ | ⟨pre', l, rfl, rfl⟩
  · simp at hm
  · have a := o3 l (by simp) s (by simp)
    simp only [Lt2, Spot.at] at a ⊢
    rcases List.mem_append.1 hm with h | h
    · have b := (List.pairwise_append.1 o1).2.2 s' h l (by simp)
      simp only [Lt2, Spot.at] at b; omega
    · rw [List.mem_singleton.1 h] at h1 ⊢; omega

/-- The search finds the number of an earlier vertex. -/
theorem lookup (N : Net src Z L) (hL : L = pre ++ s :: ss) (hd : dn.map Prod.snd = pre) {s' : Spot} (hs : s' ∈ L) {x y : ℤ} (e : s'.at = (x, y))
    (h : Lt2 (x, y) s.at) : ∃ q, dn[(find L.toArray x y).val - 1]? = some (q, s') := by
  have h1 := find_at N.order hs e
  have h2 : L[pre.length]? = some s := by simp [hL]
  have h3 := (N.order.lt_iff h1 h2).2 (e ▸ h)
  generalize (find L.toArray x y).val - 1 = t at *
  rw [hL, List.getElem?_append_left h3, ← hd] at h1
  exact get_of_snd h1

/-- A best chain to an ordinary vertex comes from one of the two neighbours. -/
theorem from_two (H : Plane src Z) (N : Net src Z L) (hL : L = pre ++ s :: ss) (hq : Prev pre q) (h0 : s.kind = 0) (hi : i < src.length)
    (ho : dbl (srcAt src i) ≤ s.at) :
    (2 * (srcAt src i).1 ≤ s.west ∧ sc Z (srcAt src i) s.at ≤ sc Z (srcAt src i) (s.west, s.key)) ∨
      (q.1 = s.pos ∧ 2 * (srcAt src i).2 ≤ q.2 ∧ sc Z (srcAt src i) s.at ≤ sc Z (srcAt src i) (s.pos, q.2)) := by
  have hs : s ∈ L := by simp [hL]
  obtain ⟨t, t1, t2, t3, t4⟩ := score_last H.sorted (dbl_le.1 ho)
  have t5 := dbl_le.2 t3
  have t2a : (srcAt src i).1 ≤ t.1 := t2.1
  have t2b : (srcAt src i).2 ≤ t.2 := t2.2
  have t5a : 2 * t.1 ≤ s.pos := t5.1
  have t5b : 2 * t.2 ≤ s.key := t5.2
  have ht : t ∈ src ∨ t ∈ Z := t1.imp (fun h => by rw [h]; exact srcAt_mem hi) id
  rcases N.near s hs h0 t ht t5 with h | ⟨s', s1, s2, s3, s4⟩
  · refine .inl ⟨by omega, ?_⟩
    rw [sc, ← t4]
    exact score_mono H.sorted t2 (dbl_le.1 (⟨h, t5b⟩ : dbl t ≤ (s.west, s.key)))
  · obtain ⟨m1, m2⟩ := south_max N hL hq s1 s2 s4
    refine .inr ⟨m1, by omega, ?_⟩
    rw [sc, ← t4]
    exact score_mono H.sorted t2 (dbl_le.1 (⟨t5a, s3.trans m2⟩ : dbl t ≤ (s.pos, q.2)))

theorem fit_plain (H : Plane src Z) (N : Net src Z L) (hL : L = pre ++ s :: ss) (hd : dn.map Prod.snd = pre) (hq : Prev pre q) (h0 : s.kind = 0) :
    Fit (worldOf H) 0 src.length dn (q, s)
      ⟨s.west, southKey (q, s), (some ((find L.toArray s.west s.key).val - 1), 0), (some (pre.length - 1), 0)⟩ := by
  have hs : s ∈ L := by simp [hL]
  obtain ⟨w1, w2⟩ := N.west s hs h0
  have hsk : southKey (q, s) ≤ s.key := by
    unfold southKey; split_ifs with h
    · exact (south_get N hL hq h).choose_spec.2.2.le
    · have := N.low s hs; omega
  have wf : s.kind = 0 ∧ s.west < s.pos ∧ southKey (q, s) ≤ s.key := ⟨h0, w1, hsk⟩
  have low : ∀ i < src.length, 0 ≤ (srcAt src i).1 ∧ 0 ≤ (srcAt src i).2 := fun i hi => H.low _ (srcAt_mem hi)
  have viaW : ∀ i < src.length, 2 * (srcAt src i).1 ≤ s.west → 2 * (srcAt src i).2 ≤ s.key →
      Means (worldOf H) dn (some ((find L.toArray s.west s.key).val - 1), 0) i (sc Z (srcAt src i) (s.west, s.key)) := by
    intro i hi h1 h2
    obtain ⟨s', s1, s2⟩ := w2.resolve_left (by have := low i hi; omega)
    obtain ⟨q', hq'⟩ := lookup N hL hd s1 s2 (.inl w1)
    exact ⟨_, hq', show dbl _ ≤ s'.at from s2 ▸ ⟨h1, h2⟩, by change sc Z _ s'.at + 0 = _; rw [s2, add_zero]⟩
  have viaD : ∀ i < src.length, 2 * (srcAt src i).1 ≤ s.pos → 2 * (srcAt src i).2 ≤ southKey (q, s) →
      Means (worldOf H) dn (some (pre.length - 1), 0) i (sc Z (srcAt src i) (s.pos, southKey (q, s))) := by
    intro i hi h1 h2
    have hq1 : q.1 = s.pos := by
      by_contra hne
      have := low i hi
      simp only [southKey, hne, ↓reduceIte] at h2; omega
    have hk : southKey (q, s) = q.2 := by simp [southKey, hq1]
    obtain ⟨s', s1, s2, -⟩ := south_get N hL hq hq1
    rw [← hd] at s1
    obtain ⟨q', hq'⟩ := get_of_snd s1
    rw [hk] at h2 ⊢
    rw [hd] at hq'
    exact ⟨_, hq', show dbl _ ≤ s'.at from s2 ▸ ⟨h1, h2⟩, by change sc Z _ s'.at + 0 = _; rw [s2, add_zero]⟩
  constructor
  · intro i _ hi h
    change isWest Z _ _ = false
    simp only [isWest, decide_eq_false_iff_not]
    exact fun h' => absurd h'.2.1 (not_le.2 h)
  · intro i _ hi h1 h2
    change isWest Z _ _ = true
    simp only [isWest, decide_eq_true_eq]
    exact ⟨wf, h1, .inl h2⟩
  · intro i _ hi h1 h2
    change 2 * (srcAt src i).1 ≤ s.west at h1
    change 2 * (srcAt src i).2 ≤ southKey (q, s) at h2
    refine ⟨_, _, viaW i hi h1 (by omega), viaD i hi (by omega) h2, ?_⟩
    change isWest Z _ _ = true ↔ _
    simp only [isWest, decide_eq_true_eq]
    exact ⟨fun h => h.2.2.resolve_left (by omega), fun h => ⟨wf, h1, .inr h⟩⟩
  · intro i _ hi ho hw
    change dbl (srcAt src i) ≤ s.at at ho
    change isWest Z _ _ = true at hw
    change Means _ _ _ _ (sc Z _ s.at)
    simp only [isWest, decide_eq_true_eq] at hw
    obtain ⟨-, h1, h2⟩ := hw
    have h3 : 2 * (srcAt src i).2 ≤ s.key := ho.2
    have le := sc_mono H.sorted (p := srcAt src i) (u := (s.west, s.key)) (v := s.at) ⟨h1, h3⟩ ⟨w1.le, le_rfl⟩
    have e : sc Z (srcAt src i) s.at = sc Z (srcAt src i) (s.west, s.key) := by
      rcases from_two H N hL hq h0 hi ho with ⟨-, h⟩ | ⟨a, b, h⟩
      · omega
      · have hk : southKey (q, s) = q.2 := by simp [southKey, a]
        rw [hk] at h2
        have := h2.resolve_left (by omega)
        omega
    rw [e]; exact viaW i hi h1 h3
  · intro i _ hi ho hw
    change dbl (srcAt src i) ≤ s.at at ho
    change isWest Z _ _ = false at hw
    change Means _ _ _ _ (sc Z _ s.at)
    simp only [isWest, decide_eq_false_iff_not] at hw
    have h1 : 2 * (srcAt src i).1 ≤ s.pos := ho.1
    have h3 : 2 * (srcAt src i).2 ≤ s.key := ho.2
    have key : 2 * (srcAt src i).2 ≤ southKey (q, s) ∧ sc Z (srcAt src i) s.at ≤ sc Z (srcAt src i) (s.pos, southKey (q, s)) := by
      rcases from_two H N hL hq h0 hi ho with ⟨a, h⟩ | ⟨a, b, h⟩
      · have n : ¬ (southKey (q, s) < 2 * (srcAt src i).2 ∨ _) := fun h' => hw ⟨wf, a, h'⟩
        rw [not_or] at n
        exact ⟨not_lt.1 n.1, by have := n.2; omega⟩
      · have hk : southKey (q, s) = q.2 := by simp [southKey, a]
        rw [hk]; exact ⟨b, h⟩
    have le := sc_mono H.sorted (p := srcAt src i) (u := (s.pos, southKey (q, s))) (v := s.at) ⟨h1, key.1⟩ ⟨le_rfl, hsk⟩
    rw [le_antisymm key.2 le]; exact viaD i hi h1 key.1

end

end DynLIS.CubeBlock.K4
