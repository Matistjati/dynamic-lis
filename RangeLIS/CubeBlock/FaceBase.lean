module

public import RangeLIS.CubeBlock.FaceSteps

/-!
# A strip and its window: the hypotheses of parts 5 and 7, and the readings of the interface

* `Base`: what does not change (the strip, the pivots). `Pts`: the points of the window now.
* `up_ready`, `down_ready`: all hypotheses of `SideGood` that do not mention the points, for the upper and for the turned lower side.
* `front_eq`, `after_eq`: the scores of the interface, for a grid `X` and a threshold that may be outside the frame, as scores of the two
  lists. Points outside the window do not count, since `Covers` puts both ends of the interval into the window.
* `Turn`: one point more or less, for lists that are the points of the same window; `Turn.flip` gives the hypotheses of the updates.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS CubeOuter
open DirectLIS (Grid)

namespace K9

open K3

variable {n : ℕ} {l r : ℤ} {w : Win} {ps : List Point} {X : Grid} {p z : Point}

structure Wide (n : ℕ) (l r : ℤ) : Prop where
  le : l ≤ r
  few : r - l ≤ n

structure Base (n : ℕ) (l r : ℤ) (w : Win) (ps : List Point) : Prop extends Wide n l r where
  stairs : Stairs ps
  len : ps.length ≤ n
  piv : ∀ p ∈ ps, (l < p.1 ∧ p.1 ≤ r) ∧ Fit n p.2 ∧ w.Holds p.2

structure Pts (n : ℕ) (l r : ℤ) (W : Grid) : Prop where
  sorted : Sorted W
  mem : ∀ z ∈ W, (l < z.1 ∧ z.1 ≤ r) ∧ Fit n z.2

theorem held (h1 : l < z.1 ∧ z.1 ≤ r) (h2 : Fit n z.2) : In (frame n l r) z := by
  unfold Fit at h2
  exact ⟨h1.1, by simp only [frame]; omega, by simp only [frame]; omega, by simp only [frame]; omega⟩

theorem Pts.held {W : Grid} (h : Pts n l r W) : ∀ z ∈ W, In (frame n l r) z := fun z hz => K9.held (h.mem z hz).1 (h.mem z hz).2

theorem Base.held (h : Base n l r w ps) : ∀ p ∈ ps, In (frame n l r) p := fun p hp => K9.held (h.piv p hp).1 (h.piv p hp).2.1

theorem Wide.M (h : Wide n l r) : 0 ≤ (frame n l r).M := by have := h.le; simp only [frame]; omega

theorem Wide.zeroX (h : Wide n l r) : 0 ≤ (frame n l r).X := by have := h.M; unfold Frame.X; omega

theorem Wide.zeroY (h : Wide n l r) : 0 ≤ (frame n l r).Y := by
  have := h.M; unfold Frame.Y; simp only [frame] at this ⊢; positivity

theorem Wide.fits (h : Wide n l r) : (frame n l r).X + (frame n l r).Y ≤ (size n : ℕ) := by
  have h1 := h.le; have h2 := h.few
  have h3 : (n : ℤ) ≤ n * n := by exact_mod_cast Nat.le_mul_self n
  simp only [Frame.X, Frame.Y, frame, size]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right h2 (show (0 : ℤ) ≤ 2 * n + 3 by omega)]

/-- One price for everything here: parts 5 and 7 are used at the size `size n`. -/
def unit_bound (R : Price) (a b : ℕ) : {P : Price // ∀ n, a * R.unit (size n) 0 + b * lg n + b ≤ P.unit n 0} := by
  obtain ⟨Q, hQ⟩ := exists_poly R 26 2 6
  obtain ⟨P, hP⟩ : Cheap fun n κ => a * Q.unit n κ + b * lg n + b := by cheap
  refine ⟨P, fun n => (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left a (hQ n (size n) 0 ?_)) _) _).trans (hP n 0)⟩
  unfold size; exact le_of_eq (by ring)

theorem n_le_size (n : ℕ) : n ≤ size n := by unfold size; nlinarith [Nat.le_mul_self n]

/-! ### The two sides, without their points -/

/-- What part 7 asks for. -/
def Ready (n : ℕ) (F : Frame) (V : ℤ → ℤ) (src : List Point) : Prop := IsCut F.X F.Y V ∧ Antichain src ∧ src.length ≤ size n ∧
  ∀ p ∈ src, vertex V (p.2 - p.1) = p ∧ 0 ≤ p.1 ∧ p.1 ≤ F.X ∧ 0 ≤ p.2 ∧ p.2 ≤ F.Y

def backs (F : Frame) (ps : List Point) : List Point := (ps.map fun p => F.back (F.pivot p)).reverse

theorem up_ready (h : Base n l r w ps) : Ready n (frame n l r) (cutV (frame n l r) (ps.map (frame n l r).pivot)) (ps.map (frame n l r).pivot) := by
  have anti := code_anti h.stairs h.held
  refine ⟨cutV_cut h.zeroX h.zeroY, anti, ?_, fun q hq => ?_⟩
  · rw [List.length_map]; exact h.len.trans (n_le_size n)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    obtain ⟨b1, b2, b3, b4⟩ := (h.held p hp).pivot_box
    have b : 0 ≤ ((frame n l r).pivot p).1 ∧ ((frame n l r).pivot p).1 ≤ (frame n l r).X ∧ 0 ≤ ((frame n l r).pivot p).2 ∧
      ((frame n l r).pivot p).2 ≤ (frame n l r).Y := ⟨by unfold Frame.pivot; omega, b2, by unfold Frame.pivot; omega, b4⟩
    exact ⟨vertex_cutV anti hq b, b⟩

theorem down_ready (h : Base n l r w ps) : Ready n (frame n l r) (cutT (frame n l r) (ps.map (frame n l r).pivot)) (backs (frame n l r) ps) := by
  obtain ⟨_, anti, len, vert⟩ := up_ready h
  refine ⟨cutT_cut h.zeroX h.zeroY, ?_, ?_, fun q hq => ?_⟩
  · refine List.pairwise_reverse.2 (List.pairwise_map.2 ((List.pairwise_map.1 anti).imp fun h => ?_))
    simp only [Frame.back]; omega
  · simpa [backs] using len
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hq)
    obtain ⟨v, b⟩ := vert _ (List.mem_map_of_mem hp)
    exact ⟨vertex_cutT v, by simp only [Frame.back]; omega⟩

/-! ### Scores of the interface -/

theorem mem_pts : z ∈ w.pts X l r ↔ z ∈ X ∧ (l < z.1 ∧ z.1 ≤ r) ∧ w.Holds z.2 := by simp [Win.pts]

theorem pts_of (hs : Sorted X) (h : ∀ z ∈ w.pts X l r, Fit n z.2) : Pts n l r (w.pts X l r) :=
  ⟨hs.filter _, fun z hz => ⟨(mem_pts.1 hz).2.1, h z hz⟩⟩

theorem front_eq (b : Base n l r w ps) (h : Pts n l r (w.pts X l r)) (hp : p ∈ ps) {i : ℤ} (hi : i ≤ p.2) (hc : w.Covers i p.2) : let F := frame n l r
    score X (l, i) p = score (lower F ps (w.pts X l r)) (F.back (F.pivot p)) (F.X, F.Y - F.key (F.clamp i)) := by
  intro F
  obtain ⟨h1, h2, _⟩ := b.piv p hp
  rw [score_lower h.sorted h.held b.stairs hp (b.held p hp)]
  trans score (w.pts X l r) (l, i) p
  · refine (score_filter fun z _ hz => ?_).symm
    simp only [WaveLIS.interior, decide_eq_true_eq] at hz
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hz.1, hz.2.2.1.trans h1.2⟩, fun a ha => (hc.1 a ha).trans_lt hz.2.1, fun a ha => hz.2.2.2.trans (hc.2 a ha)⟩
  · refine score_congr fun z hz => ?_
    have := (h.mem z hz).2
    simp only [WaveLIS.interior, decide_eq_decide, F, frame, Frame.clamp]
    unfold Fit at this h2; omega

theorem after_eq (b : Base n l r w ps) (h : Pts n l r (w.pts X l r)) (hp : p ∈ ps) {j : ℤ} (hc : w.Covers p.2 j) : let F := frame n l r
    score X p (r, j) = score (upper F ps (w.pts X l r)) (F.pivot p) (F.X, F.key (F.clamp j)) := by
  intro F
  obtain ⟨h1, h2, _⟩ := b.piv p hp
  rw [score_upper h.sorted h.held hp (b.held p hp)]
  trans score (w.pts X l r) p (r, j)
  · refine (score_filter fun z _ hz => ?_).symm
    simp only [WaveLIS.interior, decide_eq_true_eq] at hz
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h1.1.trans hz.1, hz.2.2.1⟩, fun a ha => (hc.1 a ha).trans_lt hz.2.1, fun a ha => hz.2.2.2.trans (hc.2 a ha)⟩
  · refine score_congr fun z hz => ?_
    have := (h.mem z hz).2
    simp only [WaveLIS.interior, decide_eq_decide, F, frame, Frame.clamp]
    unfold Fit at this h2; omega

theorem whole_eq (h : Pts n l r (w.pts X l r)) {i j : ℤ} (hc : w.Covers i j) : let F := frame n l r
    score X (l, i) (r, j) = score ((w.pts X l r).map F.point) (0, F.key (F.clamp i)) (F.X, F.key (F.clamp j)) := by
  intro F
  refine Eq.trans ?_ (score_values h.sorted h.held (F.clamp i) (F.clamp j)).symm
  trans score (w.pts X l r) (l, i) (r, j)
  · refine (score_filter fun z _ hz => ?_).symm
    simp only [WaveLIS.interior, decide_eq_true_eq] at hz
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hz.1, hz.2.2.1⟩, fun a ha => (hc.1 a ha).trans_lt hz.2.1, fun a ha => hz.2.2.2.trans (hc.2 a ha)⟩
  · refine score_congr fun z hz => ?_
    have := (h.mem z hz).2
    simp only [WaveLIS.interior, decide_eq_decide, F, frame, Frame.clamp]
    unfold Fit at this; omega

theorem score_self (Z : Grid) (p : Point) : score Z (l, p.2) p = 0 := by
  unfold score
  rw [List.filter_eq_nil_iff.2 fun z _ => by simp only [WaveLIS.interior, decide_eq_true_eq]; omega]; rfl

/-- Coding a part of the points does not make chains longer. -/
theorem lis_part (pts : Pts n l r X) (q : Point → Bool) : lis (((X.filter q).map (frame n l r).point).map Prod.snd) ≤ lis (X.map Prod.snd) := by
  rw [List.map_map]
  refine (lis_le_of_imp ?_).trans (lis_mono (List.filter_sublist.map Prod.snd))
  exact (code_order (pts.sorted.filter q) fun z hz => pts.held z (List.mem_filter.1 hz).1).imp fun h => h.1

/-! ### One point more or less -/

/-- `hi` has the point `z`, and `lo` is `hi` without it. -/
structure Turn (lo hi : Grid) (z : Point) : Prop where
  nodup : hi.Nodup
  mem : z ∈ hi
  eq : lo = hi.erase z

theorem sorted_nodup {Z : Grid} (h : Sorted Z) : Z.Nodup := h.imp fun h e => absurd (congrArg Prod.fst e) (ne_of_lt h)

/-- The hypotheses of an update of parts 5 and 7, and how their contracts name the two grids. -/
theorem Turn.flip {lo hi : Grid} (h : Turn lo hi z) (add : Bool) : let Z := if add then lo else hi; let Z' := if add then hi else lo
    Flip Z Z' z ∧ (if z ∈ Z then Z else Z') = hi ∧ (if z ∈ Z then Z' else Z) = lo := by
  have no : z ∉ lo := h.eq ▸ h.nodup.not_mem_erase
  cases add
  · exact ⟨Or.inr ⟨h.mem, h.eq⟩, by simp [h.mem], by simp [h.mem]⟩
  · exact ⟨Or.inl ⟨no, h.mem, h.eq⟩, by simp [no], by simp [no]⟩

theorem upper_turn {F : Frame} {lo hi : Grid} (h : Turn lo hi z) (hz : High ps z) : Turn (upper F ps lo) (upper F ps hi) (F.point z) :=
  ⟨(h.nodup.filter _).map point_inj, mem_upper.2 ⟨h.mem, hz⟩, h.eq ▸ upper_erase z⟩

theorem upper_same {F : Frame} {lo hi : Grid} (h : Turn lo hi z) (hz : ¬ High ps z) : upper F ps lo = upper F ps hi := by
  rw [h.eq, upper_erase]; exact List.erase_of_not_mem fun m => hz (mem_upper.1 m).2

theorem lower_turn {F : Frame} {lo hi : Grid} (h : Turn lo hi z) (hz : ¬ High ps z) :
    Turn (lower F ps lo) (lower F ps hi) (F.turn (F.point z)) :=
  ⟨List.nodup_reverse.2 (((h.nodup.filter _).map point_inj).map turn_inj), mem_lower.2 ⟨h.mem, hz⟩, h.eq ▸ lower_erase h.nodup z⟩

theorem lower_same {F : Frame} {lo hi : Grid} (h : Turn lo hi z) (hz : High ps z) : lower F ps lo = lower F ps hi := by
  rw [h.eq, lower_erase h.nodup]; exact List.erase_of_not_mem fun m => (mem_lower.1 m).2 hz

/-- An event of the interface, for the points of the window. -/
theorem pts_turn {lo hi : Grid} (g : Grew lo hi z l r) (hz : w.Holds z.2) : Turn (w.pts lo l r) (w.pts hi l r) z :=
  ⟨sorted_nodup (g.sorted.filter _), mem_pts.2 ⟨g.mem, ⟨g.left, g.right⟩, hz⟩, by rw [g.eq]; exact (List.erase_filter ..).symm⟩

/-- Both grids are good if one of them is. -/
theorem pts_both {lo hi : Grid} (g : Grew lo hi z l r) (hf : Fit n z.2) (h : Pts n l r (w.pts lo l r) ∨ Pts n l r (w.pts hi l r)) :
    Pts n l r (w.pts lo l r) ∧ Pts n l r (w.pts hi l r) := by
  have up : Pts n l r (w.pts hi l r) := by
    rcases h with h | h
    · refine pts_of g.sorted fun y hy => ?_
      by_cases e : y = z
      · exact e ▸ hf
      · obtain ⟨m, a⟩ := mem_pts.1 hy
        exact (h.mem y (mem_pts.2 ⟨g.eq ▸ (List.mem_erase_of_ne e).2 m, a⟩)).2
    · exact h
  refine ⟨pts_of (g.eq ▸ g.sorted.sublist List.erase_sublist) fun y hy => ?_, up⟩
  obtain ⟨m, a⟩ := mem_pts.1 hy
  exact (up.mem y (mem_pts.2 ⟨List.mem_of_mem_erase (g.eq ▸ m), a⟩)).2

end K9

end DynLIS.CubeBlock
