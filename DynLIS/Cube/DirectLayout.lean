module

public import DynLIS.Cube.DirectGreedy

/-!
# Fixed layer coordinates with a changing threshold universe

The greedy cuts are computed on the old keys alone. An exterior
endpoint can be extended to cover an arbitrarily distant new key.
Changing either exterior endpoint preserves all frozen ranks, size
tests and retained pivot vertices.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectLIS.Fixed

open WaveLIS Shared

variable {Y X : Grid} {T M : ℕ} {a b l r i j lo hi : ℤ}

def clip (Y : Grid) (i : ℤ) := max (bottom Y) (min (top Y) i)

def widenL (Y : Grid) (lo a : ℤ) := if a ≤ bottom Y then min lo a else a
def widenR (Y : Grid) (hi b : ℤ) := if top Y ≤ b then max hi b else b

theorem clip_order {z : Point} (m : z ∈ Y) (i : ℤ) :
    (clip Y i < z.2 ↔ i < z.2) ∧ (z.2 ≤ clip Y i ↔ z.2 ≤ i) := by
  obtain ⟨left,right⟩ := label_span m
  unfold clip
  omega

theorem clip_score (Y : Grid) (l r i j : ℤ) :
    slice Y l r (clip Y i) (clip Y j) = slice Y l r i j := by
  have h : Y.filter (WaveLIS.interior (l,clip Y i) (r,clip Y j)) =
      Y.filter (WaveLIS.interior (l,i) (r,j)) := by
    apply List.filter_congr
    intro z m
    simp [WaveLIS.interior,(clip_order m i).1,(clip_order m j).2]
  unfold slice height score
  rw [h]

theorem wider (a_le : a ≤ clip Y i) (b_ge : clip Y j ≤ b) (x : lo ≤ i) (y : j ≤ hi) :
    widenL Y lo a ≤ i ∧ j ≤ widenR Y hi b := by
  unfold clip at a_le b_ge
  unfold widenL widenR
  split_ifs <;> omega

theorem widen_order {z : Point} (m : z ∈ Y) (lo hi a b : ℤ) :
    (widenL Y lo a < z.2 ↔ a < z.2) ∧ (z.2 ≤ widenR Y hi b ↔ z.2 ≤ b) := by
  obtain ⟨left,right⟩ := label_span m
  unfold widenL widenR
  split_ifs <;> omega

theorem widen_filter (Y : Grid) (l r lo hi a b : ℤ) :
    Y.filter (WaveLIS.interior (l,widenL Y lo a) (r,widenR Y hi b)) =
      Y.filter (WaveLIS.interior (l,a) (r,b)) := by
  apply List.filter_congr
  intro z m
  simp [WaveLIS.interior,(widen_order m lo hi a b).1,(widen_order m lo hi a b).2]

theorem widen_rank (Y : Grid) (l lo a : ℤ) (z : Point) :
    rank Y (l,widenL Y lo a) z = rank Y (l,a) z := by
  have h : Y.filter (WaveLIS.interior (l,widenL Y lo a) z) =
      Y.filter (WaveLIS.interior (l,a) z) := by
    apply List.filter_congr
    intro t m
    simp [WaveLIS.interior,(widen_order m lo 0 a 0).1]
  unfold rank height score
  rw [h]

theorem fixed_anchors (Y : Grid) (l r lo hi a b : ℤ) (scale c k : ℕ) :
    kept Y (l,widenL Y lo a) (r,widenR Y hi b) scale c k =
      kept Y (l,a) (r,b) scale c k := by
  unfold kept
  split_ifs <;> simp only [allowed,layer,dots,widen_filter,widen_rank] at * <;> contradiction

def window (T M k : ℕ) (Y : Grid) (lo hi : ℤ) (u : ℤ × ℤ) : Window (Scale M) :=
  ⟨widenL Y lo u.1,widenR Y hi u.2,T * 2^k,tag M k⟩

def block (T M : ℕ) (Y : Grid) (l r lo hi : ℤ) : Block (Scale M) :=
  ⟨l,r,Y,(scales T M).biUnion (fun k =>
    (pairs Y l r (400 * (T * 2^k))).image (window T M k Y lo hi))⟩

theorem anchors (T M k : ℕ) (Y : Grid) (l r lo hi : ℤ) (u : ℤ × ℤ) (c x : ℕ) :
    (block T M Y l r lo hi).anchors (window T M k Y lo hi u) c x =
      kept Y (l,u.1) (r,u.2) (T*2^k) c x :=
  fixed_anchors _ _ _ _ _ _ _ _ _ _

theorem block_valid {S : Finset ℤ}
    (ht : 0 < T) (tm : T ≤ M) (lr : l ≤ r) (cap : (r-l).toNat ≤ M)
    (bounds : S ⊆ Finset.Icc lo hi) (hY : Sorted Y)
    (age : ∀ i j, edits Y X (l,i) (r,j) ≤ T ∧ edits X Y (l,i) (r,j) ≤ T) :
    (block T M Y l r lo hi).Valid (P T M) T X S := by
  refine ⟨hY,lr,age,?_,?_⟩
  · intro w hw
    obtain ⟨k,km,h⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨u,mu,rfl⟩ := Finset.mem_image.mp h
    have low := (pairs_ok hY (show 0 < 400*(T*2^k) by positivity) l r).1 u mu
    have yes := alphabet_bound (show 0 < T * 2^k by positivity)
    have alph : P T M (tag M k) = alphabet (T * 2^k) := by
      have m := Finset.mem_range.mp (Finset.mem_filter.mp km).1
      simp [P, tag, m]
    change T ≤ T*2^k ∧ slice Y l r (widenL Y lo u.1) (widenR Y hi u.2) ≤
      P T M (tag M k) ∧ P T M (tag M k) ≤ 1600*(T*2^k)
    have eq : slice Y l r (widenL Y lo u.1) (widenR Y hi u.2) =
        slice Y l r u.1 u.2 := by
      unfold slice height score
      rw [widen_filter]
    rw [eq,alph]
    exact ⟨Nat.le_mul_of_pos_right _ (by positivity),by omega,yes.2.le⟩
  · intro i im j jm _ k small under
    have km := (mem_scales ht).mpr (small.trans (max_le tm cap))
    have endp : clip Y j ≤ top Y := max_le (span Y) (min_le_left _ _)
    obtain ⟨u,m,h1,h2⟩ := (pairs_ok hY (show 0 < 400*(T*2^k) by positivity) l r).2
      _ _ (le_max_left _ _) endp ((clip_score Y l r i j).trans_lt under)
    obtain ⟨left,right⟩ := wider h1 h2 (Finset.mem_Icc.mp (bounds im)).1
      (Finset.mem_Icc.mp (bounds jm)).2
    exact ⟨window T M k Y lo hi u,Finset.mem_biUnion.mpr
      ⟨k,km,Finset.mem_image.mpr ⟨u,m,rfl⟩⟩,left,right,rfl⟩

end DirectLIS.Fixed
