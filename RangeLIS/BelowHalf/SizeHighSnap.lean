module

public import RangeLIS.BelowHalf.SizeSnap
public import RangeLIS.BelowHalf.SnapStartDefs
public import RangeLIS.CubeBlock.SnapNet
public import RangeLIS.CubeBlock.SnapCost

/-!
# The size of the static oracle of a family

For any sources and points with coordinates between `-H` and `H`, in any order: **`build_box`**: the oracle has at most `(s + 2 m) k` vertices for `s` sources and `m` points, `k` the depth of
the tree over the columns, and all its coordinates are between `-(2 H + 2)` and `2 H + 2`. The scores and gains are between 0 and the number of vertices (`K4.build_size`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K4

open WaveLIS CubeOuter RangeLIS RangeLIS.Steps

/-- Ancestors of any place, also outside of the range. -/
theorem climb_box (k : ℕ) : ∀ lo hi x : ℤ, (hi - lo).toNat ≤ k → ∀ d ∈ (climb lo hi x).val, lo ≤ d ∧ d < hi := by
  induction k with
  | zero => intro lo hi x h d hd; rw [climb_val, ite_eq_right (by omega)] at hd; simp at hd
  | succ k ih =>
    intro lo hi x h d hd
    rw [climb_val] at hd
    split_ifs at hd with e0 e1 e2
    · obtain rfl := List.mem_singleton.1 hd; omega
    · rcases List.mem_append.1 hd with hd | hd
      · have := ih lo ((lo + hi) / 2) x (by omega) d hd; omega
      · obtain rfl := List.mem_singleton.1 hd; omega
    · rcases List.mem_cons.1 hd with rfl | hd
      · omega
      · have := ih ((lo + hi) / 2 + 1) hi x (by omega) d hd; omega
    · simp at hd

/-- A vertex with coordinates between `-Y` and `Y`. -/
def Spot.Box (Y : ℤ) (s : Spot) : Prop := |s.pos| ≤ Y ∧ |s.key| ≤ Y ∧ |s.west| ≤ Y ∧ s.kind ≤ 2

theorem row_box {Y x y : ℤ} {k : ℕ} (hk : k ≤ 2) (hy : |y| ≤ Y) : ∀ (ds : List ℤ) (w : ℤ), |w| ≤ Y → (∀ d ∈ ds, |d| ≤ Y) → ∀ s ∈ (row x y k w ds).val, s.Box Y
  | [], w, _, _, s, h => by simp [row] at h
  | d :: ds, w, hw, hd, s, h => by
    have h0 := hd d List.mem_cons_self
    simp only [row, val_bind, val_pure] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨h0, hy, hw, by dsimp only; split_ifs <;> omega⟩
    · exact row_box hk hy ds d h0 (fun d h => hd d (List.mem_cons_of_mem _ h)) s h

/-- All numbers of the oracle but the scores. -/
structure Snap.Box (Y : ℤ) (S : Snap) : Prop where
  top : |S.top| ≤ Y
  src : ∀ p ∈ S.src, |p.1| ≤ Y ∧ |p.2| ≤ Y
  spots : ∀ s ∈ S.spots, s.Box Y

/-- **The oracle of any sources and points.** -/
theorem build_box {n k : ℕ} {H : ℤ} {src Z : List Point} (hn : (n : ℤ) ≤ H) (hb : ∀ p ∈ src ++ Z, |p.1| ≤ H ∧ |p.2| ≤ H) (hk : 2 * n + 2 < 2 ^ k) : let S := (build n src Z).val
    S.Box (2 * H + 2) ∧ S.spots.size ≤ (src.length + 2 * Z.length) * k := by
  intro S
  have hs : S.spots = (msort spotLe (gather (2 * n + 1) (terminals src Z).val).val.length (gather (2 * n + 1) (terminals src Z).val).val).1.toArray := by
    simp only [S, build, val_bind, val_pure, val_lenL, val_ofPair, val_toArrayL]
  refine ⟨⟨?_, fun p hp => ?_, fun s hm => ?_⟩, ?_⟩
  · change |2 * (n : ℤ) + 1| ≤ _; rw [abs_le]; omega
  · have e : S.src = (src.map fun p : Point => ((2 * p.1, 2 * p.2) : Point)).toArray := by
      simp only [S, build, val_bind, val_pure, val_toArrayL, val_mapL]
    rw [e, List.mem_toArray] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, h2⟩ := hb q (List.mem_append_left _ hq)
    simp only [abs_le] at *; omega
  · rw [hs, List.mem_toArray, (msort_perm spotLe _ _).mem_iff, mem_gather] at hm
    obtain ⟨t, ht, hm⟩ := hm
    have box : |t.1.2| ≤ 2 * H + 2 ∧ t.2 ≤ 2 := by
      rcases mem_terminals.1 ht with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · have := (hb p (List.mem_append_left _ hp)).2; simp only [dbl]; rw [abs_le] at *; omega
      · have := (hb p (List.mem_append_right _ hp)).2; simp only [dbl]; rw [abs_le] at *; omega
      · have := (hb p (List.mem_append_right _ hp)).2; dsimp only; rw [abs_le] at *; omega
    refine row_box box.2 box.1 _ _ ?_ (fun d hd => ?_) s hm
    · rw [abs_le]; omega
    · have := climb_box _ (-1) (2 * n + 1) t.1.1 le_rfl d hd; rw [abs_le]; omega
  · rw [hs, List.size_toArray, msort_length]
    refine (gather_cost (k := k) (by omega) _).2.trans ?_
    rw [(terminals_cost src Z).2]

end DynLIS.CubeBlock.K4
