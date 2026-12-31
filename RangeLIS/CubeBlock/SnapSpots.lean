module

public import RangeLIS.CubeBlock.SnapRows
public import RangeLIS.ProductIndex

/-!
# Static scores from an antichain of sources: the sorted array of the vertices

The vertices sorted by position, then key (`sorted_spots`). `find` counts the vertices up to a place (`find_spec`); so it gives the number
of the vertex at a place (`find_at`), and the last vertex up to a place (`find_last`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K4

open DynLIS WaveLIS CubeOuter RangeLIS RangeLIS.Steps

/-- The order of the vertices. -/
def Lt2 (u v : Point) : Prop := u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2)

theorem Lt2.trans {u v w : Point} (h : Lt2 u v) (h' : Lt2 v w) : Lt2 u w := by unfold Lt2 at *; omega
theorem Lt2.irrefl (u : Point) : ¬ Lt2 u u := by unfold Lt2; omega

/-- In order, and no two at the same place. -/
def InOrder (L : List Spot) : Prop := L.Pairwise fun a b => Lt2 a.at b.at

theorem sorted_spots {L : List Spot} (h : (L.map Spot.at).Nodup) :
    InOrder (msort spotLe L.length L).1 ∧ ∀ s, s ∈ (msort spotLe L.length L).1 ↔ s ∈ L := by
  have hp := msort_perm spotLe L.length L
  refine ⟨?_, fun s => hp.mem_iff⟩
  have h1 := KP.msort_pairwise spotLe (fun a b c h1 h2 => by simp only [spotLe, decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [spotLe, Bool.or_eq_true, decide_eq_true_eq]; omega) L.length L le_rfl
  have h2 : ((msort spotLe L.length L).1.map Spot.at).Nodup := (hp.map _).nodup_iff.2 h
  refine (h1.and (List.pairwise_map.1 h2)).imp fun {a b} ⟨l, n⟩ => ?_
  have n' : ¬ (a.pos = b.pos ∧ a.key = b.key) := fun h => n (Prod.ext h.1 h.2)
  simp only [spotLe, decide_eq_true_eq] at l
  simp only [Lt2, Spot.at]; omega

variable {L : List Spot} {x y : ℤ} {s s' : Spot} {t t' : ℕ}

theorem InOrder.lt (h : InOrder L) (h1 : L[t]? = some s) (h2 : L[t']? = some s') (hlt : t < t') : Lt2 s.at s'.at := by
  obtain ⟨a, rfl⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨b, rfl⟩ := List.getElem?_eq_some_iff.1 h2
  exact List.pairwise_iff_getElem.1 h t t' a b hlt

theorem InOrder.lt_iff (h : InOrder L) (h1 : L[t]? = some s) (h2 : L[t']? = some s') : t < t' ↔ Lt2 s.at s'.at := by
  refine ⟨h.lt h1 h2, fun h' => ?_⟩
  rcases lt_trichotomy t t' with e | rfl | e
  · exact e
  · rw [h1, Option.some.injEq] at h2; exact absurd (h2 ▸ h') (Lt2.irrefl _)
  · exact absurd (h'.trans (h.lt h2 h1 e)) (Lt2.irrefl _)

theorem getD_arr {α : Type} [Inhabited α] {l : List α} {t : ℕ} {a : α} (h : l[t]? = some a) : l.toArray.getD t default = a := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- **The search** counts the vertices up to a place. -/
theorem find_spec (h : InOrder L) (x y : ℤ) : (find L.toArray x y).val ≤ L.length ∧
    ∀ t s, L[t]? = some s → (t < (find L.toArray x y).val ↔ ¬ Lt2 (x, y) s.at) := by
  set p : ℤ → Run Bool := fun i => return decide (x < (L.toArray.getD i.toNat default).pos ∨
    (x = (L.toArray.getD i.toNat default).pos ∧ y < (L.toArray.getD i.toNat default).key)) with hp
  have hf : (find L.toArray x y).val = (K3.first 0 (L.length - 1) p).val.toNat := by simp [find, hp]
  have hv : ∀ (i : ℤ) (s : Spot), L[i.toNat]? = some s → ((p i).val = true ↔ Lt2 (x, y) s.at) := fun i s hs => by
    simp only [hp, val_pure, decide_eq_true_eq, getD_arr hs, Lt2, Spot.at]
  have hr := K3.first_range p (lo := 0) (hi := L.length - 1) (by omega)
  have up : K3.Up 0 (L.length - 1) p := fun i j h1 h2 h3 h4 => by
    have a := List.getElem?_eq_getElem (l := L) (i := i.toNat) (by omega)
    have b := List.getElem?_eq_getElem (l := L) (i := j.toNat) (by omega)
    rw [hv i _ a] at h4
    rw [hv j _ b]
    rcases h2.eq_or_lt with rfl | h2
    · exact h4
    · exact h4.trans (h.lt a b (by omega))
  rw [hf]
  refine ⟨by omega, fun t s hs => ?_⟩
  have ht := (List.getElem?_eq_some_iff.1 hs).1
  rw [← hv t s (by simpa using hs), K3.first_iff up (by omega) (by omega)]
  omega

/-- The number of the vertex at a place. -/
theorem find_at (h : InOrder L) (hs : s ∈ L) (e : s.at = (x, y)) : L[(find L.toArray x y).val - 1]? = some s := by
  obtain ⟨h1, h2⟩ := find_spec h x y
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hs
  have a := (h2 t s ht).2 (by rw [e]; exact Lt2.irrefl _)
  have b : ¬ t + 1 < (find L.toArray x y).val := fun hlt => by
    have g := List.getElem?_eq_getElem (l := L) (i := t + 1) (by omega)
    exact (h2 _ _ g).1 hlt (e ▸ h.lt ht g (by omega))
  rw [show (find L.toArray x y).val - 1 = t by omega]; exact ht

/-- The last vertex up to a place. -/
theorem find_last (h : InOrder L) (h0 : 0 < (find L.toArray x y).val) : ∃ s, L[(find L.toArray x y).val - 1]? = some s ∧ ¬ Lt2 (x, y) s.at ∧
    ∀ s' ∈ L, ¬ Lt2 (x, y) s'.at → ¬ Lt2 s.at s'.at := by
  obtain ⟨h1, h2⟩ := find_spec h x y
  have g := List.getElem?_eq_getElem (l := L) (i := (find L.toArray x y).val - 1) (by omega)
  refine ⟨_, g, (h2 _ _ g).1 (by omega), fun s' hs' h' => ?_⟩
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hs'
  have := (h2 t s' ht).2 h'
  rw [← h.lt_iff g ht]; omega

theorem find_pos (h : InOrder L) (hs : s ∈ L) (h' : ¬ Lt2 (x, y) s.at) : 0 < (find L.toArray x y).val := by
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hs
  have := ((find_spec h x y).2 t s ht).2 h'
  omega

end DynLIS.CubeBlock.K4
