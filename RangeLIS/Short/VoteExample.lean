import RangeLIS.Short.Steep
import RangeLIS.Short.ContactsHit

/-!
# Short proof, §12.5: **one vote is not enough**, and `ηQ` votes are not enough

**Paper:** `lem:group-boxes`, `sec:formal` ("No test shows that the vote is needed").

The points of the group lie in the slab `(0,5]`; from west to east their heights are `4, 5, 2, 1` at the save and `4, 5, 2, 3, 1` now.  So one event: the point `(4,3)` appears.  One name, the source `(0,0)` with an empty first group, so `F(x) = 0` for all heights `x`; it is the row `0` of the transfer.  The term has the site `0` and the ends `1 … 5`; the box is this name and all these ends.

    z         1 2 3 4 5
    T°(0,z)   1 1 1 1 2
    T(0,z)    1 1 2 2 2      so `ΔF^f` is 0 at both corners and 1 between them

*Good* layers have the pivots `(5,1), (3,2), (1,4)`; they hit every pair at both dates.  *Bad* layers have only `(5,1), (1,4)`; they miss the ends 3 and 4 now, and hit everything at the save.  The new point is not on a leg of a bad layer.  So a bad layer hits both corners, its legs have not changed, and it returns the number 0.  This is also the change at both corners, so (a) of lem:hull holds.  With one vote, or with `m` votes if there are `m` bad layers, the box gets the wrong constant 0.

With the layers of random ranks this can happen, too: put a chain of `N` points south-west in front of it, and let the points of the heights `2` and `3` appear after the birth.  Then the layers of rank `N + 1` are the bad ones; a random layer has this rank with probability about `1/N`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Pass.VoteExample

open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve (legFirst legSecond)
open DynLIS.CubeBlock.K3 (first)

/-- The points at the save. -/
def Zo : List (ℤ × ℤ) := [(1, 4), (2, 5), (3, 2), (5, 1)]
/-- The points now. -/
def Zn : List (ℤ × ℤ) := [(1, 4), (2, 5), (3, 2), (4, 3), (5, 1)]
/-- The pivots of a bad and of a good layer. -/
def bad (p : ℤ) : ℤ × ℤ := if p = 1 then (5, 1) else (1, 4)
def good (p : ℤ) : ℤ × ℤ := if p = 1 then (5, 1) else if p = 2 then (3, 2) else (1, 4)

def Ω : ℤ := Om 5

/-- The layers at a date. -/
def layB (Z : List (ℤ × ℤ)) : Layer := ⟨2, legFirst Z 0 bad Ω, legSecond Z 5 bad Ω⟩
def layG (Z : List (ℤ × ℤ)) : Layer := ⟨3, legFirst Z 0 good Ω, legSecond Z 5 good Ω⟩
def T (Z : List (ℤ × ℤ)) : Mat := transfer Z 0 5 Ω
/-- The weights: the scores of the source `(0,0)` to the cut `0`. -/
def F : Mat := fun _ x => source [] 0 Ω (0, 0) x
def tm : Term := ⟨0, 0, 1, 5⟩

instance (l : Layer) (S : Mat) (x z p : ℤ) : Decidable (l.Contact S x z p) := by unfold Layer.Contact; infer_instance

theorem ends {z : ℤ} (h : tm.End z) : z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by
  have h1 : (1 : ℤ) ≤ z := h.1
  have h2 : z ≤ (5 : ℤ) := h.2
  omega

theorem site {x : ℤ} (h : tm.Site x) : x = 0 := le_antisymm h.2 h.1

/-- "Good layers hit every pair at both dates." -/
theorem good_hits {x z : ℤ} (hx : tm.Site x) (hz : tm.End z) : (layG Zo).Hits (T Zo) x z ∧ (layG Zn).Hits (T Zn) x z := by
  obtain rfl := site hx
  rcases ends hz with rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨1, by decide +kernel⟩, ⟨1, by decide +kernel⟩⟩
  · exact ⟨⟨1, by decide +kernel⟩, ⟨1, by decide +kernel⟩⟩
  · exact ⟨⟨1, by decide +kernel⟩, ⟨2, by decide +kernel⟩⟩
  · exact ⟨⟨1, by decide +kernel⟩, ⟨2, by decide +kernel⟩⟩
  · exact ⟨⟨3, by decide +kernel⟩, ⟨3, by decide +kernel⟩⟩

/-- The scores of the example: the changes of the last profile, and the legs of a bad layer, which do not change at all. -/
theorem numbers :
    (T Zo 0 1 = 1 ∧ T Zo 0 3 = 1 ∧ T Zo 0 5 = 2) ∧ (T Zn 0 1 = 1 ∧ T Zn 0 3 = 2 ∧ T Zn 0 5 = 2) ∧
      (∀ p ∈ [(1 : ℤ), 2], (layB Zn).fl 0 p = (layB Zo).fl 0 p) ∧ (∀ p ∈ [(1 : ℤ), 2], ∀ z ∈ [(1 : ℤ), 2, 3, 4, 5], (layB Zn).sl p z = (layB Zo).sl p z) ∧
      ∀ x ∈ [(0 : ℤ), 1, 2, 3, 4, 5], F 1 x = 0 := by decide +kernel

/-- A bad layer hits both corners now, with the first contacts `1` and `2`, and misses the end `3`. -/
theorem bad_corners : (layB Zn).First (T Zn) 0 1 1 ∧ (layB Zn).First (T Zn) 0 5 2 ∧ ¬(layB Zn).Hits (T Zn) 0 3 := by
  refine ⟨⟨by decide +kernel, fun q h => h.1.1⟩, ⟨by decide +kernel, fun q h => ?_⟩, ?_⟩
  · by_contra c
    have h1 : 1 ≤ q := h.1.1
    obtain rfl : q = 1 := by omega
    exact absurd h (by decide +kernel)
  · rintro ⟨q, h⟩
    have h1 : 1 ≤ q := h.1.1
    have h2 : q ≤ 2 := h.1.2
    obtain rfl | rfl : q = 1 ∨ q = 2 := by omega
    · exact absurd h (by decide +kernel)
    · exact absurd h (by decide +kernel)

end RangeLIS.Short.Pass.VoteExample
