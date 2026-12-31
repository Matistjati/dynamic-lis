import RangeLIS.Curve.KSizeFindEnd

/-!
 The size of the stored numbers, searches: does the predicate see the number of versions?  A huge number of versions fails the predicate `Sized M (stN s)`, which is `FindIn M s`.

**Paper:** `sec:formal`, "The size of the numbers".
-/
namespace RangeLIS.Curve.Size
open RangeLIS.Curve.Quest

/-- A state with one flat term, whose log has a table with small numbers only, and any `size`. -/
def holeSt (k : ℕ) : St := ⟨true, 0, 0, #[.flat ⟨⟨k, ⟨0, 0, 0, .nil⟩⟩⟩]⟩
/-- The same with one layer of a high term, for any birth. -/
def holeHigh (K : Birth) (k : ℕ) : St := ⟨true, 0, 0, #[.high #[⟨K, ⟨k, ⟨0, 0, 0, .nil⟩⟩⟩]]⟩

/-- The table alone has nothing above 0: a list without `size` does not see it. -/
example (M : ℤ) (hM : 0 ≤ M) (k : ℕ) : ∀ c, holeSt k = ⟨true, 0, 0, #[.flat c]⟩ → Sized M (tabN (fun x : ℕ × FlatVer => (x.1 : ℤ) :: flatVerN x.2) c.L.tab) := by
  intro c h
  simp only [holeSt, St.mk.injEq, true_and] at h
  have h := congrArg Array.toList h
  simp only [List.cons.injEq, Quest.Item.flat.injEq, and_true] at h
  subst h
  intro x hx
  simp [tabN, BelowHalf.Store.Arr.leaves] at hx
  simpa [hx] using hM

example : ¬ Sized (10 ^ 50) (stN (holeSt (10 ^ 100))) := fun h => by
  have := h ((10 ^ 100 : ℕ) : ℤ) (by simp [stN, holeSt, itemN, flatN])
  norm_num at this

example (K : Birth) : ¬ Sized (10 ^ 50) (stN (holeHigh K (10 ^ 100))) := fun h => by
  have := h ((10 ^ 100 : ℕ) : ℤ) (by simp [stN, holeHigh, itemN, cellN])
  norm_num at this

/-- A small number of versions is allowed. -/
example : Sized 7 (stN (holeSt 7)) := by
  intro x hx
  simp [stN, holeSt, itemN, flatN, tabN, BelowHalf.Store.Arr.leaves] at hx
  have hx : x = 7 ∨ x = 0 := by omega
  rcases hx with h | h <;> rw [h] <;> norm_num
end RangeLIS.Curve.Size
