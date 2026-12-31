import RangeLIS.PaperText.SweepInv

/-!
# Assignments to a part of the array

`Does off A A' ws`: the assignments `ws` turn the part `A` of the array that begins at the position `off` into `A'`, change nothing else, and are assignments to positions of this part.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep
open Steps Gap

def Does (off : ℕ) (A A' : List (Option ℤ)) (ws : Moves) : Prop :=
  A'.length = A.length ∧ (∀ X Y : List (Option ℤ), X.length = off → opsApply (X ++ A ++ Y) ws = X ++ A' ++ Y) ∧ ∀ m ∈ ws, off ≤ m.1 ∧ m.1 < off + A.length

theorem opsApply_app (a : List (Option ℤ)) (u v : Moves) : opsApply a (u ++ v) = opsApply (opsApply a u) v := by simp [opsApply, List.foldl_append]

namespace Does
variable {off : ℕ} {A A' A'' : List (Option ℤ)} {u v : Moves}

theorem refl (off : ℕ) (A : List (Option ℤ)) : Does off A A [] := ⟨rfl, fun _ _ _ => rfl, fun _ h => by cases h⟩

theorem trans (h : Does off A A' u) (h' : Does off A' A'' v) : Does off A A'' (u ++ v) :=
  ⟨h'.1.trans h.1, fun X Y hX => by rw [opsApply_app, h.2.1 X Y hX, h'.2.1 X Y hX], fun m hm => (List.mem_append.1 hm).elim (h.2.2 m) fun k => h.1 ▸ h'.2.2 m k⟩

theorem embed {X0 : List (Option ℤ)} (Y0 : List (Option ℤ)) (h : Does (off + X0.length) A A' u) : Does off (X0 ++ A ++ Y0) (X0 ++ A' ++ Y0) u :=
  ⟨by simp [h.1], fun X Y hX => by
    have := h.2.1 (X ++ X0) (Y0 ++ Y) (by simp [hX])
    simpa [List.append_assoc] using this, fun m hm => by have := h.2.2 m hm; simp only [List.length_append]; omega⟩

end Does

theorem wrS_does : ∀ (s : List (Option ℤ)) (off : ℕ) (A : List (Option ℤ)), s.length = A.length → Does off A s (wrS off s).val
  | [], off, A, h => by
    have : A = [] := List.length_eq_zero_iff.1 h.symm
    subst this; exact Does.refl _ _
  | c :: s, off, [], h => by simp at h
  | c :: s, off, a :: A, h => by
    refine ⟨h, fun X Y hX => ?_, fun m hm => ?_⟩
    swap
    · rcases List.mem_cons.1 (show m ∈ (off, c) :: (wrS (off + 1) s).val from hm) with rfl | hm
      · simp
      · have := (wrS_does s (off + 1) A (by simpa using h)).2.2 m hm
        simp only [List.length_cons]; omega
    have ih := (wrS_does s (off + 1) A (by simpa using h)).2.1 (X ++ [c]) Y (by simp [hX])
    have e : (X ++ a :: A ++ Y).set off c = X ++ [c] ++ A ++ Y := by subst hX; simp
    show opsApply ((X ++ a :: A ++ Y).set off c) (wrS (off + 1) s).val = _
    rw [e, ih]; simp

theorem pageS_does {P off : ℕ} {l l' : List ℤ} (h : l.length ≤ P) (h' : l'.length ≤ P) : Does off (page P l) (page P l') (pageS P off l').val :=
  wrS_does _ _ _ (by simp [page]; omega)

section
variable {p : Par} {i : ℕ}

theorem cells_flat {l : List (T i)} (h : ∀ y ∈ l, Fits p i y) : (l.flatMap (cells p i)).length = l.length * p.sz i := by
  rw [List.length_flatMap, List.map_congr_left (g := fun _ => p.sz i) fun y hy => (h y hy).length, List.map_const', List.sum_replicate, smul_eq_mul]

/-- A child is changed. -/
theorem Does.kid {off l : ℕ} {sl : List (T i)} {y y' : T i} {ws : Moves} (hf : ∀ y ∈ sl, Fits p i y) (hy : sl[l]? = some y)
    (h : Does (off + l * p.sz i) (cells p i y) (cells p i y') ws) : Does off (sl.flatMap (cells p i)) ((sl.set l y').flatMap (cells p i)) ws := by
  obtain ⟨X, Y, e, hX, hs⟩ := split_at hy
  rw [hs, e]
  have hl : (X.flatMap (cells p i)).length = l * p.sz i := by rw [← hX]; exact cells_flat fun y h => hf y (e ▸ List.mem_append_left _ h)
  have := Does.embed (X0 := X.flatMap (cells p i)) (Y.flatMap (cells p i)) (hl ▸ h)
  simpa [List.flatMap_append, List.flatMap_cons, List.append_assoc] using this

theorem cells_same {l : ℕ} {sl : List (T i)} {y y' : T i} (hy : sl[l]? = some y) (h : cells p i y' = cells p i y) : (sl.set l y').flatMap (cells p i) = sl.flatMap (cells p i) := by
  obtain ⟨X, Y, e, -, hs⟩ := split_at hy
  rw [hs, e]; simp [h]

theorem recs_same {l : ℕ} {sl : List (T i)} {y y' : T i} (hy : sl[l]? = some y) (h : recs i y' = recs i y) : (sl.set l y').flatMap (recs i) = sl.flatMap (recs i) := by
  obtain ⟨X, Y, e, -, hs⟩ := split_at hy
  rw [hs, e]; simp [h]

/-- Empty children have no records. -/
theorem flat_nil {l : List (T i)} (h : ∀ y ∈ l, recs i y = []) : l.flatMap (recs i) = [] := List.flatMap_eq_nil_iff.2 h

end
end RangeLIS.PaperText.Sweep
