import RangeLIS.Curve.CInvC

/-!
# The invariant, fourth part: the commands of a search change nothing else

**Paper:** `thm:levels`.

`Named' s s'`: the two states have the same table but for the searches.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {A A' : Maker} {fx : Fix} {s s' : GroupSt T A A'} {H : ℕ → Option (Entry T)} {i : ℕ} {E E' : Entry T}

/-! ### The searches -/

/-- The same table with other searches. -/
def setN (nm : ℕ → Option T.name.St) (H : ℕ → Option (Entry T)) : ℕ → Option (Entry T) := fun i => (H i).map fun E => { E with names := nm i }

/-- The two states differ in the searches only. -/
def Named' (s s' : GroupSt T A A') : Prop := (∀ (fx : Fix) (H : ℕ → Option (Entry T)), Inv fx s H → ∃ nm, Inv fx s' (setN nm H)) ∧ s'.fx = s.fx ∧ s'.cells = s.cells ∧ bases s' = bases s ∧ Rest s s'

theorem Named'.refl (s : GroupSt T A A') : Named' s s := ⟨fun fx H h => ⟨fun i => (H i).bind Entry.names, by
  have : setN (fun i => (H i).bind Entry.names) H = H := by funext i; unfold setN; beta_reduce; rcases H i with _ | F <;> rfl
  rw [this]; exact h⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Named'.trans {s s' s'' : GroupSt T A A'} (h : Named' s s') (h' : Named' s' s'') : Named' s s'' := ⟨fun fx H k => by
  obtain ⟨nm, k'⟩ := h.1 fx H k
  obtain ⟨nm', k''⟩ := h'.1 fx _ k'
  refine ⟨nm', ?_⟩
  have : setN nm' (setN nm H) = setN nm' H := by funext i; unfold setN; rcases H i with _ | F <;> rfl
  rw [← this]; exact k'', h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1, h.2.2.2.2.trans h'.2.2.2.2⟩

theorem Named'.write (s : GroupSt T A A') {i : ℕ} {x : GenRec T} (hx : s.gens[i]? = some x) (n : Option T.name.St) : Named' s { s with gens := s.gens.setIfInBounds i { x with names := n } } := by
  have hi := (Array.getElem?_eq_some_iff.1 hx).1
  refine ⟨fun fx H h => ?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  · obtain ⟨E, e1, e2⟩ := Option.map_eq_some_iff.1 ((h.gens i).symm.trans hx)
    refine ⟨fun j => if j = i then n else (H j).bind Entry.names, ?_⟩
    have := h.names e1 n
    rw [e2] at this
    have e : setN (fun j => if j = i then n else (H j).bind Entry.names) H = Function.update H i (some { E with names := n }) := by
      funext j
      unfold setN
      beta_reduce
      by_cases hj : j = i
      · subst hj; rw [Function.update_self, e1, Option.map_some, if_pos rfl]
      · rw [Function.update_of_ne hj, if_neg hj]; rcases H j with _ | F <;> rfl
    rw [e]; exact this
  · refine List.ext_getElem? fun j => ?_
    unfold bases
    rw [List.getElem?_map, List.getElem?_map, Array.getElem?_toList, Array.getElem?_toList, set_get _ hi]
    split_ifs with hj
    · subst hj; rw [hx]; rfl
    · rfl

theorem startT_named (q : Lent) (g : Bool × ℕ) (D : ℕ) (x : Gen) (s : GroupSt T A A') : Named' s (startT q g D x s).val := by
  unfold startT
  simp only [val_bind]
  rcases hx : s.gens[x.name]? with _ | r
  · exact .refl s
  · exact .write s hx _

theorem changeT_named (f : T.name.St → Steps T.name.St) (x : Gen) (s : GroupSt T A A') : Named' s (changeT f x s).val := by
  unfold changeT
  rcases hx : s.gens[x.name]? with _ | ⟨b, t, _ | n⟩
  · exact .refl s
  · exact .refl s
  · exact .write s hx _

theorem eachT_named {α : Type} (f : α → GroupSt T A A' → Steps (GroupSt T A A')) (hf : ∀ x s, Named' s (f x s).val) : ∀ (L : List α) (s : GroupSt T A A'), Named' s (eachT f L s).val
  | [], s => .refl s
  | x :: L, s => (hf x s).trans (eachT_named f hf L (f x s).val)

end RangeLIS.Curve.Ind.Comp
