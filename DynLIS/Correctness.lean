module

public import DynLIS.Algorithm

/-!
# End-to-end correctness

A part of a larger file of the development: only what the theorems and tests of this project use, `phiFold_eq_aux`,
`phiFold_eq`, `patience_append`, `changeSet_spec`.
-/

@[expose] public section

namespace DynLIS

/-! ### Bookkeeping -/

theorem phiFold_eq_aux (l : List ℤ) : ∀ (T : Finset ℤ) (c : ℕ),
    l.foldl (fun p z => (phi z p.1, p.2 + 1)) (T, c) =
      (l.foldl (fun T z => phi z T) T, c + l.length) := by
  induction l with
  | nil => intro T c; rfl
  | cons z l ih =>
    intro T c
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp only [Prod.mk.injEq, true_and]
    omega

theorem phiFold_eq (l : List ℤ) (T : Finset ℤ) :
    phiFold l T = (l.foldl (fun T z => phi z T) T, l.length) := by
  rw [phiFold, phiFold_eq_aux]
  simp

theorem patience_append (L M : List ℤ) :
    patience (L ++ M) = M.foldl (fun T z => phi z T) (patience L) := by
  simp [patience, List.foldl_append]

/-! ### Applying the recorded changes -/

/-- `changeSet` turns the stored side of a pair into the other side. -/
theorem changeSet_spec (del : Bool) {Th T : Finset ℤ} {α : ℤ} {β : WithTop ℤ}
    (h : RelPair Th T α β) :
    changeSet del α β (if del then Th else T) = if del then T else Th := by
  have e := eq_of_relPair h
  cases del with
  | true =>
    induction β using WithTop.recTopCoe with
    | top => exact (e.1 rfl).symm
    | coe t => exact (e.2 t rfl).symm
  | false =>
    obtain ⟨-, -, -, hTh⟩ := h
    induction β using WithTop.recTopCoe with
    | top =>
      simp only [changeSet, Bool.false_eq_true, ↓reduceIte, hTh, filter_ne_top]
    | coe t =>
      simp only [changeSet, Bool.false_eq_true, ↓reduceIte, hTh, filter_ne_coe]

end DynLIS
