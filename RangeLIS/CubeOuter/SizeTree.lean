module

public import RangeLIS.CubeOuter.SizeWords
public import RangeLIS.CubeOuter.TreeRepair

/-!
# The numbers in the row trees

For **every** reader `e` of the matrix, also a wrong one: a row tree that is built, joined or repaired has only numbers that are rows or columns. So
they are bounded if the given rows and columns are.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Words

open RangeLIS RangeLIS.Steps CubeBlock

variable {B : ℤ} {e : ℤ → ℤ → Steps (Option ℤ)} {cs : List (Array ℤ)}

theorem lower_opt {o o' : Option ℤ} (h : opt B o) (h' : opt B o') : opt B (O1.lower o o') := by
  match o, o', h, h' with
  | none, _, _, h' => exact h'
  | some _, none, h, _ => exact h
  | some c, some d, h, h' =>
    change |min c d| ≤ B
    rcases min_choice c d with e | e <;> rw [e] <;> assumption

/-- The first column of some arrays that passes a test, whatever the test is. -/
theorem least_opt (p : ℤ → Steps Bool) : ∀ {cs : List (Array ℤ)}, (∀ a ∈ cs, ∀ c ∈ a, |c| ≤ B) → opt B (O1.least p cs).val
  | [], _ => trivial
  | a :: cs, h => by
    simp only [O1.least, val_bind, val_pure]
    refine lower_opt (opt_iff.2 fun v hv => ?_) (least_opt p fun a' h' => h a' (List.mem_cons_of_mem _ h'))
    exact h a List.mem_cons_self v (Array.mem_of_getElem? hv)

theorem rowTree.lo {t : RowTree} (h : rowTree B t) (h0 : 0 ≤ B) : |t.lo| ≤ B := by
  cases t with
  | nil => simpa [RowTree.lo] using h0
  | leaf v => exact h
  | node => exact h.1

theorem rowTree.hi {t : RowTree} (h : rowTree B t) (h0 : 0 ≤ B) : |t.hi| ≤ B := by
  cases t with
  | nil => simpa [RowTree.hi] using h0
  | leaf v => exact h
  | node => exact h.2.1

theorem join_row (h0 : 0 ≤ B) (hc : ∀ a ∈ cs, ∀ c ∈ a, |c| ≤ B) {l r : RowTree} (hl : rowTree B l) (hr : rowTree B r) :
    rowTree B (O1.join e cs l r).val := by
  simp only [O1.join, val_bind, val_pure]
  exact ⟨hl.lo h0, hr.hi h0, least_opt _ hc, least_opt _ hc, hl, hr⟩

theorem grow_row (h0 : 0 ≤ B) (hc : ∀ a ∈ cs, ∀ c ∈ a, |c| ≤ B) (n : ℕ) : ∀ rows : List ℤ, (∀ v ∈ rows, |v| ≤ B) →
    rowTree B (O1.grow e cs n rows).val.1 ∧ ∀ v ∈ (O1.grow e cs n rows).val.2, |v| ≤ B := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro rows h
    by_cases h2 : 2 ≤ n
    · obtain ⟨a1, a2⟩ := ih (n / 2) (by omega) rows h
      obtain ⟨b1, b2⟩ := ih (n - n / 2) (by omega) _ a2
      rw [O1.grow_two h2]
      exact ⟨join_row h0 hc a1 b1, b2⟩
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · rw [O1.grow_zero]; exact ⟨trivial, h⟩
      · cases rows with
        | nil => rw [O1.grow.eq_def]; exact ⟨trivial, fun v hv => absurd hv List.not_mem_nil⟩
        | cons v rows => rw [O1.grow_one]; exact ⟨h v List.mem_cons_self, fun v' h' => h v' (List.mem_cons_of_mem _ h')⟩

/-- **Build.** -/
theorem build_row (h0 : 0 ≤ B) (hc : ∀ a ∈ cs, ∀ c ∈ a, |c| ≤ B) {rows : List ℤ} (h : ∀ v ∈ rows, |v| ≤ B) :
    rowTree B (treeOps.build e cs rows).val := (grow_row h0 hc _ rows h).1

/-- **Repair**, with any marks. -/
theorem repair_row (h0 : 0 ≤ B) (hc : ∀ a ∈ cs, ∀ c ∈ a, |c| ≤ B) : ∀ {t : RowTree} (marks : List ℤ), rowTree B t →
    rowTree B (treeOps.repair e cs marks t).val := by
  intro t
  change ∀ marks, rowTree B t → rowTree B (O1.repair e cs marks t).val
  induction t with
  | nil => intro _ _; trivial
  | leaf v => intro _ h; exact h
  | node lo hi s w l r il ir =>
    intro marks h
    rw [O1.repair_node]
    split_ifs
    · exact h
    · exact join_row h0 hc (il _ h.2.2.2.2.1) (ir _ h.2.2.2.2.2)

/-- The row that a question returns is a row of the tree; its value is an entry of the matrix as `e` reads it. -/
theorem ask_row (tie : Bool) : ∀ {t : RowTree} (j : ℤ), rowTree B t → ∀ x v, (treeOps.ask e tie t j).val = some (x, v) →
    |v| ≤ B ∧ (e v j).val = some x := by
  intro t
  change ∀ j, rowTree B t → ∀ x v, (O1.ask e tie t j).val = some (x, v) → _
  induction t with
  | nil => intro j _ x v h; simp [O1.ask] at h
  | leaf u =>
    intro j h x v hx
    simp only [O1.ask, val_bind, val_pure, Option.map_eq_some_iff, Prod.mk.injEq] at hx
    obtain ⟨y, hy, rfl, rfl⟩ := hx
    exact ⟨h, hy⟩
  | node lo hi s w l r il ir =>
    intro j h x v hx
    simp only [O1.ask, val_bind, val_ite] at hx
    split_ifs at hx <;> first | exact ir j h.2.2.2.2.2 x v hx | exact il j h.2.2.2.2.1 x v hx

end DynLIS.CubeOuter.Words
