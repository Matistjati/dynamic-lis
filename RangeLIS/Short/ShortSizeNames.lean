import RangeLIS.Short.ShortSizeState

/-!
# Short proof, sizes 22: the names of a group

**Paper:** `sec:limits`; the names of the terms are the numbers that a group gives to its parent.

Every name that a command returns is the name of a term that is there after the command (`named_event`, `named_finish`, `named_renew`, `named_build`); the makers of the units return no names of their own (`Silent`).
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.Steps
open RangeLIS.PaperText.Below (Ev)

variable {A : Makers} {R : Rule} {τ₀ D : ℕ} {G : Given} {j : ℕ}

/-- New names of a unit arise only when the unit is made or suspended. -/
def Silent (A : Makers) : Prop := (∀ s D c, (A.leaf.act s D c).val.2 = []) ∧ ∀ s D c, (A.cross.act s D c).val.2 = []

theorem Silent.maker (h : Silent A) : ∀ κ s D c, ((A.maker κ).act s D c).val.2 = []
  | .leaf => h.1
  | .cross => h.2
  | .leg => fun _ _ _ => rfl
  | .bottom => fun _ _ _ => rfl
  | .fixLeg => fun _ _ _ => rfl
  | .fixTrans => fun _ _ _ => rfl

/-- The name of a term of a unit. -/
def UPart.Named (U : UPart A) (j : ℕ) : Prop := ∃ i ∈ U.view.all.val, j = U.name i
def UTree.Named : UTree A → ℕ → Prop
  | .leaf U, j => U.Named j
  | .cross U lo hi, j => U.Named j ∨ Named lo j ∨ Named hi j

theorem names_mem {U : UPart A} {l acc : List ℕ} (hl : ∀ i ∈ l, i ∈ U.view.all.val) (h : j ∈ (U.namesT l acc).val) : U.Named j ∨ j ∈ acc := by
  rw [namesT_val] at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨i, m, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 h)
    exact Or.inl ⟨i, hl i m, rfl⟩
  · exact Or.inr h

theorem view_all (U : UPart A) : U.view.all = ((A.maker U.κ).view U.s).all := by
  unfold UPart.view; split <;> rfl

/-- The structure for a fixed date has the same names at all dates. -/
theorem fixed_all (κ : Kind) (s s' : (A.maker (UPart.fixOf κ)).State) : ((A.maker (UPart.fixOf κ)).view s).all = ((A.maker (UPart.fixOf κ)).view s').all := by
  cases κ <;> rfl

/-! ### Units -/

theorem new_named {κ : Kind} {acc : List ℕ} (h : j ∈ (newT (A := A) κ G acc).val.2) : (newT (A := A) κ G acc).val.1.Named j ∨ j ∈ acc :=
  names_mem (U := (newT (A := A) κ G acc).val.1) (fun _ h => h) h

/-- The names are those of terms of the new unit. -/
def Heard (x : Steps (UPart A × List ℕ)) : Prop := ∀ i ∈ x.val.2, i ∈ x.val.1.view.all.val

theorem heard_bind {α : Type} {x : Steps α} {f : α → Steps (UPart A × List ℕ)} (h : Heard (f x.val)) : Heard (x >>= f) := h
theorem heard_ite {c : Prop} [Decidable c] {x y : Steps (UPart A × List ℕ)} (h : c → Heard x) (h' : ¬ c → Heard y) : Heard (if c then x else y) := by
  split
  · exact h ‹_›
  · exact h' ‹_›
theorem heard_sole (U : UPart A) : Heard (U.soleT τ₀) := fun _ h => h
theorem heard_nil {x : Steps (UPart A × List ℕ)} (h : x.val.2 = []) : Heard x := fun i m => by rw [h] at m; exact absurd m List.not_mem_nil

theorem unit_event (S : Silent A) (v : Ev) (U : UPart A) : Heard (U.eventT R τ₀ D v) := by
  unfold UPart.eventT
  refine heard_bind (heard_bind (heard_ite (fun _ => heard_sole _) fun _ => heard_nil ?_))
  exact S.maker U.κ U.s D (.event v)

theorem unit_finish (S : Silent A) (U : UPart A) : Heard (U.finishT R τ₀ D) := by
  unfold UPart.finishT
  refine heard_bind (heard_ite (fun _ => heard_bind (heard_bind ?_)) fun _ => heard_nil (S.maker U.κ U.s D .finish))
  intro i h
  have h : i ∈ (U.suspendT τ₀).val.view.all.val := h
  rw [view_all] at h ⊢
  have e := fixed_all (A := A) U.kind (U.suspendT τ₀).val.s ((A.maker (UPart.fixOf U.kind)).act (U.suspendT τ₀).val.s D .finish).val.1
  have h : i ∈ ((A.maker (UPart.fixOf U.kind)).view (U.suspendT τ₀).val.s).all.val := h
  rw [e] at h
  exact h

theorem unit_renew (S : Silent A) (U : UPart A) : Heard (U.renewT D) := heard_nil (S.maker U.κ U.s D .renew)

/-! ### Trees -/

theorem named_build : ∀ (f : ℕ) (d e : ℤ) (Z : List PaperText.Below.Pt) (acc : List ℕ), j ∈ (buildT (A := A) G D f d e Z acc).val.2 → (buildT (A := A) G D f d e Z acc).val.1.Named j ∨ j ∈ acc
  | 0, d, e, Z, acc, h => new_named h
  | f + 1, d, e, Z, acc, h => by
    unfold buildT at h ⊢
    simp only [val_bind] at h ⊢
    split at h
    · rename_i c
      rw [if_pos c]
      exact new_named h
    · rename_i c
      rw [if_neg c]
      rcases named_build f _ _ _ _ h with h | h
      · exact Or.inl (Or.inr (Or.inr h))
      rcases named_build f _ _ _ _ h with h | h
      · exact Or.inl (Or.inr (Or.inl h))
      rcases new_named h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h

theorem named_event (S : Silent A) (v : Ev) : ∀ (T : UTree A) (acc : List ℕ), j ∈ (T.eventT R τ₀ D v acc).val.2 → (T.eventT R τ₀ D v acc).val.1.Named j ∨ j ∈ acc
  | .leaf U, acc, h => by
    unfold UTree.eventT at h ⊢
    simp only [val_bind] at h ⊢
    split at h
    · rename_i c
      rw [if_pos c]
      exact names_mem (unit_event S v U) h
    · exact Or.inr h
  | .cross U lo hi, acc, h => by
    unfold UTree.eventT at h ⊢
    simp only [val_bind] at h ⊢
    split at h
    · rename_i c
      rw [if_pos c]
      rcases named_event S v hi _ h with h | h
      · exact Or.inl (Or.inr (Or.inr h))
      rcases named_event S v lo _ h with h | h
      · exact Or.inl (Or.inr (Or.inl h))
      rcases names_mem (unit_event S v U) h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · exact Or.inr h

theorem named_finish (S : Silent A) : ∀ (T : UTree A) (acc : List ℕ), j ∈ (T.finishT R τ₀ D acc).val.2 → (T.finishT R τ₀ D acc).val.1.Named j ∨ j ∈ acc
  | .leaf U, acc, h => by
    unfold UTree.finishT at h ⊢
    simp only [val_bind] at h ⊢
    split at h
    · exact Or.inr h
    · rename_i c
      rw [if_neg c]
      exact names_mem (unit_finish S U) h
  | .cross U lo hi, acc, h => by
    unfold UTree.finishT at h ⊢
    simp only [val_bind] at h ⊢
    split at h
    · exact Or.inr h
    · rename_i c
      rw [if_neg c]
      rcases named_finish S hi _ h with h | h
      · exact Or.inl (Or.inr (Or.inr h))
      rcases named_finish S lo _ h with h | h
      · exact Or.inl (Or.inr (Or.inl h))
      rcases names_mem (unit_finish S U) h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h

theorem named_renew (S : Silent A) : ∀ (T : UTree A) (acc : List ℕ), j ∈ (T.renewT D G acc).val.2 → (T.renewT D G acc).val.1.Named j ∨ j ∈ acc
  | .leaf U, acc, h => by
    unfold UTree.renewT at h ⊢
    simp only [val_bind] at h ⊢
    split at h
    · exact Or.inr h
    · rename_i c
      rw [if_neg c]
      split at h
      · rename_i c'
        rw [if_pos c']
        exact named_build _ _ _ _ _ h
      · rename_i c'
        rw [if_neg c']
        exact names_mem (unit_renew S U) h
  | .cross U lo hi, acc, h => by
    unfold UTree.renewT at h ⊢
    simp only [val_bind] at h ⊢
    split at h
    · exact Or.inr h
    · rename_i c
      rw [if_neg c]
      split at h
      · rename_i c'
        rw [if_pos c']
        rcases named_renew S hi _ h with h | h
        · exact Or.inl (Or.inr (Or.inr h))
        rcases named_renew S lo _ h with h | h
        · exact Or.inl (Or.inr (Or.inl h))
        rcases new_named h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · rename_i c'
        rw [if_neg c']
        rcases named_renew S hi _ h with h | h
        · exact Or.inl (Or.inr (Or.inr h))
        rcases named_renew S lo _ h with h | h
        · exact Or.inl (Or.inr (Or.inl h))
        rcases names_mem (unit_renew S U) h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h

/-- All names of the group. -/
theorem named_all : ∀ (T : UTree A) (acc : List ℕ), j ∈ (T.gatherT (fun _ => true) GView.all acc).val → T.Named j ∨ j ∈ acc
  | .leaf U, acc, h => names_mem (fun _ h => h) h
  | .cross U lo hi, acc, h => by
    rcases named_all hi _ h with h | h
    · exact Or.inl (Or.inr (Or.inr h))
    rcases named_all lo _ h with h | h
    · exact Or.inl (Or.inr (Or.inl h))
    rcases names_mem (U := U) (fun _ h => h) h with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h

/-- **A command of the group returns names of its terms.** -/
theorem act_named (S : Silent A) (s : UState A) (c : Cmd) (h : j ∈ (s.actT R D c).val.2) : (s.actT R D c).val.1.tree.Named j := by
  obtain ⟨G, t, st, τ⟩ := s
  have key : j ∈ (UState.actT R ⟨G, t, none, τ⟩ D c).val.2 → (UState.actT R ⟨G, t, none, τ⟩ D c).val.1.tree.Named j := by
    cases c with
    | event v => exact fun h => (named_event S v t [] h).resolve_right List.not_mem_nil
    | finish => exact fun h => (named_finish S t [] h).resolve_right List.not_mem_nil
    | renew => exact fun h => (named_renew S t [] h).resolve_right List.not_mem_nil
  cases st with
  | none => exact key h
  | some U => cases c <;> exact key h

end RangeLIS.Short.Clock
