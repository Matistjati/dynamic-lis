module

public import RangeLIS.BelowHalf.LeafTermDefs

/-!
# Range LIS with both operations below `√n`: the restart of a leaf finds its present points

**`mergeS_spec`**: if `present + outs = ins + base` as lists with repetitions, then `mergeS` gives the present points in the order of the columns. **`mergeS_cost`**: `Õ(1)` steps for each
point that is read, so `Õ(T ^ 2)` for a leaf and not `T` passes over `base`.

Why one pass is enough: both lists are sorted by the same total order and `outs` is contained in `ins + base`, so it is a sublist of it, and `lessS` takes away any sublist.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open Steps WaveLIS
open DynLIS.CubeOuter (lg)
open DynLIS.CubeOuter.O2 (msort_steps)

/-! ### Taking a sublist away -/

theorem lessS_spec : ∀ {A B : List Point}, B.Sublist A → ((lessS A B).val ++ B).Perm A ∧ (lessS A B).val.Sublist A
  | [], B, h => by
    rw [List.sublist_nil.1 h]
    exact ⟨.refl _, .refl _⟩
  | z :: A, [], _ => by
    simp only [lessS, val_bind, val_pure, List.append_nil]
    exact ⟨.refl _, .refl _⟩
  | z :: A, b :: B, h => by
    by_cases e : z = b
    · subst e
      obtain ⟨h1, h2⟩ := lessS_spec (List.cons_sublist_cons.1 h)
      simp only [lessS, val_bind, and_self, if_true]
      exact ⟨List.perm_middle.trans (h1.cons z), h2.cons z⟩
    · have e' : ¬ (z.1 = b.1 ∧ z.2 = b.2) := fun h => e (Prod.ext_iff.2 h)
      have h' : (b :: B).Sublist A := by
        cases h with
        | cons _ h => exact h
        | cons_cons _ h => exact absurd rfl e
      obtain ⟨h1, h2⟩ := lessS_spec h'
      simp only [lessS, val_bind, if_neg e', val_pure]
      exact ⟨h1.cons z, h2.cons_cons z⟩

theorem lessS_cost : ∀ A B : List Point, (lessS A B).cost ≤ A.length + 1
  | [], _ => by simp [lessS]
  | z :: A, [] => by simp [lessS]
  | z :: A, b :: B => by
    have h1 := lessS_cost A B
    have h2 := lessS_cost A (b :: B)
    simp only [lessS, cost_bind, cost_tick, List.length_cons]
    split_ifs
    · omega
    · simp only [cost_bind, cost_pure]; omega

/-! ### The order -/

/-- By column, then by height. -/
def LexR (p q : Point) : Prop := lexLe p q = true

theorem lexLe_trans (a b c : Point) : lexLe a b = true → lexLe b c = true → lexLe a c = true := by simp only [lexLe, decide_eq_true_eq]; omega

theorem lexLe_total (a b : Point) : (lexLe a b || lexLe b a) = true := by simp only [lexLe, Bool.or_eq_true, decide_eq_true_eq]; omega

theorem lexR_anti (p q : Point) (h : LexR p q) (h' : LexR q p) : p = q := by
  simp only [LexR, lexLe, decide_eq_true_eq] at h h'
  exact Prod.ext (by omega) (by omega)

instance : Std.Antisymm LexR := ⟨lexR_anti⟩

theorem lex_sorted (l : List Point) : (msort lexLe l.length l).1.Pairwise LexR := KP.msort_pairwise lexLe lexLe_trans lexLe_total _ _ le_rfl

theorem lex_of_sorted {X : List Point} (h : Sorted X) : X.Pairwise LexR := h.imp fun {p q} h => decide_eq_true (Or.inl h)

/-! ### The merge -/

/-- **The present points**, in the order of the columns. -/
theorem mergeS_spec {X base ins outs : List Point} (hX : Sorted X) (h : (X ++ outs).Perm (ins ++ base)) : (mergeS base ins outs).val = X := by
  simp only [mergeS, val_bind, val_appendL, val_lenL, val_ofPair]
  have pA := msort_perm lexLe (ins ++ base).length (ins ++ base)
  have pB := msort_perm lexLe outs.length outs
  have sA := lex_sorted (ins ++ base)
  have sB := lex_sorted outs
  set A := (msort lexLe (ins ++ base).length (ins ++ base)).1
  set B := (msort lexLe outs.length outs).1
  have all : (X ++ B).Perm A := (pB.append_left X).trans (h.trans pA.symm)
  have sub : B.Sublist A := List.sublist_of_subperm_of_pairwise (r := LexR) ((List.sublist_append_right X B).subperm.trans all.subperm) sB sA
  obtain ⟨h1, h2⟩ := lessS_spec sub
  have p : (lessS A B).val.Perm X := (List.perm_append_right_iff B).1 (h1.trans all.symm)
  exact List.Perm.eq_of_pairwise (fun a b _ _ => lexR_anti a b) (sA.sublist h2) (lex_of_sorted hX) p

/-- **The price**: `Õ(1)` for each point that is read. -/
theorem mergeS_cost {N : ℕ} (base ins outs : List Point) (h1 : ins.length + base.length ≤ N) (h2 : outs.length ≤ N) :
    (mergeS base ins outs).cost ≤ 7 + 3 * (ins.length + base.length + outs.length) + 4 * lg N * (ins.length + base.length + outs.length) := by
  simp only [mergeS, cost_bind, cost_appendL, cost_lenL, val_appendL, val_lenL, cost_ofPair, val_ofPair]
  have a := msort_steps (N := N) lexLe (ins ++ base).length (ins ++ base) (by rwa [List.length_append])
  have b := msort_steps (N := N) lexLe outs.length outs h2
  have c := lessS_cost (msort lexLe (ins ++ base).length (ins ++ base)).1 (msort lexLe outs.length outs).1
  rw [(msort_perm lexLe _ _).length_eq, List.length_append] at c
  rw [List.length_append] at a ⊢
  rw [Nat.mul_add (4 * lg N) (ins.length + base.length) outs.length]
  omega

end RangeLIS.BelowHalf.Frame
