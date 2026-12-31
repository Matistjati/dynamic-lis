import RangeLIS.Short.TimeBill

/-!
# Short proof, the bill: what was built at the birth of the group, and later

**Paper:** `lem:suspend`.

The birth of a group is paid by its parent, and everything later by the events and the periods.  So the two must be separated: **`born_split`**: the list of all that was ever built contains the list of what was built at the birth; the rest is `new`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

variable {τ D k : ℕ} {W : Truth} {r : Life} {G : Given}

/-- What a job is at its birth. -/
def Job.key (J : Job) : Kind × Given := (J.kind, J.life.G)

variable (β : Kind × Given → ℕ)

def keys (Js : List Job) : ℕ := (Js.map fun J => β J.key).sum
def Part.keys (U : Part) : ℕ := Clock.keys β (U.jobs 0)

variable {β}

theorem keys_append (A B : List Job) : keys β (A ++ B) = keys β A + keys β B := by unfold keys; rw [List.map_append, List.sum_append]

theorem part_keys (U : Part) : keys β (U.jobs D) = U.keys β := by unfold Part.keys Part.jobs keys; cases U.sus <;> rfl

theorem keys_none {U : Part} (h : U.sus = none) : U.keys β = β (U.kind, U.G) := by unfold Part.keys Part.jobs keys; rw [h]; simp [Job.key]
theorem keys_some {U : Part} {f : Fix} (h : U.sus = some f) : U.keys β = β (U.kind, U.G) + β (U.fixKind, f.G) := by unfold Part.keys Part.jobs keys; rw [h]; simp [Job.key]

theorem event_keys {R : Rule} {v : Ev} (U : Part) : U.keys β ≤ (U.event R τ D v).keys β := by
  unfold Part.event
  cases h : U.sus with
  | some f => dsimp only; rw [keys_some h, keys_some rfl]; exact le_rfl
  | none =>
    dsimp only; rw [keys_none h]; split_ifs
    · unfold Part.suspend; rw [keys_some rfl]; exact Nat.le_add_right _ _
    · rw [keys_none rfl]

theorem finish_keys {R : Rule} (U : Part) : U.keys β ≤ (U.finish R τ D).keys β := by
  unfold Part.finish; dsimp only
  by_cases q : U.sus.isNone ∧ R.tired U.age U.G.x
  · rw [ite_eq_left q, keys_none (Option.isNone_iff_eq_none.1 q.1)]
    unfold Part.suspend; dsimp only; rw [keys_some rfl]; exact Nat.le_add_right _ _
  · rw [ite_eq_right q]
    cases h : U.sus with
    | some f => dsimp only; rw [keys_some h, keys_some rfl]; exact le_rfl
    | none =>
      dsimp only; split_ifs
      · exact le_rfl
      · rw [keys_none h]; exact (keys_none (U := { U with cs := U.cs ++ [(D, .finish)], sus := none }) rfl).ge

theorem renew_keys (U : Part) (h : U.sus = none) : (U.renew D).keys β = U.keys β := by
  unfold Part.renew; split_ifs
  · rfl
  · rw [keys_none h]; exact keys_none (U := { U with cs := U.cs ++ [(D, .renew)], k := 0 }) h

theorem tree_event_keys {R : Rule} {v : Ev} : ∀ t : Tree, t.sum (Part.keys β) ≤ (t.event R τ D v).sum (Part.keys β)
  | .leaf U => by unfold Tree.event; split_ifs <;> simp only [Tree.sum_leaf, event_keys, le_refl]
  | .cross U lo hi => by
    unfold Tree.event; split_ifs
    · simp only [Tree.sum_cross]; exact Nat.add_le_add (event_keys U) (Nat.add_le_add (tree_event_keys lo) (tree_event_keys hi))
    · exact le_rfl

theorem tree_finish_keys {R : Rule} : ∀ t : Tree, t.sum (Part.keys β) ≤ (t.finish R τ D).sum (Part.keys β)
  | .leaf U => by unfold Tree.finish; simp only [Tree.sum_leaf, finish_keys]
  | .cross U lo hi => by unfold Tree.finish; simp only [Tree.sum_cross]; exact Nat.add_le_add (finish_keys U) (Nat.add_le_add (tree_finish_keys lo) (tree_finish_keys hi))

theorem deads_keys (U : Part) (Us : List Part) : keys β (deads D (U :: Us)) = (if U.sus.isSome then U.keys β else 0) + keys β (deads D Us) := by
  rw [deads_cons, keys_append]; split_ifs
  · rw [part_keys]
  · rfl

theorem tree_renew_keys : ∀ t : Tree, t.sum (Part.keys β) ≤ keys β (deads D t.parts) + (t.renew D G).sum (Part.keys β)
  | .leaf U => by
    show _ ≤ keys β (deads D [U]) + _
    rw [deads_keys, Tree.sum_leaf]
    unfold Tree.renew
    cases h : U.sus with
    | none => rw [Tree.sum_leaf, renew_keys U h]; exact Nat.le_add_left _ _
    | some q => simp only [Option.isSome_some, if_true]; omega
  | .cross U lo hi => by
    have i := tree_renew_keys lo
    have i' := tree_renew_keys hi
    show _ ≤ keys β (deads D (U :: (lo.parts ++ hi.parts))) + _
    rw [deads_keys, deads_append, keys_append]
    unfold Tree.renew
    rw [Tree.sum_cross, Tree.sum_cross]
    have k : U.keys β ≤ (if U.sus.isSome then U.keys β else 0) + (Tree.recross D G U).keys β := by
      unfold Tree.recross
      cases h : U.sus with
      | none => dsimp only; rw [renew_keys U h]; exact Nat.le_add_left _ _
      | some q => simp only [Option.isSome_some, if_true]; exact Nat.le_add_right _ _
    omega

theorem jobs_keys (s : State) (D : ℕ) : keys β (s.jobs D) = keys β s.old + s.tree.sum (Part.keys β) + (s.start.toList.map (Part.keys β)).sum := by
  have key : ∀ Us : List Part, keys β (Us.flatMap fun U => U.jobs D) = (Us.map (Part.keys β)).sum := by
    intro Us
    induction Us with
    | nil => rfl
    | cons U Us ih => rw [List.flatMap_cons, keys_append, List.map_cons, List.sum_cons, part_keys, ih]
  unfold State.jobs State.parts Tree.sum
  rw [keys_append, key, List.map_append, List.sum_append, Nat.add_assoc]

theorem step_keys (R : Rule) (s : State) (c : ℕ × Cmd) (D D' : ℕ) : keys β (s.jobs D) ≤ keys β ((s.step R G c).jobs D') := by
  rw [jobs_keys, jobs_keys]
  obtain ⟨d, c⟩ := c
  cases c with
  | event v =>
    refine Nat.add_le_add (Nat.add_le_add_left (tree_event_keys _) _) ?_
    show _ ≤ ((s.start.map _).toList.map _).sum
    cases s.start with
    | none => exact le_rfl
    | some U => simpa using event_keys U
  | finish =>
    refine Nat.add_le_add (Nat.add_le_add_left (tree_finish_keys _) _) ?_
    show _ ≤ ((s.start.map _).toList.map _).sum
    cases s.start with
    | none => exact le_rfl
    | some U => simpa using finish_keys U
  | renew =>
    show _ ≤ keys β (s.old ++ deads d (s.tree.parts ++ s.start.toList)) + (s.tree.renew d G).sum _ + ((s.start.map (State.restart G d)).toList.map (Part.keys β)).sum
    rw [keys_append, deads_append, keys_append]
    have t := tree_renew_keys (β := β) (D := d) (G := G) s.tree
    have b : (s.start.toList.map (Part.keys β)).sum ≤ keys β (deads d s.start.toList) + ((s.start.map (State.restart G d)).toList.map (Part.keys β)).sum := by
      cases s.start with
      | none => exact Nat.zero_le _
      | some U =>
        simp only [Option.map_some, Option.toList_some, List.map_singleton, List.sum_singleton]
        rw [deads_keys]
        unfold State.restart
        cases h : U.sus with
        | none => dsimp only; rw [renew_keys U h]; exact Nat.le_add_left _ _
        | some q => simp only [Option.isSome_some, if_true]; omega
    omega

/-- **What was built at the birth stays in the list**; the rest was built later. -/
theorem born_split (R : Rule) (r : Life) (k D : ℕ) : ∃ new : List (Kind × Given), (((clock R r k).jobs D).map Job.key).Perm ((((clock R r 0).jobs D).map Job.key) ++ new) := by
  classical
  have mono : ∀ (β : Kind × Given → ℕ) k, keys β ((clock R r 0).jobs D) ≤ keys β ((clock R r k).jobs D) := by
    intro β k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      refine ih.trans ?_
      cases hc : r.cs[k]? with
      | some c => rw [clock_succ hc]; exact step_keys R _ c D D
      | none => unfold clock; rw [List.take_add_one, hc]; simp
  have sub : (((clock R r 0).jobs D).map Job.key).Subperm (((clock R r k).jobs D).map Job.key) := by
    rw [List.subperm_iff_count]
    intro a
    have := mono (fun x => if x = a then 1 else 0) k
    have e : ∀ Js : List Job, keys (fun x => if x = a then 1 else 0) Js = (Js.map Job.key).count a := by
      intro Js
      induction Js with
      | nil => rfl
      | cons J Js ih =>
        rw [List.map_cons, List.count_cons, ← ih]
        unfold keys; rw [List.map_cons, List.sum_cons, Nat.add_comm]
        by_cases q : J.key = a <;> simp [q]
    rwa [e, e] at this
  obtain ⟨l, h1, h2⟩ := sub
  exact ⟨_, ((List.Sublist.exists_perm_append h2).choose_spec).trans (h1.append_right _)⟩

end RangeLIS.Short.Clock
