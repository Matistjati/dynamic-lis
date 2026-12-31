import RangeLIS.Curve.CState

/-!
# What no command changes: the regions of the generations; and the family that is lent

**Paper:** `lem:regions`.

`Keeps s s'`: the numbers and the family are the same, and every generation of `s` is in `s'` with the same `Base`.  All programs of `CMake.lean` and `CStep.lean` keep, except that `exposeT` and `openT` set the family.  So after `k` commands the family is the last change (`fam_play`), and a generation has its region and date for ever (`base_play`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {A A' : Maker}

/-- Every generation stays, with its base. -/
def Bases (s s' : GroupSt T A A') : Prop := ∀ (i : ℕ) (x : GenRec T), s.gens[i]? = some x → ∃ x', s'.gens[i]? = some x' ∧ x'.b = x.b

def Keeps (s s' : GroupSt T A A') : Prop := s'.fam = s.fam ∧ Bases s s'

theorem Bases.refl (s : GroupSt T A A') : Bases s s := fun _ x h => ⟨x, h, rfl⟩
theorem Bases.trans {s s' s'' : GroupSt T A A'} (h : Bases s s') (h' : Bases s' s'') : Bases s s'' := fun i x hx => by
  obtain ⟨y, y1, y2⟩ := h i x hx
  obtain ⟨z, z1, z2⟩ := h' i y y1
  exact ⟨z, z1, z2.trans y2⟩

theorem Keeps.refl (s : GroupSt T A A') : Keeps s s := ⟨rfl, .refl s⟩
theorem Keeps.trans {s s' s'' : GroupSt T A A'} (h : Keeps s s') (h' : Keeps s' s'') : Keeps s s'' := ⟨h'.1.trans h.1, h.2.trans h'.2⟩

/-- The same generations. -/
theorem Keeps.same {s s' : GroupSt T A A'} (h : s'.fam = s.fam) (h' : s'.gens = s.gens) : Keeps s s' := ⟨h, fun _ x hx => ⟨x, by rw [h']; exact hx, rfl⟩⟩

/-- One generation more. -/
theorem Keeps.push {s s' : GroupSt T A A'} (y : GenRec T) (h : s'.fam = s.fam) (h' : s'.gens = s.gens.push y) : Keeps s s' := ⟨h, fun i x hx => ⟨x, by
  have hi := (Array.getElem?_eq_some_iff.1 hx).1
  rw [h', Array.getElem?_push, if_neg (by omega)]; exact hx, rfl⟩⟩

/-- One generation written again, with its base. -/
theorem Keeps.write {s s' : GroupSt T A A'} {j : ℕ} {y y' : GenRec T} (hy : s.gens[j]? = some y) (hb : y'.b = y.b) (h : s'.fam = s.fam) (h' : s'.gens = s.gens.setIfInBounds j y') : Keeps s s' := ⟨h, fun i x hx => by
  rw [h', Array.getElem?_setIfInBounds]
  by_cases e : j = i
  · subst e
    obtain rfl : y = x := Option.some.inj (hy.symm.trans hx)
    exact ⟨y', by rw [if_pos rfl, if_pos (Array.getElem?_eq_some_iff.1 hy).1], hb⟩
  · exact ⟨x, by rw [if_neg e]; exact hx, rfl⟩⟩

theorem bearT_keeps (P : Plan) (D : ℕ) (s : GroupSt T A A') : Keeps s (bearT P D s).val.2 := by
  unfold bearT
  by_cases h : P.dom.Small
  · simp only [h, if_true]; exact .push _ rfl rfl
  · simp only [h, if_false]; exact .push _ rfl rfl

theorem bornT_keeps (D : ℕ) : ∀ (L : List Plan) (s : GroupSt T A A'), Keeps s (bornT D L s).val.2
  | [], s => .refl s
  | P :: L, s => (bearT_keeps P D s).trans (bornT_keeps D L _)

theorem genEventT_keeps (D : ℕ) (v : Ev) (g : Gen) (s : GroupSt T A A') : Keeps s (genEventT D v g s).val := by
  unfold genEventT
  rcases h : s.gens[g.name]? with _ | ⟨b, _ | t, n⟩
  · exact .same rfl rfl
  · exact .same rfl rfl
  · refine .write h ?_ rfl rfl; rfl

theorem genCloseT_keeps (D : ℕ) (g : Gen) (s : GroupSt T A A') : Keeps s (genCloseT D g s).val := by
  unfold genCloseT
  rcases h : s.gens[g.name]? with _ | ⟨b, _ | t, n⟩
  · exact .same rfl rfl
  · exact .same rfl rfl
  · refine .write h ?_ rfl rfl; rfl

theorem eachT_keeps {α : Type} (f : α → GroupSt T A A' → Steps (GroupSt T A A')) (h : ∀ x s, Keeps s (f x s).val) : ∀ (L : List α) (s : GroupSt T A A'), Keeps s (eachT f L s).val
  | [], s => .refl s
  | x :: L, s => (h x s).trans (eachT_keeps f h L _)

theorem closesT_keeps (D : ℕ) : ∀ (L : List (Gen × List Plan)) (s : GroupSt T A A'), Keeps s (closesT D L s).val.2
  | [], s => .refl s
  | x :: L, s => ((genCloseT_keeps D x.1 s).trans (bornT_keeps D x.2 _)).trans (closesT_keeps D L _)

theorem startT_keeps (q : Lent) (f : Bool × ℕ) (D : ℕ) (g : Gen) (s : GroupSt T A A') : Keeps s (startT q f D g s).val := by
  unfold startT
  simp only [val_bind]
  rcases h : s.gens[g.name]? with _ | y
  · exact .refl s
  · refine .write h ?_ rfl rfl; rfl

theorem changeT_keeps (f : T.name.St → Steps T.name.St) (g : Gen) (s : GroupSt T A A') : Keeps s (changeT f g s).val := by
  unfold changeT
  rcases h : s.gens[g.name]? with _ | ⟨b, t, _ | n⟩
  · exact .refl s
  · exact .refl s
  · refine .write h ?_ rfl rfl; rfl

theorem eventT_keeps (q : Lent) (D : ℕ) (v : Ev) (s : GroupSt T A A') : Keeps s (eventT q D v s).val := by
  unfold eventT
  simp only [val_bind]
  split
  on_goal 2 => refine Keeps.trans ?_ (eachT_keeps _ (startT_keeps q _ D) _ _)
  all_goals
    refine Keeps.trans ?_ (eachT_keeps _ (fun g s' => changeT_keeps _ g s') _ _)
    refine Keeps.trans (Keeps.trans ?_ (closesT_keeps D _ _)) (.same rfl rfl)
    exact Keeps.trans (.same rfl rfl) (eachT_keeps _ (genEventT_keeps D v) _ _)

theorem exposeT_keeps (q : Lent) (D : ℕ) (L : List Shift) (s : GroupSt T A A') : (exposeT q D L s).val.fam = some (true, D) ∧ Bases s (exposeT q D L s).val := by
  have b : Bases s { s with fam := some (true, D) } := fun _ x hx => ⟨x, hx, rfl⟩
  unfold exposeT
  split
  · simp only [val_bind]
    have h := eachT_keeps (fun g s' => do
      let l ← (dealT s L).val.1.get g.name
      changeT (T.name.set (s'.ask q) g D (l.getD [])) g s') (fun g s' => changeT_keeps _ g s') (dealT s L).val.2 { s with fam := some (true, D) }
    exact ⟨h.1, b.trans h.2⟩
  · simp only [val_bind]
    have h := eachT_keeps (startT (T := T) (A := A) (A' := A') q (true, D) D) (startT_keeps q _ D) ((T.log.kit s.logs).all D).val { s with fam := some (true, D) }
    exact ⟨h.1, b.trans h.2⟩

/-! ### A life -/

variable {B : ℕ} {N : Num} {W : Truth} {r : Script (composeMake T B N A A')}

theorem play_cmd {m D : ℕ} {c : Cmd (composeMake T B N A A').Cap} (h : r.cs[m]? = some (D, c)) : r.play W.seed (m + 1) = (actT (r.Q (m + 1)) (r.play W.seed m) D c).val := by
  rw [Script.play]; simp only [h]; rfl

theorem play_none {m : ℕ} (h : r.cs[m]? = none) : r.play W.seed (m + 1) = r.play W.seed m := by
  rw [Script.play]; simp only [h]

theorem starts_succ {A : Maker} (r : Script A) {m D : ℕ} {c : Cmd A.Cap} (h : r.cs[m]? = some (D, c)) : r.starts (m + 1) = r.starts m ++ if c.change then [D] else [] := by
  unfold Script.starts
  rw [List.take_add_one, h, Option.toList_some, List.filter_append, List.map_append]
  cases hc : c.change <;> simp [hc]

/-- **One command**: the bases stay. -/
theorem base_step (m : ℕ) : Bases (r.play W.seed m) (r.play W.seed (m + 1)) := by
  rcases h : r.cs[m]? with _ | ⟨D, c⟩
  · rw [play_none h]; exact .refl _
  · rw [play_cmd h]
    cases c with
    | event v => exact (eventT_keeps _ D v _).2
    | expose L => exact (exposeT_keeps _ D L _).2
    | open_ C V => exact fun _ x hx => ⟨x, hx, rfl⟩

/-- **A generation has its region and its date for ever.** -/
theorem base_play {m m' : ℕ} (h : m ≤ m') : Bases (r.play W.seed m) (r.play W.seed m') := by
  induction m', h using Nat.le_induction with
  | base => exact .refl _
  | succ k _ ih => exact ih.trans (base_step k)

theorem birthT_fam (N : Num) (sd : Seed) (I : Place) (Z : List WaveLIS.Point) : (birthT (T := T) (A := A) (A' := A') N sd I Z).val.fam = none := by
  unfold birthT
  simp only [val_bind, val_pure]
  exact (bornT_keeps _ _ _).1

/-- **The family that the state knows is the last change**, with its kind and its date. -/
theorem fam_play (hφ : ∀ (m D : ℕ) (c : Cmd (composeMake T B N A A').Cap), r.cs[m]? = some (D, c) → (∀ L, c = Cmd.expose L → r.φ.real = true) ∧ ∀ C V, c = Cmd.open_ C V → r.φ.real = false) : ∀ k, (r.play W.seed k).fam = (r.starts k).getLast?.map fun π => (r.φ.real, π)
  | 0 => by
    have e : r.starts 0 = [] := by simp [Script.starts]
    rw [e]; exact birthT_fam ..
  | k + 1 => by
    have ih := fam_play hφ k
    rcases h : r.cs[k]? with _ | ⟨D, c⟩
    · have e : r.starts (k + 1) = r.starts k := by unfold Script.starts; rw [List.take_add_one, h]; simp
      rw [play_none h, e]; exact ih
    · rw [play_cmd h, starts_succ r h]
      cases c with
      | event v =>
        rw [show (if (Cmd.event v : Cmd (composeMake T B N A A').Cap).change then [D] else []) = [] from rfl, List.append_nil, ← ih]
        exact (eventT_keeps _ D v _).1
      | expose L =>
        rw [show (if (Cmd.expose L : Cmd (composeMake T B N A A').Cap).change then [D] else []) = [D] from rfl, List.getLast?_append, (hφ k D _ h).1 L rfl]
        exact (exposeT_keeps _ D L _).1
      | open_ C V =>
        rw [show (if (Cmd.open_ C V : Cmd (composeMake T B N A A').Cap).change then [D] else []) = [D] from rfl, List.getLast?_append, (hφ k D _ h).2 C V rfl]
        rfl

/-- For a right life. -/
theorem fam_right {Z : Spec (composeMake T B N A A')} {S κ₀ : ℕ} (hr : r.Right Z W S κ₀) (k : ℕ) : (r.play W.seed k).fam = (r.starts k).getLast?.map fun π => (r.φ.real, π) :=
  fam_play (fun m D c h => ⟨fun L e => (hr.exposed m D L (by rw [h, e])).1, fun C V e => (hr.opened m D C V (by rw [h, e])).1⟩) k

end RangeLIS.Curve.Ind.Comp
