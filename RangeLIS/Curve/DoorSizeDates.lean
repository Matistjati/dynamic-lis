import RangeLIS.Curve.CInvK

/-!
# The size of the stored numbers, part 9: the dates in the state of a group

**Paper:** `sec:formal`, "The size of the numbers".

`fam` (the date of the present family) and `opens` (the dates of the openings) hold only dates of commands.  This is a fact about the text of the program, for all tools: **`play_dates`**.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps
open RangeLIS.PaperText.Below (Ev bits)
open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Comp

variable {T : Tools} {A A' : Maker}

/-- The same family and the same openings. -/
def Same (s s' : GroupSt T A A') : Prop := s'.fam = s.fam ∧ s'.opens = s.opens

theorem Same.trans {s s' s'' : GroupSt T A A'} (h : Same s s') (h' : Same s' s'') : Same s s'' := ⟨h'.1.trans h.1, h'.2.trans h.2⟩

theorem same_each {α : Type} (f : α → GroupSt T A A' → Steps (GroupSt T A A')) (hf : ∀ x s, Same s (f x s).val) : ∀ (L : List α) (s : GroupSt T A A'), Same s (eachT f L s).val
  | [], _ => ⟨rfl, rfl⟩
  | x :: L, s => (hf x s).trans (same_each f hf L (f x s).val)

theorem same_bear (P : Plan) (D : ℕ) (s : GroupSt T A A') : Same s (bearT P D s).val.2 := by
  unfold bearT
  dsimp only
  split_ifs <;> exact ⟨rfl, rfl⟩

theorem same_born (D : ℕ) : ∀ (L : List Plan) (s : GroupSt T A A'), Same s (bornT D L s).val.2
  | [], _ => ⟨rfl, rfl⟩
  | P :: L, s => (same_bear P D s).trans (same_born D L (bearT P D s).val.2)

theorem same_closes (D : ℕ) : ∀ (L : List (Gen × List Plan)) (s : GroupSt T A A'), Same s (closesT D L s).val.2
  | [], _ => ⟨rfl, rfl⟩
  | x :: L, s => by
    have a : Same s (genCloseT D x.1 s).val := (genCloseT_size D x.1 s).2.2.2
    exact (a.trans (same_born D x.2 _)).trans (same_closes D L _)

theorem same_event (q : Lent) (D : ℕ) (v : Ev) (s : GroupSt T A A') : Same s (eventT q D v s).val := by
  unfold eventT
  simp only [val_bind]
  set r := (T.log.event s.fx D v s.logs).val
  have a : Same s (eachT (genEventT D v) r.2.1 { s with logs := r.1, clock := s.clock + 1 }).val :=
    Same.trans (s' := { s with logs := r.1, clock := s.clock + 1 }) ⟨rfl, rfl⟩ (same_each _ (fun g s => (genEventT_size D v g s).2.2.2) _ _)
  set s₁ := (eachT (genEventT D v) r.2.1 { s with logs := r.1, clock := s.clock + 1 }).val
  have b := a.trans (same_closes D r.2.2 s₁)
  set u := (closesT D r.2.2 s₁).val
  have c : Same s { u.2 with logs := (T.log.put u.1 u.2.logs).val } := b
  have d := c.trans (same_each (fun g s' => Comp.changeT (T.name.move (s'.ask q) g D v) g s') (fun g s' => (changeT_named _ g s').2.2.2.2.2.2) (staysT r.2.2 r.2.1).val _)
  set s₃ := (eachT (fun g s' => Comp.changeT (T.name.move (s'.ask q) g D v) g s') (staysT r.2.2 r.2.1).val { u.2 with logs := (T.log.put u.1 u.2.logs).val }).val
  rcases hf : s₃.fam with _ | f
  · exact d
  · exact d.trans (same_each _ (fun g s' => (startT_named q f D g s').2.2.2.2.2.2) _ _)

/-- The dates are at most `d`. -/
def DatesIn (d : ℕ) (s : GroupSt T A A') : Prop := (∀ f ∈ s.fam, f.2 ≤ d) ∧ ∀ o ∈ s.opens.toList, o.1 ≤ d

theorem DatesIn.same {d : ℕ} {s s' : GroupSt T A A'} (h : DatesIn d s) (e : Same s s') : DatesIn d s' := by unfold DatesIn; rw [e.1, e.2]; exact h

theorem act_dates {d D : ℕ} (hD : D ≤ d) (q : Lent) (c : Cmd Took) {s : GroupSt T A A'} (h : DatesIn d s) : DatesIn d (actT q s D c).val := by
  cases c with
  | event v => exact h.same (same_event q D v s)
  | expose L =>
    refine DatesIn.same (s := { s with fam := some (true, D) }) ⟨fun f hf => ?_, h.2⟩ (exposeT_named q D L s).2.2.2.2.2.2
    cases hf; exact hD
  | open_ C V =>
    refine ⟨fun f hf => ?_, fun o ho => ?_⟩
    · cases hf; exact hD
    · have ho : o ∈ (s.opens.push (D, C, V)).toList := ho
      rw [Array.toList_push] at ho
      rcases List.mem_append.1 ho with ho | ho
      · exact h.2 o ho
      · rw [List.mem_singleton.1 ho]; exact hD

/-- **All dates of `fam` and `opens`.** -/
theorem play_dates {B : ℕ} {N : Ind.Num} (r : Script (composeMake T B N A A')) (sd : Seed) {d : ℕ} (hd : ∀ c ∈ r.cs, c.1 ≤ d) : ∀ k, DatesIn (T := T) (A := A) (A' := A') d (r.play sd k)
  | 0 => by
    have a := same_born r.I.D₀ (T.log.birth ⟨N, sd, bits sd.n, r.I⟩ r.Z).val.2 (⟨⟨N, sd, bits sd.n, r.I⟩, 0, (T.log.birth ⟨N, sd, bits sd.n, r.I⟩ r.Z).val.1, #[], #[], none, #[]⟩ : GroupSt T A A')
    have z : DatesIn d (⟨⟨N, sd, bits sd.n, r.I⟩, 0, (T.log.birth ⟨N, sd, bits sd.n, r.I⟩ r.Z).val.1, #[], #[], none, #[]⟩ : GroupSt T A A') := ⟨fun f hf => by simp at hf, fun o ho => by simp at ho⟩
    show DatesIn d (Comp.birthT (T := T) (A := A) (A' := A') N sd r.I r.Z).val
    rw [birthT_val]
    exact z.same a
  | k + 1 => by
    have ih := play_dates r sd hd k
    rw [Script.play]
    split
    · next c h => exact act_dates (hd c (List.mem_of_getElem? h)) _ c.2 ih
    · exact ih

end RangeLIS.Curve.Size
