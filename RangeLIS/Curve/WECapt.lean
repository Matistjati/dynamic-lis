import RangeLIS.Curve.CSense
import RangeLIS.Curve.WDPart

/-!
# The composition uses the programs of the capture and of the desk

**Paper:** `thm:levels`.

`Captures`, `Desks`: what `capture_part` and `desk_part` ask of a step.  For `Comp.compose T B` both hold for every list `T` of tools: all fields are `rfl`, except that the state keeps the size of the file (`fx_play`: no command changes `GroupSt.fx`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {A A' : Maker}

/-! ### No command changes what the group has been told at its birth -/

theorem bearT_fx (P : Plan) (D : ℕ) (s : GroupSt T A A') : (bearT P D s).val.2.fx = s.fx := by
  unfold bearT
  by_cases h : P.dom.Small <;> · simp only [h, if_true, if_false]; rfl

theorem bornT_fx (D : ℕ) : ∀ (L : List Plan) (s : GroupSt T A A'), (bornT D L s).val.2.fx = s.fx
  | [], _ => rfl
  | P :: L, s => (bornT_fx D L (bearT P D s).val.2).trans (bearT_fx P D s)

theorem genEventT_fx (D : ℕ) (v : Ev) (g : Gen) (s : GroupSt T A A') : (genEventT D v g s).val.fx = s.fx := by
  unfold genEventT
  rcases s.gens[g.name]? with _ | ⟨b, _ | t, n⟩ <;> rfl

theorem genCloseT_fx (D : ℕ) (g : Gen) (s : GroupSt T A A') : (genCloseT D g s).val.fx = s.fx := by
  unfold genCloseT
  rcases s.gens[g.name]? with _ | ⟨b, _ | t, n⟩ <;> rfl

theorem eachT_fx {α : Type} (f : α → GroupSt T A A' → Steps (GroupSt T A A')) (h : ∀ x s, (f x s).val.fx = s.fx) : ∀ (L : List α) (s : GroupSt T A A'), (eachT f L s).val.fx = s.fx
  | [], _ => rfl
  | x :: L, s => (eachT_fx f h L (f x s).val).trans (h x s)

theorem closesT_fx (D : ℕ) : ∀ (L : List (Gen × List Plan)) (s : GroupSt T A A'), (closesT D L s).val.2.fx = s.fx
  | [], _ => rfl
  | x :: L, s => ((closesT_fx D L _).trans (bornT_fx D x.2 _)).trans (genCloseT_fx D x.1 s)

theorem startT_fx (q : Lent) (f : Bool × ℕ) (D : ℕ) (g : Gen) (s : GroupSt T A A') : (startT q f D g s).val.fx = s.fx := by
  unfold startT
  simp only [val_bind]
  rcases s.gens[g.name]? with _ | y <;> rfl

theorem changeT_fx (f : T.name.St → Steps T.name.St) (g : Gen) (s : GroupSt T A A') : (changeT f g s).val.fx = s.fx := by
  unfold changeT
  rcases s.gens[g.name]? with _ | ⟨b, t, _ | n⟩ <;> rfl

theorem eventT_fx (q : Lent) (D : ℕ) (v : Ev) (s : GroupSt T A A') : (eventT q D v s).val.fx = s.fx := by
  unfold eventT
  simp only [val_bind]
  split
  on_goal 2 => refine (eachT_fx _ (startT_fx q _ D) _ _).trans ?_
  all_goals
    refine (eachT_fx _ (fun g s' => changeT_fx _ g s') _ _).trans ?_
    exact (closesT_fx D _ _).trans (eachT_fx _ (genEventT_fx D v) _ _)

theorem exposeT_fx (q : Lent) (D : ℕ) (L : List Shift) (s : GroupSt T A A') : (exposeT q D L s).val.fx = s.fx := by
  unfold exposeT
  split
  · simp only [val_bind]
    have h := eachT_fx (T := T) (A := A) (A' := A') (fun g s' => do
      let l ← (dealT s L).val.1.get g.name
      changeT (T.name.set (s'.ask q) g D (l.getD [])) g s') (fun g s' => changeT_fx _ g s') (dealT s L).val.2 { s with fam := some (true, D) }
    have e : ({ s with fam := some (true, D) } : GroupSt T A A').fx = s.fx := rfl
    rw [← e]
    exact h
  · simp only [val_bind]
    have h := eachT_fx (startT (T := T) (A := A) (A' := A') q (true, D) D) (startT_fx q _ D) ((T.log.kit s.logs).all D).val { s with fam := some (true, D) }
    have e : ({ s with fam := some (true, D) } : GroupSt T A A').fx = s.fx := rfl
    rw [← e]
    exact h

theorem birthT_seed (N : Num) (sd : Seed) (I : Place) (Z : List WaveLIS.Point) : (birthT (T := T) (A := A) (A' := A') N sd I Z).val.fx.sd = sd := by
  unfold birthT
  simp only [val_bind]
  generalize (clogT _ _ 0 1).val = b
  generalize h : T.log.birth ⟨N, sd, b, I⟩ Z = l
  change (bornT I.D₀ l.val.2 (⟨⟨N, sd, b, I⟩, 0, l.val.1, #[], #[], none, #[]⟩ : GroupSt T A A')).val.2.fx.sd = sd
  rw [bornT_fx]

variable {B : ℕ} {N : Num}

theorem fx_succ (r : Script (composeMake T B N A A')) (sd : Seed) (k : ℕ) : GroupSt.fx (r.play sd (k + 1)) = GroupSt.fx (r.play sd k) := by
  rw [Script.play]
  rcases r.cs[k]? with _ | ⟨D, c⟩
  · rfl
  · cases c with
    | event v => exact eventT_fx _ D v _
    | open_ C V => rfl
    | expose L => exact exposeT_fx _ D L _

/-- **The state knows its place and its seed.** -/
theorem fx_play (r : Script (composeMake T B N A A')) (sd : Seed) : ∀ k, GroupSt.fx (r.play sd k) = GroupSt.fx (r.play sd 0)
  | 0 => rfl
  | k + 1 => (fx_succ r sd k).trans (fx_play r sd k)

theorem size_compose (r : Script (composeMake T B N A A')) (sd : Seed) (k : ℕ) : (GroupSt.fx (r.play sd k)).sd.n = sd.n :=
  (congrArg (fun f : Fix => f.sd.n) (fx_play r sd k)).trans (congrArg Seed.n (birthT_seed N sd r.I r.Z))

/-- **The composition captures with `captureT`.** -/
def captures_compose (T : Tools) (B : ℕ) : Captures (compose T B) (sense T B) where
  took c := c
  size s := (GroupSt.fx s).sd.n
  size_play {N A A'} r sd k := size_compose (T := T) (B := B) (N := N) (A := A) (A' := A') r sd k
  capture _ _ := ⟨rfl, rfl⟩
  block _ := rfl
  slot _ := rfl
  seat _ := rfl
  means _ _ _ _ _ _ := rfl

/-- **The composition reads its searches with the desk of P3.** -/
theorem desks_compose (T : Tools) (B : ℕ) : Desks B (compose T B) := ⟨fun _ _ _ _ => rfl⟩

end RangeLIS.Curve.Ind.Comp
