import RangeLIS.Curve.USLab

/-!
# The searches of a state know whether the names are real

**Paper:** `lem:row-screen`, `cor:row-long`.

`real_play`: in every state of a life, every generation that has searches has `real = r.φ.real`; `CallCosts.move` needs it for artificial names, where `moveT` does nothing.  `Calls` (USLab.lean) speaks only of generations that have searches by its rules, so this is a small invariant of the program text: `Keeps b s`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp

variable {T₀ : Tools} {B : ℕ} {A A' : Maker} {b : Bool}

/-- All searches of the state, and its family, have the flag `b`. -/
def Keeps (b : Bool) (s : GroupSt (withNames T₀ B) A A') : Prop := (∀ (i : ℕ) (x : GenRec (withNames T₀ B)) (n : St), s.gens[i]? = some x → x.names = some n → n.real = b) ∧ ∀ f, s.fam = some f → f.1 = b

variable {s : GroupSt (withNames T₀ B) A A'}

theorem Keeps.write (h : Keeps b s) {i : ℕ} {x : GenRec (withNames T₀ B)} (hx : ∀ n : St, x.names = some n → n.real = b) : Keeps b { s with gens := s.gens.setIfInBounds i x } := by
  refine ⟨fun j y n hy hn => ?_, h.2⟩
  have hy : (s.gens.setIfInBounds i x)[j]? = some y := hy
  rw [Array.getElem?_setIfInBounds] at hy
  split_ifs at hy with c d
  · obtain rfl := Option.some.inj hy; exact hx n hn
  · exact h.1 j y n hy hn

theorem Keeps.push (h : Keeps b s) {x : GenRec (withNames T₀ B)} (hx : x.names = none) : Keeps b { s with gens := s.gens.push x } := by
  refine ⟨fun j y n hy hn => ?_, h.2⟩
  have hy : (s.gens.push x)[j]? = some y := hy
  rw [Array.getElem?_push] at hy
  split_ifs at hy with c
  · obtain rfl := Option.some.inj hy; rw [hx] at hn; cases hn
  · exact h.1 j y n hy hn

theorem Keeps.each {α : Type} {f : α → GroupSt (withNames T₀ B) A A' → Steps (GroupSt (withNames T₀ B) A A')} (hf : ∀ x s, Keeps b s → Keeps b (f x s).val) : ∀ (L : List α) {s}, Keeps b s → Keeps b (eachT f L s).val
  | [], _, h => h
  | x :: L, s, h => Keeps.each hf L (hf x s h)

theorem Keeps.bear (P : Plan) (D : ℕ) (h : Keeps b s) : Keeps b (bearT P D s).val.2 := by
  unfold bearT
  split_ifs with c
  · exact ⟨(h.push (x := ⟨_, some _, none⟩) rfl).1, h.2⟩
  · exact ⟨(h.push (x := ⟨_, none, none⟩) rfl).1, h.2⟩

theorem Keeps.born (D : ℕ) : ∀ (L : List Plan) {s : GroupSt (withNames T₀ B) A A'}, Keeps b s → Keeps b (bornT D L s).val.2
  | [], _, h => h
  | P :: L, _, h => Keeps.born D L (h.bear P D)

theorem Keeps.genEvent (D : ℕ) (v : Ev) (g : Gen) (s : GroupSt (withNames T₀ B) A A') (h : Keeps b s) : Keeps b (genEventT D v g s).val := by
  unfold genEventT
  split
  · rename_i bb t n e
    exact ⟨(h.write (i := g.name) (x := ⟨bb, some ((withNames T₀ B).small.event s.fx D v t).val.1, n⟩) fun n' hn => h.1 _ ⟨bb, some t, n⟩ n' e hn).1, h.2⟩
  · exact ⟨h.1, h.2⟩

theorem Keeps.genClose (D : ℕ) (g : Gen) (s : GroupSt (withNames T₀ B) A A') (h : Keeps b s) : Keeps b (genCloseT D g s).val := by
  unfold genCloseT
  split
  · rename_i bb t n e
    exact ⟨(h.write (i := g.name) (x := ⟨bb, some ((withNames T₀ B).small.close s.fx D t).val.1, n⟩) fun n' hn => h.1 _ ⟨bb, some t, n⟩ n' e hn).1, h.2⟩
  · exact ⟨h.1, h.2⟩

theorem Keeps.closes (D : ℕ) : ∀ (L : List (Gen × List Plan)) {s : GroupSt (withNames T₀ B) A A'}, Keeps b s → Keeps b (closesT D L s).val.2
  | [], _, h => h
  | x :: L, s, h => Keeps.closes D L (Keeps.born D x.2 (Keeps.genClose D x.1 s h))

theorem Keeps.change {f : St → Steps St} (hf : ∀ n, n.real = b → (f n).val.real = b) (g : Gen) (s : GroupSt (withNames T₀ B) A A') (h : Keeps b s) : Keeps b (Comp.changeT (T := withNames T₀ B) f g s).val := by
  unfold Comp.changeT
  split
  · rename_i bb t n e
    refine h.write (i := g.name) (x := ⟨bb, t, some (f n).val⟩) fun n' hn => ?_
    obtain rfl := Option.some.inj hn
    exact hf n (h.1 _ _ _ e rfl)
  · exact h

theorem Keeps.start (q : Lent) {f : Bool × ℕ} (hf : f.1 = b) (D : ℕ) (g : Gen) (s : GroupSt (withNames T₀ B) A A') (h : Keeps b s) : Keeps b (Comp.startT q f D g s).val := by
  unfold Comp.startT
  simp only [val_bind]
  split
  · exact h
  · rename_i x e
    refine h.write (i := g.name) (x := { x with names := some _ }) fun n' hn => ?_
    obtain rfl := Option.some.inj hn
    exact hf

theorem move_real (x : Desk₀) (g : Gen) (D : ℕ) (v : Ev) (n : St) : (moveT x g D v n).val.real = n.real := by
  unfold moveT
  cases h : n.real <;> simp [h]

theorem set_real (x : Desk₀) (g : Gen) (D : ℕ) (L : List Shift) (n : St) : (setT x g D L n).val.real = n.real := rfl

theorem Keeps.event (q : Lent) (D : ℕ) (v : Ev) (h : Keeps b s) : Keeps b (eventT q D v s).val := by
  unfold eventT
  simp only [val_bind]
  have h1 := Keeps.each (Keeps.genEvent D v) ((withNames T₀ B).log.event s.fx D v s.logs).val.2.1 (s := { s with logs := ((withNames T₀ B).log.event s.fx D v s.logs).val.1, clock := s.clock + 1 }) h
  have h2 := Keeps.closes D ((withNames T₀ B).log.event s.fx D v s.logs).val.2.2 h1
  have h3 := fun L => Keeps.each (fun g s' (h : Keeps b s') => Keeps.change (f := fun n => moveT (s'.ask q) g D v n) (fun n e => (move_real _ _ _ _ n).trans e) g s' h) (staysT ((withNames T₀ B).log.event s.fx D v s.logs).val.2.2 ((withNames T₀ B).log.event s.fx D v s.logs).val.2.1).val
    (s := { (closesT D ((withNames T₀ B).log.event s.fx D v s.logs).val.2.2 (eachT (genEventT D v) ((withNames T₀ B).log.event s.fx D v s.logs).val.2.1 { s with logs := ((withNames T₀ B).log.event s.fx D v s.logs).val.1, clock := s.clock + 1 }).val).val.2 with logs := L }) h2
  split
  · exact h3 _
  · rename_i f e
    exact Keeps.each (Keeps.start q ((h3 _).2 f e) D) _ (h3 _)

theorem Keeps.expose (q : Lent) (D : ℕ) (L : List Shift) (h : Keeps b s) (hb : b = true) : Keeps b (exposeT q D L s).val := by
  subst hb
  have h0 : Keeps true { s with fam := some (true, D) } := ⟨h.1, fun f e => by rw [← Option.some.inj e]⟩
  unfold exposeT
  split
  · simp only [val_bind]
    exact Keeps.each (fun g s' h => by
      simp only [val_bind]
      exact Keeps.change (f := fun n => setT (s'.ask q) g D _ n) (fun n e => (set_real _ _ _ _ n).trans e) g s' h) _ h0
  · simp only [val_bind]
    exact Keeps.each (Keeps.start q rfl D) _ h0

/-- **Every state of a life.** -/
theorem keeps_play {N : Ind.Num} {W : Ind.Truth} {r : Script (composeMake (withNames T₀ B) B N A A')} {Z : Spec (composeMake (withNames T₀ B) B N A A')} {S κ₀ : ℕ} (hr : r.Right Z W S κ₀) : ∀ k, Keeps r.φ.real (r.play W.seed k)
  | 0 => by
    have h0 : ∀ (fx : Fix) (l : (withNames T₀ B).log.St), Keeps r.φ.real (⟨fx, 0, l, #[], #[], none, #[]⟩ : GroupSt (withNames T₀ B) A A') := fun fx l => ⟨fun i x n hx => by simp at hx, fun f e => by cases e⟩
    exact Keeps.born r.I.D₀ _ (h0 _ _)
  | k + 1 => by
    have ih := keeps_play hr k
    unfold Script.play
    split
    · rename_i c hc
      obtain ⟨D, _ | L | ⟨C, V⟩⟩ := c
      · exact Keeps.event _ D _ ih
      · exact Keeps.expose _ D L ih (hr.exposed k D L hc).1
      · exact ⟨ih.1, fun f e => by obtain rfl := Option.some.inj e; exact (hr.opened k D C V hc).1.symm⟩
    · exact ih

theorem real_play {N : Ind.Num} {W : Ind.Truth} {r : Script (composeMake (withNames T₀ B) B N A A')} {Z : Spec (composeMake (withNames T₀ B) B N A A')} {S κ₀ : ℕ} (hr : r.Right Z W S κ₀) {k i : ℕ} {n : St} (h : (r.play W.seed k).searches i = some n) : n.real = r.φ.real := by
  obtain ⟨x, hx, hn⟩ := Option.bind_eq_some_iff.1 h
  exact (keeps_play hr k).1 i x n hx hn

end RangeLIS.Curve.Quest
