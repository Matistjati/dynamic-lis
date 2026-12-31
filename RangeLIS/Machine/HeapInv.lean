import RangeLIS.Machine.HeapStep

/-!
# The steps of the heap machine, one by one, and the pairs that it can reach

`StepR` lists the ten kinds of steps; `step_cases`: every step of `Final.step` that succeeds is one of them. With it: in one step the set of pairs that can be
reached from the registers grows by at most three (`Inv.step`), because a step keeps old words and makes at most three pairs.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Sim

open Final (Word Heap)
open Final.Word

/-- `((f, g), k)`: a frame is put on the stack. -/
def push2 (h : Heap) (f g k : Word) : Heap × Word := Final.cons (Final.cons h f g).1 (Final.cons h f g).2 k

inductive StepR (M : Final.Machine) : Final.State → Final.State → Prop
  | quote {h : Heap} {c x k d : Word} (e : h.at c = some (num 0, d)) : StepR M ⟨h, true, c, x, k⟩ ⟨h, false, c, d, k⟩
  | seq {h : Heap} {c x k d a b : Word} (e : h.at c = some (num 1, d)) (e1 : h.at d = some (a, b)) :
      StepR M ⟨h, true, c, x, k⟩ ⟨(push2 h (num 0) b k).1, true, a, x, (push2 h (num 0) b k).2⟩
  | both {h : Heap} {c x k d a b : Word} (e : h.at c = some (num 2, d)) (e1 : h.at d = some (a, b)) :
      StepR M ⟨h, true, c, x, k⟩ ⟨(push2 (Final.cons h b x).1 (num 1) (Final.cons h b x).2 k).1, true, a, x, (push2 (Final.cons h b x).1 (num 1) (Final.cons h b x).2 k).2⟩
  | branch {h : Heap} {c x k d a b t y : Word} (e : h.at c = some (num 3, d)) (e1 : h.at d = some (a, b)) (e2 : h.at x = some (t, y)) :
      StepR M ⟨h, true, c, x, k⟩ ⟨h, true, if t = num 0 then b else a, y, k⟩
  | call {h : Heap} {c x k d p y a b : Word} (e : h.at c = some (num 4, d)) (e1 : h.at x = some (p, y)) (e2 : h.at p = some (a, b)) : StepR M ⟨h, true, c, x, k⟩ ⟨h, true, a, x, k⟩
  | prim {h : Heap} {c x k r : Word} {o : ℤ} (e : h.at c = some (num 5, num o)) (e1 : Final.prim M ⟨h, true, c, x, k⟩ o x = some r) : StepR M ⟨h, true, c, x, k⟩ ⟨h, false, c, r, k⟩
  | stay {h : Heap} {c x : Word} {z : ℤ} : StepR M ⟨h, false, c, x, num z⟩ ⟨h, false, c, x, num z⟩
  | ret0 {h : Heap} {c x k f r q : Word} (e : h.at k = some (f, r)) (e1 : h.at f = some (num 0, q)) : StepR M ⟨h, false, c, x, k⟩ ⟨h, true, q, x, r⟩
  | ret1 {h : Heap} {c x k f r q b y : Word} (e : h.at k = some (f, r)) (e1 : h.at f = some (num 1, q)) (e2 : h.at q = some (b, y)) :
      StepR M ⟨h, false, c, x, k⟩ ⟨(push2 h (num 2) x r).1, true, b, y, (push2 h (num 2) x r).2⟩
  | ret2 {h : Heap} {c x k f r q : Word} (e : h.at k = some (f, r)) (e1 : h.at f = some (num 2, q)) : StepR M ⟨h, false, c, x, k⟩ ⟨(Final.cons h q x).1, false, c, (Final.cons h q x).2, r⟩

variable {M : Final.Machine} {h : Heap} {c x k d a b t y p q f r u v w : Word}

theorem step_cases {s s' : Final.State} (e : Final.step M s = some s') : StepR M s s' := by
  obtain ⟨h, busy, c, x, k⟩ := s
  cases busy with
  | true =>
    simp only [Final.step, ite_true, Final.State.get, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at e
    obtain ⟨i, d, e, e'⟩ := e
    split at e'
    · cases e'; exact .quote e
    · simp only [Option.bind_eq_some_iff, Prod.exists] at e'
      obtain ⟨a, b, e1, e'⟩ := e'
      cases e'; exact .seq e e1
    · simp only [Option.bind_eq_some_iff, Prod.exists] at e'
      obtain ⟨a, b, e1, e'⟩ := e'
      cases e'; exact .both e e1
    · simp only [Option.bind_eq_some_iff, Prod.exists] at e'
      obtain ⟨a, b, e1, t, y, e2, e'⟩ := e'
      cases e'; exact .branch e e1 e2
    · simp only [Option.bind_eq_some_iff, Prod.exists] at e'
      obtain ⟨p, y, e1, a, b, e2, e'⟩ := e'
      cases e'; exact .call e e1 e2
    · split at e'
      · simp only [Option.bind_eq_some_iff] at e'
        obtain ⟨r, e1, e'⟩ := e'
        cases e'; exact .prim e e1
      · cases e'
    · cases e'
  | false =>
    cases k with
    | num z => cases e; exact .stay
    | ptr k =>
      obtain ⟨⟨f, r⟩, ek, e'⟩ := Option.bind_eq_some_iff.1 (show (h.at (ptr k)).bind _ = some s' from e)
      obtain ⟨⟨i, q⟩, e1, e'⟩ := Option.bind_eq_some_iff.1 (show (h.at f).bind _ = some s' from e')
      simp only [Final.State.get, Option.bind_eq_bind] at e'
      split at e'
      · cases e'; exact .ret0 ek e1
      · simp only [Option.bind_eq_some_iff, Prod.exists] at e'
        obtain ⟨b, y, e2, e'⟩ := e'
        cases e'; exact .ret1 ek e1 e2
      · cases e'; exact .ret2 ek e1
      · cases e'

/-! ### Reachable pairs -/

variable {F G : Finset ℕ}

/-- `F` has everything that can be reached from it. -/
def Closed (F : Finset ℕ) (h : Heap) : Prop := ∀ a ∈ F, ∀ p, h[a]? = some p → ∀ b, p.1 = ptr b ∨ p.2 = ptr b → b ∈ F

def In (F : Finset ℕ) (w : Word) : Prop := ∀ a, w = ptr a → a ∈ F

theorem In.num (z : ℤ) : In F (num z) := fun _ e => by cases e

theorem In.mono (i : In F w) (le : F ⊆ G) : In G w := fun a e => le (i a e)

theorem Closed.parts (i : Closed F h) (j : In F w) (e : h.at w = some (u, v)) : In F u ∧ In F v := by
  cases w with
  | num z => cases e
  | ptr a => exact ⟨fun b hb => i a (j a rfl) _ e b (.inl hb), fun b hb => i a (j a rfl) _ e b (.inr hb)⟩

theorem Closed.cons (i : Closed F h) (hu : In F u) (hv : In F v) :
    Closed (insert h.size F) (Final.cons h u v).1 ∧ In (insert h.size F) (Final.cons h u v).2 := by
  refine ⟨fun a ha p hp b hb => ?_, fun a e => by cases e; exact Finset.mem_insert_self _ _⟩
  simp only [Final.cons, Array.getElem?_push] at hp
  split_ifs at hp with e
  · cases hp
    exact Finset.mem_insert_of_mem (hb.elim (hu b) (hv b))
  · exact Finset.mem_insert_of_mem (i a ((Finset.mem_insert.1 ha).resolve_left e) p hp b hb)

theorem Closed.push2 (i : Closed F h) (hu : In F u) (hv : In F v) (hw : In F w) :
    ∃ G, F ⊆ G ∧ G.card ≤ F.card + 2 ∧ Closed G (push2 h u v w).1 ∧ In G (push2 h u v w).2 := by
  obtain ⟨h1, h2⟩ := i.cons hu hv
  obtain ⟨h3, h4⟩ := h1.cons h2 (hw.mono (Finset.subset_insert _ _))
  refine ⟨_, (Finset.subset_insert _ _).trans (Finset.subset_insert _ _), ?_, h3, h4⟩
  have := Finset.card_insert_le h.size F
  have := Finset.card_insert_le (Final.cons h u v).1.size (insert h.size F)
  omega

/-- Everything that the registers reach is in `F`. -/
structure Inv (F : Finset ℕ) (s : Final.State) : Prop where
  closed : Closed F s.heap
  code : In F s.code
  val : In F s.val
  stack : In F s.stack

theorem prim_in {s : Final.State} {o : ℤ} (i : Closed F s.heap) (j : In F w) (e : Final.prim M s o w = some r) : In F r := by
  unfold Final.prim at e
  by_cases k0 : o = 0
  · rw [ite_eq_left k0] at e; cases e; exact j
  rw [ite_eq_right k0] at e
  by_cases k10 : o = 10
  · rw [ite_eq_left k10] at e; cases e; exact In.num _
  rw [ite_eq_right k10] at e
  by_cases k9 : o = 9
  · rw [ite_eq_left k9] at e
    cases w with
    | ptr _ => cases e
    | num z =>
      simp only at e
      cases h : M.tape[z.toNat]? with
      | none => rw [h] at e; cases e
      | some z => rw [h] at e; cases e; exact In.num _
  rw [ite_eq_right k9] at e
  simp only [Final.State.get, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at e
  obtain ⟨u, v, e1, e⟩ := e
  have := i.parts j e1
  by_cases k1 : o = 1
  · simp only [k1, ite_true] at e; cases e; exact this.1
  by_cases k2 : o = 2
  · rw [ite_eq_right k1, ite_eq_left k2] at e; cases e; exact this.2
  simp only [k1, k2, ite_false] at e
  split at e
  · simp only [Option.bind_eq_some_iff] at e
    obtain ⟨z, _, e⟩ := e
    split_ifs at e
    cases e
    exact In.num _
  · cases e

/-- One step reaches at most three more pairs. -/
theorem Inv.step {s s' : Final.State} (i : Inv F s) (st : Final.step M s = some s') : ∃ G, F ⊆ G ∧ G.card ≤ F.card + 3 ∧ Inv G s' := by
  obtain ⟨i1, i2, i3, i4⟩ := i
  have old : ∀ {s'}, Inv F s' → ∃ G, F ⊆ G ∧ G.card ≤ F.card + 3 ∧ Inv G s' := fun i => ⟨F, Finset.Subset.refl _, by omega, i⟩
  cases step_cases st with
  | quote e => exact old ⟨i1, i2, (i1.parts i2 e).2, i4⟩
  | seq e e1 =>
    obtain ⟨ha, hb⟩ := i1.parts (i1.parts i2 e).2 e1
    obtain ⟨G, g1, g2, g3, g4⟩ := i1.push2 (In.num 0) hb i4
    exact ⟨G, g1, by omega, g3, ha.mono g1, i3.mono g1, g4⟩
  | @both h c x k d a b e e1 =>
    obtain ⟨ha, hb⟩ := i1.parts (i1.parts i2 e).2 e1
    obtain ⟨h1, h2⟩ := i1.cons hb i3
    have g0 := Finset.subset_insert h.size F
    obtain ⟨G, g1, g2, g3, g4⟩ := h1.push2 (In.num 1) h2 (i4.mono g0)
    exact ⟨G, g0.trans g1, g2.trans (Nat.add_le_add_right (Finset.card_insert_le h.size F) 2), g3, ha.mono (g0.trans g1), i3.mono (g0.trans g1), g4⟩
  | branch e e1 e2 =>
    obtain ⟨ha, hb⟩ := i1.parts (i1.parts i2 e).2 e1
    exact old ⟨i1, by dsimp only; split_ifs <;> assumption, (i1.parts i3 e2).2, i4⟩
  | call e e1 e2 => exact old ⟨i1, (i1.parts (i1.parts i3 e1).1 e2).1, i3, i4⟩
  | prim e e1 => exact old ⟨i1, i2, prim_in i1 i3 e1, i4⟩
  | stay => exact old ⟨i1, i2, i3, i4⟩
  | ret0 e e1 =>
    obtain ⟨hf, hr⟩ := i1.parts i4 e
    exact old ⟨i1, (i1.parts hf e1).2, i3, hr⟩
  | ret1 e e1 e2 =>
    obtain ⟨hf, hr⟩ := i1.parts i4 e
    obtain ⟨hb, hy⟩ := i1.parts (i1.parts hf e1).2 e2
    obtain ⟨G, g1, g2, g3, g4⟩ := i1.push2 (In.num 2) i3 hr
    exact ⟨G, g1, by omega, g3, hb.mono g1, hy.mono g1, g4⟩
  | @ret2 h c x k f r q e e1 =>
    obtain ⟨hf, hr⟩ := i1.parts i4 e
    obtain ⟨h1, h2⟩ := i1.cons (i1.parts hf e1).2 i3
    have g0 := Finset.subset_insert h.size F
    exact ⟨_, g0, (Finset.card_insert_le h.size F).trans (by omega), h1, i2.mono g0, h2, hr.mono g0⟩

end RangeLIS.Machine.Sim
