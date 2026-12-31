import RangeLIS.Machine.SpaceReach

/-!
# A part of a program, seen from outside

A program `c` is started on `x` with the stack `k` as a part of a longer run that ends. Then it comes back to the stack `k` with a value (`box`), and from this value at most
`(pairs reached from c and x) + 3 · (steps)` pairs are reached: what else is in the heap, or waits on the stack, does not matter. Nothing is asked about `c`.
If moreover the tree machine says what `c` returns on `x`, the value is that one.

`Stk F h k w y`: the stack `w` is `k` with some frames on it; `F` has what the frames reach, but not the pairs that hold the stack together. `y` is the stack as a tree, with `0` in the place of `k`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Space

open V State
open Final (Word Heap)
open Final.Word
open Sim

variable {M : Final.Machine} {h h' : Heap} {F G : Finset ℕ} {k u v w f g : Word} {x y z : V}

inductive Stk (F : Finset ℕ) (h : Heap) (k : Word) : Word → V → Prop
  | base : Stk F h k k (int 0)
  | push {a : ℕ} {f r : Word} {x y : V} (e : h[a]? = some (f, r)) (i : In F f) (j : Rep h f x) (t : Stk F h k r y) : Stk F h k (ptr a) (pair x y)

theorem Stk.mono (s : Stk F h k w y) (e : Ext h h') (le : F ⊆ G) : Stk G h' k w y := by
  induction s with
  | base => exact .base
  | push e1 i j _ ih => exact .push (e _ _ e1) (i.mono le) (j.mono e) ih

/-- The heap state stands for the tree state, above the stack `k`. -/
def Tr (F : Finset ℕ) (k : Word) (s : Final.State) : State → Prop
  | run c x y => s.busy = true ∧ Rep s.heap s.code c ∧ In F s.code ∧ Rep s.heap s.val x ∧ In F s.val ∧ Stk F s.heap k s.stack y ∧ Clo F s.heap
  | ret x y => s.busy = false ∧ Rep s.heap s.val x ∧ In F s.val ∧ Stk F s.heap k s.stack y ∧ Clo F s.heap
  | trap => False

theorem rep_at (r : Rep h w x) (e : h.at w = some (u, v)) : ∃ y z, x = pair y z ∧ Rep h u y ∧ Rep h v z := by
  cases x with
  | int z => cases show w = .num z from r; cases e
  | pair y z =>
    obtain ⟨a, u', v', rfl, h1, h2, h3⟩ := r
    cases h1.symm.trans (show h[a]? = _ from e)
    exact ⟨y, z, rfl, h2, h3⟩

theorem rep_num {i : ℤ} (r : Rep h (num i) x) : x = int i := by
  cases x with
  | int z => cases r; rfl
  | pair y z => obtain ⟨_, _, _, e, _⟩ := r; cases e

/-- A new frame. -/
theorem push2_stk (c : Clo F h) (hf : In F f) (rf : Rep h f x) (hg : In F g) (rg : Rep h g y) (hk : Stk F h k w z) :
    ∃ G, F ⊆ G ∧ G.card ≤ F.card + 1 ∧ Ext h (push2 h f g w).1 ∧ Clo G (push2 h f g w).1 ∧ Stk G (push2 h f g w).1 k (push2 h f g w).2 (pair (pair x y) z) := by
  obtain ⟨c1, c2⟩ := c.cons hf hg
  have e1 := Ext.cons h f g
  have e2 := Ext.cons (Final.cons h f g).1 (Final.cons h f g).2 w
  exact ⟨_, Finset.subset_insert _ _, Finset.card_insert_le _ _, e1.trans e2, c1.mono e2,
    .push (get_cons _ _ _) c2 ((Rep.cons rf rg).mono e2) (hk.mono (e1.trans e2) (Finset.subset_insert _ _))⟩

theorem prim_rep {s : Final.State} {o : ℤ} {r : Word} (j : Rep s.heap w x) (e : Final.prim M s o w = some r) : ∃ y, Rep s.heap r y := by
  unfold Final.prim at e
  by_cases k0 : o = 0
  · rw [ite_eq_left k0] at e; cases e; exact ⟨x, j⟩
  rw [ite_eq_right k0] at e
  by_cases k10 : o = 10
  · rw [ite_eq_left k10] at e; cases e; exact ⟨int _, rfl⟩
  rw [ite_eq_right k10] at e
  by_cases k9 : o = 9
  · rw [ite_eq_left k9] at e
    cases w with
    | ptr _ => cases e
    | num z =>
      obtain ⟨z, _, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨int _, rfl⟩
  rw [ite_eq_right k9] at e
  simp only [Final.State.get, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at e
  obtain ⟨u, v, e1, e⟩ := e
  obtain ⟨y, z, rfl, r1, r2⟩ := rep_at j e1
  by_cases k1 : o = 1
  · simp only [k1, ite_true] at e; cases e; exact ⟨y, r1⟩
  by_cases k2 : o = 2
  · rw [ite_eq_right k1, ite_eq_left k2] at e; cases e; exact ⟨z, r2⟩
  simp only [k1, k2, ite_false] at e
  split at e
  · simp only [Option.bind_eq_some_iff] at e
    obtain ⟨z, _, e⟩ := e
    split_ifs at e
    cases e
    exact ⟨int _, rfl⟩
  · cases e

/-- One step: it is at the end already, or it stays above the stack `k`. If the tree machine does not fail, it makes the same step. -/
theorem next {s s' : Final.State} {q : State} (st : Final.step M s = some s') (t : Tr F k s q) :
    (∃ x, q = ret x (int 0) ∧ s.stack = k) ∨ ∃ G q', F ⊆ G ∧ G.card ≤ F.card + 3 ∧ Ext s.heap s'.heap ∧ Tr G k s' q' ∧
      ∀ σ : Setting, Matches σ M → step σ q ≠ trap → step σ q = q' := by
  cases q with
  | trap => exact t.elim
  | run c x y =>
    obtain ⟨tb, rc, ic, rx, ix, sk, cl⟩ := t
    refine .inr ?_
    cases step_cases st with
    | quote e =>
      obtain ⟨_, d, rfl, r1, r2⟩ := rep_at rc e
      cases rep_num r1
      exact ⟨F, ret d y, Finset.Subset.refl _, by omega, Ext.refl _, ⟨rfl, r2, (cl.closed.parts ic e).2, sk, cl⟩, fun _ _ _ => rfl⟩
    | seq e e1 =>
      obtain ⟨_, _, rfl, r1, r2⟩ := rep_at rc e
      cases rep_num r1
      obtain ⟨a, b, rfl, r3, r4⟩ := rep_at r2 e1
      obtain ⟨ia, ib⟩ := cl.closed.parts (cl.closed.parts ic e).2 e1
      obtain ⟨G, g1, g2, g3, g4, g5⟩ := push2_stk cl (In.num 0) (x := int 0) rfl ib r4 sk
      exact ⟨G, run a x (pair (pair (int 0) b) y), g1, by omega, g3, ⟨rfl, r3.mono g3, ia.mono g1, rx.mono g3, ix.mono g1, g5, g4⟩, fun _ _ _ => rfl⟩
    | @both h c' x' k' d a' b' e e1 =>
      obtain ⟨_, _, rfl, r1, r2⟩ := rep_at rc e
      cases rep_num r1
      obtain ⟨a, b, rfl, r3, r4⟩ := rep_at r2 e1
      obtain ⟨ia, ib⟩ := cl.closed.parts (cl.closed.parts ic e).2 e1
      obtain ⟨c1, c2⟩ := cl.cons ib ix
      have e0 := Ext.cons h b' x'
      have g0 := Finset.subset_insert h.size F
      obtain ⟨G, g1, g2, g3, g4, g5⟩ := push2_stk c1 (In.num 1) (x := int 1) rfl c2 (Rep.cons r4 rx) (sk.mono e0 g0)
      have g6 : (Insert.insert h.size F).card ≤ F.card + 1 := Finset.card_insert_le h.size F
      exact ⟨G, run a x (pair (pair (int 1) (pair b x)) y), g0.trans g1, g2.trans (by change (Insert.insert h.size F).card + 1 ≤ _; omega), e0.trans g3,
        ⟨rfl, r3.mono (e0.trans g3), ia.mono (g0.trans g1), rx.mono (e0.trans g3), ix.mono (g0.trans g1), g5, g4⟩, fun _ _ _ => rfl⟩
    | @branch h c' x' k' d a' b' t' y' e e1 e2 =>
      obtain ⟨_, _, rfl, r1, r2⟩ := rep_at rc e
      cases rep_num r1
      obtain ⟨a, b, rfl, r3, r4⟩ := rep_at r2 e1
      obtain ⟨t, z, rfl, r5, r6⟩ := rep_at rx e2
      obtain ⟨ia, ib⟩ := cl.closed.parts (cl.closed.parts ic e).2 e1
      have iz := (cl.closed.parts ix e2).2
      by_cases ht : t' = num 0
      · subst ht
        cases rep_num r5
        refine ⟨F, run b z y, Finset.Subset.refl _, by omega, Ext.refl _, ⟨rfl, ?_, ?_, r6, iz, sk, cl⟩, fun _ _ _ => rfl⟩
        exacts [by rw [ite_eq_left rfl]; exact r4, by rw [ite_eq_left rfl]; exact ib]
      · have ht' : t ≠ int 0 := by rintro rfl; exact ht r5
        refine ⟨F, run a z y, Finset.Subset.refl _, by omega, Ext.refl _, ⟨rfl, ?_, ?_, r6, iz, sk, cl⟩, fun _ _ _ => ite_eq_right ht'⟩
        exacts [by rw [ite_eq_right ht]; exact r3, by rw [ite_eq_right ht]; exact ia]
    | call e e1 e2 =>
      obtain ⟨_, _, rfl, r1, r2⟩ := rep_at rc e
      cases rep_num r1
      obtain ⟨_, z, rfl, r3, r4⟩ := rep_at rx e1
      obtain ⟨a, b, rfl, r5, r6⟩ := rep_at r3 e2
      exact ⟨F, run a (pair (pair a b) z) y, Finset.Subset.refl _, by omega, Ext.refl _, ⟨rfl, r5, (cl.closed.parts (cl.closed.parts ix e1).1 e2).1, rx, ix, sk, cl⟩, fun _ _ _ => rfl⟩
    | @prim h c' x' k' r o e e1 =>
      obtain ⟨_, _, rfl, r1, r2⟩ := rep_at rc e
      cases rep_num r1
      cases rep_num r2
      obtain ⟨v, rv⟩ := prim_rep (s := ⟨h, true, c', x', k'⟩) rx e1
      refine ⟨F, ret v y, Finset.Subset.refl _, by omega, Ext.refl _, ⟨rfl, rv, prim_in (s := ⟨h, true, c', x', k'⟩) cl.closed ix e1, sk, cl⟩, fun σ ag ne => ?_⟩
      cases o with
      | negSucc o => exact absurd rfl ne
      | ofNat o =>
        cases ho : op σ o x with
        | none =>
          refine absurd ?_ ne
          change (match op σ o x with | some v => ret v y | none => trap) = trap
          rw [ho]
        | some v' =>
          obtain ⟨u, k1, k2⟩ := ag.prim (s := ⟨h, true, c', x', k'⟩) rx ho
          cases k1.symm.trans e1
          change (match op σ o x with | some v => ret v y | none => trap) = _
          rw [ho, rep_unique rv k2]
    | stay => cases tb
    | ret0 => cases tb
    | ret1 => cases tb
    | ret2 => cases tb
  | ret x y =>
    obtain ⟨tb, rx, ix, sk, cl⟩ := t
    cases step_cases st with
    | quote => cases tb
    | seq => cases tb
    | both => cases tb
    | branch => cases tb
    | call => cases tb
    | prim => cases tb
    | stay => cases sk; exact .inl ⟨x, rfl, rfl⟩
    | ret0 e e1 =>
      cases sk with
      | base => exact .inl ⟨x, rfl, rfl⟩
      | push e' i j t =>
        cases e'.symm.trans (show _ = _ from e)
        obtain ⟨_, b, rfl, r1, r2⟩ := rep_at j e1
        cases rep_num r1
        exact .inr ⟨F, run b x _, Finset.Subset.refl _, by omega, Ext.refl _, ⟨rfl, r2, (cl.closed.parts i e1).2, rx, ix, t, cl⟩, fun _ _ _ => rfl⟩
    | ret1 e e1 e2 =>
      cases sk with
      | base => exact .inl ⟨x, rfl, rfl⟩
      | push e' i j t =>
        cases e'.symm.trans (show _ = _ from e)
        obtain ⟨_, _, rfl, r1, r2⟩ := rep_at j e1
        cases rep_num r1
        obtain ⟨b, z, rfl, r3, r4⟩ := rep_at r2 e2
        obtain ⟨ib, iz⟩ := cl.closed.parts (cl.closed.parts i e1).2 e2
        obtain ⟨G, g1, g2, g3, g4, g5⟩ := push2_stk cl (In.num 2) (x := int 2) rfl ix rx t
        exact .inr ⟨G, run b z (pair (pair (int 2) x) _), g1, by omega, g3, ⟨rfl, r3.mono g3, ib.mono g1, r4.mono g3, iz.mono g1, g5, g4⟩, fun _ _ _ => rfl⟩
    | @ret2 h c' x' k' f r q' e e1 =>
      cases sk with
      | base => exact .inl ⟨x, rfl, rfl⟩
      | push e' i j t =>
        cases e'.symm.trans (show _ = _ from e)
        obtain ⟨_, u, rfl, r1, r2⟩ := rep_at j e1
        cases rep_num r1
        obtain ⟨c1, c2⟩ := cl.cons (cl.closed.parts i e1).2 ix
        have e0 := Ext.cons h q' x'
        have g0 := Finset.subset_insert h.size F
        have := Finset.card_insert_le h.size F
        exact .inr ⟨_, ret (pair u x) _, g0, by omega, e0, ⟨rfl, Rep.cons r2 rx, c2, t.mono e0 g0, c1⟩, fun _ _ _ => rfl⟩

/-- **A part of a run that ends comes back to its stack.** The value stands for what the tree machine returns, if it returns something. -/
theorem box {f : Final.State} {z : ℤ} (hf : f.busy = false) (hz : f.stack = num z) : ∀ (m : ℕ) {s : Final.State} {q : State} {F : Finset ℕ}, Tr F k s q → Final.steps M m s = some f →
    ∃ m' ≤ m, ∃ (s' : Final.State) (G : Finset ℕ) (x : V), Final.steps M m' s' = some f ∧ F ⊆ G ∧ G.card ≤ F.card + 3 * m ∧ Ext s.heap s'.heap ∧ s'.stack = k ∧
      Tr G k s' (ret x (int 0)) ∧ ∀ (σ : Setting) (v : V) (j : ℕ), Matches σ M → (step σ)^[j] q = ret v (int 0) → x = v
  | 0, s, q, F, t, e => by
    cases e
    cases q with
    | trap => exact t.elim
    | run c x y => exact absurd (t.1.symm.trans hf) (by decide)
    | ret x y =>
      have sk := t.2.2.2.1
      rw [hz] at sk
      cases sk
      refine ⟨0, le_rfl, f, F, x, rfl, Finset.Subset.refl _, by omega, Ext.refl _, hz, t, fun σ v j _ e => ?_⟩
      rw [iter_fix rfl] at e
      cases e; rfl
  | m + 1, s, q, F, t, e => by
    obtain ⟨s₁, h1, h2⟩ := Option.bind_eq_some_iff.1 (show (Final.step M s).bind _ = some f from e)
    rcases next h1 t with ⟨x, rfl, hk⟩ | ⟨G, q', g1, g2, g3, g4, g5⟩
    · refine ⟨m + 1, le_rfl, s, F, x, e, Finset.Subset.refl _, by omega, Ext.refl _, hk, t, fun σ v j _ e => ?_⟩
      rw [iter_fix rfl] at e
      cases e; rfl
    · obtain ⟨m', k0, s', G', x, k1, k2, k3, k4, k5, k6, k7⟩ := box hf hz m g4 h2
      refine ⟨m', by omega, s', G', x, k1, g1.trans k2, by omega, g3.trans k4, k5, k6, fun σ v j ag e => ?_⟩
      cases j with
      | zero =>
        have e : q = ret v (int 0) := e
        subst e
        exact k7 σ v 0 ag (g5 σ ag fun h => by cases h).symm
      | succ j =>
        rw [iter_succ] at e
        have e' := g5 σ ag fun h => by rw [h, iter_trap] at e; cases e
        exact k7 σ v j ag (e' ▸ e)

end RangeLIS.Machine.Space
