import RangeLIS.Machine.HeapMatch

/-!
# A certificate gives a run of the heap machine

One step of the tree machine is one step of the heap machine, which makes at most three pairs. So the constant for time is 1 and for new pairs 3.
`RunsT` is `Final.Runs` without the clause about space.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Sim

open V State
open Final (Word Heap)

variable {σ : Setting} {M : Final.Machine} {s : Final.State} {q q' : State}

/-- The state of the heap machine stands for that of the tree machine. -/
def RepS (s : Final.State) : State → Prop
  | run c x k => s.busy = true ∧ Rep s.heap s.code c ∧ Rep s.heap s.val x ∧ Rep s.heap s.stack k
  | ret x k => s.busy = false ∧ Rep s.heap s.val x ∧ Rep s.heap s.stack k
  | trap => False

/-- The next state of the heap machine stands for `q`, and at most three pairs were made. -/
def Good (M : Final.Machine) (s : Final.State) (q : State) : Prop :=
  ∃ s', Final.step M s = some s' ∧ RepS s' q ∧ Ext s.heap s'.heap ∧ s'.heap.size ≤ s.heap.size + 3

/-- A frame and the rest of the stack: two pairs. -/
theorem push_spec {h : Heap} {f g k : Word} {x y z : V} (hf : Rep h f x) (hg : Rep h g y) (hk : Rep h k z) :
    let c := Final.cons h f g
    let d := Final.cons c.1 c.2 k
    Rep d.1 d.2 (pair (pair x y) z) ∧ Ext h d.1 ∧ d.1.size = h.size + 2 := by
  refine ⟨Rep.cons (Rep.cons hf hg) (hk.mono (Ext.cons _ _ _)), (Ext.cons _ _ _).trans (Ext.cons _ _ _), ?_⟩
  rw [size_cons, size_cons]

theorem step_busy (ag : Matches σ M) {c x k : V} (r : RepS s (run c x k)) (e : step σ (run c x k) = q) (hq : q ≠ trap) : Good M s q := by
  obtain ⟨h, busy, code, val, stack⟩ := s
  obtain ⟨hb, hc, hx, hk⟩ := r
  simp only at hb hc hx hk
  subst hb
  unfold step at e
  split at e
  case h_1 v _ _ e' =>
    cases e'
    obtain ⟨p, _, d, rfl, h1, rfl, h3⟩ := hc
    subst e
    exact ⟨⟨h, false, .ptr p, d, stack⟩, by simp [Final.step, Final.State.get, Final.Heap.at, h1], ⟨rfl, h3, hk⟩, Ext.refl _, by simp⟩
  case h_2 a b _ _ e' =>
    cases e'
    obtain ⟨p, _, _, rfl, h1, rfl, d, u, v, rfl, h2, h3, h4⟩ := hc
    subst e
    obtain ⟨g1, g2, g3⟩ := push_spec (f := .num 0) (x := int 0) rfl h4 hk
    exact ⟨⟨_, true, u, val, _⟩, by simp [Final.step, Final.State.get, Final.Heap.at, h1, h2],
      ⟨rfl, h3.mono g2, hx.mono g2, g1⟩, g2, by simp only [g3]; omega⟩
  case h_3 a b _ _ e' =>
    cases e'
    obtain ⟨p, _, _, rfl, h1, rfl, d, u, v, rfl, h2, h3, h4⟩ := hc
    subst e
    have g0 := Ext.cons h v val
    obtain ⟨g1, g2, g3⟩ := push_spec (f := .num 1) (x := int 1) rfl (Rep.cons h4 hx) (hk.mono g0)
    exact ⟨⟨_, true, u, val, _⟩, by simp [Final.step, Final.State.get, Final.Heap.at, h1, h2],
      ⟨rfl, h3.mono (g0.trans g2), hx.mono (g0.trans g2), g1⟩, g0.trans g2, by simp only [g3, size_cons]; omega⟩
  case h_4 a b t y _ e' =>
    cases e'
    obtain ⟨p, _, _, rfl, h1, rfl, d, u, v, rfl, h2, h3, h4⟩ := hc
    obtain ⟨p', t', y', rfl, h5, h6, h7⟩ := hx
    have key : t' = .num 0 ↔ t = int 0 := by
      cases t with
      | int z => rw [show t' = .num z from h6]; simp
      | pair _ _ => obtain ⟨_, _, _, rfl, _⟩ := h6; simp
    refine ⟨⟨h, true, if t' = .num 0 then v else u, y', stack⟩, by simp [Final.step, Final.State.get, Final.Heap.at, h1, h2, h5], ?_, Ext.refl _, by simp⟩
    subst e
    by_cases ht : t = int 0
    · rw [ite_eq_left ht, ite_eq_left (key.2 ht)]; exact ⟨rfl, h4, h7, hk⟩
    · rw [ite_eq_right ht, ite_eq_right (mt key.1 ht)]; exact ⟨rfl, h3, h7, hk⟩
  case h_5 c e y _ e' =>
    cases e'
    obtain ⟨p, _, _, rfl, h1, rfl, _⟩ := hc
    obtain ⟨p', t', y', rfl, h5, ⟨q', c', e', rfl, h6, h8, h9⟩, h7⟩ := hx
    subst e
    exact ⟨⟨h, true, c', .ptr p', stack⟩, by simp [Final.step, Final.State.get, Final.Heap.at, h1, h5, h6],
      ⟨rfl, h8, ⟨p', _, y', rfl, h5, ⟨q', c', e', rfl, h6, h8, h9⟩, h7⟩, hk⟩, Ext.refl _, by simp⟩
  case h_6 i _ _ e' =>
    cases e'
    obtain ⟨p, _, _, rfl, h1, rfl, rfl⟩ := hc
    split at e
    · next v ev =>
      subst e
      obtain ⟨u, h2, h3⟩ := ag.prim (s := ⟨h, true, .ptr p, val, stack⟩) hx ev
      exact ⟨⟨h, false, .ptr p, u, stack⟩, by simp [Final.step, Final.State.get, Final.Heap.at, h1, h2], ⟨rfl, h3, hk⟩, Ext.refl _, by simp⟩
    · exact absurd e.symm hq
  all_goals first | exact absurd e.symm hq | (rename_i e'; cases e')

theorem step_ret {x k : V} (r : RepS s (ret x k)) (e : step σ (ret x k) = q) (hq : q ≠ ret x k ∨ ∃ z, k = int z) : Good M s q := by
  obtain ⟨h, busy, code, val, stack⟩ := s
  obtain ⟨hb, hx, hk⟩ := r
  simp only at hb hx hk
  subst hb
  have stay : q = ret x k → Good M ⟨h, false, code, val, stack⟩ q := by
    rintro rfl
    obtain hq | ⟨z, rfl⟩ := hq
    · exact absurd rfl hq
    · cases show stack = .num z from hk
      exact ⟨_, rfl, ⟨rfl, hx, rfl⟩, Ext.refl _, by simp⟩
  unfold step at e
  split at e
  case h_8 v b _ e' =>
    cases e'
    obtain ⟨p, _, r, rfl, h1, ⟨f, _, b', rfl, h2, rfl, h3⟩, h4⟩ := hk
    subst e
    exact ⟨⟨h, true, b', val, r⟩, by simp [Final.step, Final.State.get, Final.Heap.at, h1, h2], ⟨rfl, h3, hx, h4⟩, Ext.refl _, by simp⟩
  case h_9 v b y _ e' =>
    cases e'
    obtain ⟨p, _, r, rfl, h1, ⟨f, _, _, rfl, h2, rfl, d, b', y', rfl, h3, h5, h6⟩, h4⟩ := hk
    subst e
    obtain ⟨g1, g2, g3⟩ := push_spec (f := .num 2) (x := int 2) rfl hx h4
    exact ⟨⟨_, true, b', y', _⟩, by simp [Final.step, Final.State.get, Final.Heap.at, h1, h2, h3],
      ⟨rfl, h5.mono g2, h6.mono g2, g1⟩, g2, by simp only [g3]; omega⟩
  case h_10 v u _ e' =>
    cases e'
    obtain ⟨p, _, r, rfl, h1, ⟨f, _, u', rfl, h2, rfl, h3⟩, h4⟩ := hk
    subst e
    exact ⟨⟨_, false, code, _, r⟩, by simp [Final.step, Final.State.get, Final.Heap.at, h1, h2],
      ⟨rfl, Rep.cons h3 hx, h4.mono (Ext.cons _ _ _)⟩, Ext.cons _ _ _, by simp only [size_cons]; omega⟩
  case h_11 e' => cases e'; exact stay e.symm
  all_goals (rename_i e'; cases e')

/-! ### Many steps -/

theorem steps_add (M : Final.Machine) : ∀ (i j : ℕ) (s : Final.State), Final.steps M (i + j) s = (Final.steps M i s).bind (Final.steps M j)
  | 0, j, s => by simp [Final.steps]
  | i + 1, j, s => by
    rw [Nat.succ_add]
    simp only [Final.steps]
    cases Final.step M s with
    | none => rfl
    | some s' => exact steps_add M i j s'

/-- A program that has returned stays as it is. -/
theorem steps_stay {h : Heap} {c v : Word} {z : ℤ} : ∀ t : ℕ, Final.steps M t ⟨h, false, c, v, .num z⟩ = some ⟨h, false, c, v, .num z⟩
  | 0 => rfl
  | t + 1 => steps_stay (h := h) (c := c) (v := v) (z := z) t

theorem iter_trap : ∀ m : ℕ, (step σ)^[m] trap = trap
  | 0 => rfl
  | m + 1 => iter_trap m

theorem iter_fix (h : step σ q = q) : ∀ m : ℕ, (step σ)^[m] q = q
  | 0 => rfl
  | m + 1 => by rw [iter_succ, h]; exact iter_fix h m

/-- `m` steps of the tree machine that end with an empty stack are `m` steps of the heap machine. -/
theorem steps_sim (ag : Matches σ M) {v : V} : ∀ (m : ℕ) (s : Final.State) (q : State), RepS s q → (step σ)^[m] q = ret v (int 0) →
    ∃ s', Final.steps M m s = some s' ∧ RepS s' (ret v (int 0)) ∧ Ext s.heap s'.heap ∧ s'.heap.size ≤ s.heap.size + 3 * m
  | 0, s, q, r, e => by
    cases show q = _ from e
    exact ⟨s, rfl, r, Ext.refl _, by simp⟩
  | m + 1, s, q, r, e => by
    have g : Good M s (step σ q) := by
      rw [iter_succ] at e
      cases q with
      | trap => exact r.elim
      | run c x k => exact step_busy ag r rfl fun h => by rw [h, iter_trap] at e; cases e
      | ret x k =>
        refine step_ret r rfl ?_
        by_contra h
        push Not at h
        rw [h.1, iter_fix h.1] at e
        cases e
        exact h.2 0 rfl
    obtain ⟨s₁, h1, h2, h3, h4⟩ := g
    obtain ⟨s₂, h5, h6, h7, h8⟩ := steps_sim ag m s₁ _ h2 (by rwa [iter_succ] at e)
    exact ⟨s₂, by simp only [Final.steps, h1]; exact h5, h6, h3.trans h7, by omega⟩

/-- `Final.Runs` without space: `p` on `x` has returned `v` after `t` steps. -/
def RunsT (M : Final.Machine) (t : ℕ) (h : Heap) (p x : Word) (h' : Heap) (v : Word) : Prop :=
  ∃ c z, Final.steps M t ⟨h, true, p, x, .num 0⟩ = some ⟨h', false, c, v, .num z⟩

/-- **Goal A for one run.** A certificate `t` for the program `c` on `x` with result `v` gives a run of the heap machine of `t` steps, from every heap in which `c` and
`x` are represented. The result represents `v`; old pairs are unchanged; at most `3 t` new pairs were made. -/
theorem _root_.RangeLIS.Machine.Ev.heap (ag : Matches σ M) {c x v : V} {t : ℕ} (e : Ev σ c x v t) {h : Heap} {p w : Word} (hc : Rep h p c) (hx : Rep h w x) :
    ∃ h' u, RunsT M t h p w h' u ∧ Rep h' u v ∧ Ext h h' ∧ h'.size ≤ h.size + 3 * t := by
  obtain ⟨m, hm, e⟩ := e (int 0)
  obtain ⟨⟨h', b, c', u, k⟩, h1, ⟨h2, h3, h4⟩, h5, h6⟩ := steps_sim ag m ⟨h, true, p, w, .num 0⟩ (run c x (int 0)) ⟨rfl, hc, hx, rfl⟩ e
  cases show b = false from h2
  cases show k = .num 0 from h4
  refine ⟨h', u, ⟨c', 0, ?_⟩, h3, h5, h6.trans (by simp only; omega)⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [steps_add, h1]
  exact steps_stay j

end RangeLIS.Machine.Sim
