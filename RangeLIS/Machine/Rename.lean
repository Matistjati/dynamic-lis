import RangeLIS.Machine.Facts

/-!
# Addresses do not matter

`Same R h g`: the relation `R` between addresses of `h` and of `g` respects what the pairs contain: equal numbers, related addresses. `R` need not be a bijection, and need
not speak of pairs that cannot be reached. `steps_rename`: started from related registers the machine does the same in both heaps, step by step, and ends in
related heaps. So numbers that come out are equal, whatever addresses the pairs have. In particular a word RAM may put a new pair
in the place of one that can no longer be reached.
-/

set_option autoImplicit false

namespace RangeLIS.Final

open Word

variable {M : Machine}

/-- Equal numbers, or related addresses. -/
def Word.Rel (R : ℕ → ℕ → Prop) : Word → Word → Prop
  | num z, w => w = num z
  | ptr a, w => ∃ b, w = ptr b ∧ R a b

def Same (R : ℕ → ℕ → Prop) (h g : Heap) : Prop :=
  ∀ a b, R a b → ∃ q r : Word × Word, h[a]? = some q ∧ g[b]? = some r ∧ q.1.Rel R r.1 ∧ q.2.Rel R r.2

/-- `R`, and in addition `m` and `n` are related. -/
def Also (R : ℕ → ℕ → Prop) (m n : ℕ) : ℕ → ℕ → Prop := fun a b => R a b ∨ a = m ∧ b = n

theorem Word.Rel.mono {R R' : ℕ → ℕ → Prop} (le : ∀ a b, R a b → R' a b) : ∀ {u v : Word}, u.Rel R v → u.Rel R' v
  | num _, _, h => h
  | ptr _, _, ⟨b, e, r⟩ => ⟨b, e, le _ _ r⟩

theorem Word.Rel.also {R : ℕ → ℕ → Prop} {m n : ℕ} {u v : Word} (h : u.Rel R v) : u.Rel (Also R m n) v := h.mono fun _ _ => .inl

theorem rel_new (R : ℕ → ℕ → Prop) (m n : ℕ) : (ptr m).Rel (Also R m n) (ptr n) := ⟨n, rfl, .inr ⟨rfl, rfl⟩⟩

theorem rel_num (R : ℕ → ℕ → Prop) (z : ℤ) : (num z).Rel R (num z) := rfl

theorem Same.at {R : ℕ → ℕ → Prop} {h g : Heap} (s : Same R h g) {w w' u v : Word} (r : w.Rel R w') (e : Heap.at h w = some (u, v)) :
    ∃ u' v', Heap.at g w' = some (u', v') ∧ u.Rel R u' ∧ v.Rel R v' := by
  cases w with
  | num z => cases e
  | ptr a =>
    obtain ⟨b, rfl, r⟩ := r
    obtain ⟨q, ⟨u', v'⟩, hq, hr, r1, r2⟩ := s a b r
    have : q = (u, v) := Option.some.inj (hq.symm.trans e)
    subst this
    exact ⟨u', v', hr, r1, r2⟩

/-- A new pair on both sides. -/
theorem Same.push {R : ℕ → ℕ → Prop} {h g : Heap} (s : Same R h g) {u v u' v' : Word} (r1 : u.Rel R u') (r2 : v.Rel R v') :
    Same (Also R h.size g.size) (h.push (u, v)) (g.push (u', v')) := by
  rintro a b (r | ⟨rfl, rfl⟩)
  · obtain ⟨q, r, hq, hr, t1, t2⟩ := s a b r
    have la := (Array.getElem?_eq_some_iff.1 hq).1
    have lb := (Array.getElem?_eq_some_iff.1 hr).1
    exact ⟨q, r, by rw [Array.getElem?_push, ite_eq_right (by omega), hq], by rw [Array.getElem?_push, ite_eq_right (by omega), hr], t1.also, t2.also⟩
  · exact ⟨(u, v), (u', v'), by simp, by simp, r1.also, r2.also⟩

/-- Each address is related to at most one: `R` is a function. Then no more pairs can be reached on the right (`HeapShare.lean`). -/
def Single (R : ℕ → ℕ → Prop) : Prop := ∀ a b c, R a b → R a c → b = c

theorem Single.also {R : ℕ → ℕ → Prop} {h g : Heap} (f : Single R) (s : Same R h g) (n : ℕ) : Single (Also R h.size n) := by
  have new : ∀ b, ¬ R h.size b := fun b r => by
    obtain ⟨q, _, hq, _⟩ := s _ _ r
    exact absurd (Array.getElem?_eq_some_iff.1 hq).1 (lt_irrefl _)
  rintro a b c (r | ⟨rfl, rfl⟩) (r' | ⟨e, rfl⟩)
  · exact f a b c r r'
  · exact absurd (e ▸ r) (new b)
  · exact absurd r' (new c)
  · rfl

/-- The states have related registers and heaps. -/
structure Alike (R : ℕ → ℕ → Prop) (s s' : State) : Prop where
  heap : Same R s.heap s'.heap
  busy : s'.busy = s.busy
  code : s.code.Rel R s'.code
  val : s.val.Rel R s'.val
  stack : s.stack.Rel R s'.stack

theorem prim_rename {R : ℕ → ℕ → Prop} {s s' : State} (a : Alike R s s') {o : ℤ} {x x' v : Word} (r : x.Rel R x') (e : prim M s o x = some v) :
    ∃ v', prim M s' o x' = some v' ∧ v.Rel R v' := by
  unfold prim at e ⊢
  split_ifs at e ⊢ with h0 h1 h2 h3 h4
  · cases e; exact ⟨x', rfl, r⟩
  · cases e; exact ⟨_, rfl, rel_num _ _⟩
  · cases x with
    | num i =>
      cases (show x' = num i from r)
      simp only [Option.map_eq_some_iff] at e
      obtain ⟨z, hz, rfl⟩ := e
      exact ⟨num z, by simp only [hz, Option.map_some], rel_num _ _⟩
    | ptr b => cases e
  all_goals
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, State.get] at e
    obtain ⟨u, w, hu, e⟩ := e
    obtain ⟨u', w', hu', r1, r2⟩ := a.heap.at r hu
    simp only [State.get, hu', Option.bind_eq_bind, Option.bind_some]
  · cases e; exact ⟨u', rfl, r1⟩
  · cases e; exact ⟨w', rfl, r2⟩
  · split at e
    · cases (show u' = num _ from r1)
      cases (show w' = num _ from r2)
      refine ⟨v, e, ?_⟩
      simp only [Option.bind_eq_some_iff] at e
      obtain ⟨z, -, e⟩ := e
      split_ifs at e
      cases e; exact rel_num _ _
    · cases e

/-- **One step does the same in both heaps**, and what was related stays related. -/
theorem step_rename {R : ℕ → ℕ → Prop} {s₁ s₁' s₂ : State} (a : Alike R s₁ s₂) (e : step M s₁ = some s₁') :
    ∃ s₂' R', step M s₂ = some s₂' ∧ (∀ a b, R a b → R' a b) ∧ (Single R → Single R') ∧ Alike R' s₁' s₂' := by
  obtain ⟨g, busy, p', x', k'⟩ := s₂
  obtain ⟨H, hb, rp, rx, rk⟩ := a
  have up : ∀ {m n m' n' : ℕ} (a b : ℕ), R a b → Also (Also R m n) m' n' a b := fun a b r => .inl (.inl r)
  cases step_cases e with
  | @quote h p x k d hp =>
    cases hb
    replace H : Same R h g := H
    replace rp : p.Rel R p' := rp
    replace rx : x.Rel R x' := rx
    replace rk : k.Rel R k' := rk
    obtain ⟨_, d', ep, rfl, rd⟩ := H.at rp hp
    exact ⟨⟨g, false, p', d', k'⟩, R, by simp [step, State.get, ep], fun _ _ r => r, id, H, rfl, rp, rd, rk⟩
  | @seq h p x k d a b hp hd =>
    cases hb
    replace H : Same R h g := H
    replace rp : p.Rel R p' := rp
    replace rx : x.Rel R x' := rx
    replace rk : k.Rel R k' := rk
    obtain ⟨_, d', ep, rfl, rd⟩ := H.at rp hp
    obtain ⟨a', b', ed, ra, rb⟩ := H.at rd hd
    have H1 := H.push (rel_num R 0) rb
    have H2 := H1.push (rel_new R h.size g.size) rk.also
    refine ⟨⟨(g.push (num 0, b')).push (ptr g.size, k'), true, a', x', ptr (g.size + 1)⟩, _, by simp [step, State.get, ep, ed, cons], up, fun f => (f.also H _).also H1 _, H2, rfl, ra.also.also, rx.also.also, ?_⟩
    simpa using rel_new (Also R h.size g.size) (h.push (num 0, b)).size (g.push (num 0, b')).size
  | @both h p x k d a b hp hd =>
    cases hb
    replace H : Same R h g := H
    replace rp : p.Rel R p' := rp
    replace rx : x.Rel R x' := rx
    replace rk : k.Rel R k' := rk
    obtain ⟨_, d', ep, rfl, rd⟩ := H.at rp hp
    obtain ⟨a', b', ed, ra, rb⟩ := H.at rd hd
    have H1 := H.push rb rx
    have H2 := H1.push (rel_num _ 1) (rel_new R h.size g.size)
    have H3 := H2.push (rel_new _ _ _) rk.also.also
    refine ⟨⟨((g.push (b', x')).push (num 1, ptr g.size)).push (ptr (g.size + 1), k'), true, a', x', ptr (g.size + 2)⟩, _, by simp [step, State.get, ep, ed, cons], fun _ _ r => .inl (.inl (.inl r)),
      fun f => ((f.also H _).also H1 _).also H2 _, by simpa using H3, rfl, ra.also.also.also, rx.also.also.also, ?_⟩
    simpa using rel_new (Also (Also R h.size g.size) (h.push (b, x)).size (g.push (b', x')).size) ((h.push (b, x)).push (num 1, ptr h.size)).size
      ((g.push (b', x')).push (num 1, ptr g.size)).size
  | @branch h p x k d a b t y hp hd hx =>
    cases hb
    replace H : Same R h g := H
    replace rp : p.Rel R p' := rp
    replace rx : x.Rel R x' := rx
    replace rk : k.Rel R k' := rk
    obtain ⟨_, d', ep, rfl, rd⟩ := H.at rp hp
    obtain ⟨a', b', ed, ra, rb⟩ := H.at rd hd
    obtain ⟨t', y', ex, rt, ry⟩ := H.at rx hx
    have ht : t' = num 0 ↔ t = num 0 := by
      cases t with
      | num z => rw [show t' = num z from rt]
      | ptr c => obtain ⟨c', rfl, -⟩ := rt; simp
    refine ⟨⟨g, true, if t' = num 0 then b' else a', y', k'⟩, R, by simp [step, State.get, ep, ed, ex], fun _ _ r => r, id, H, rfl, ?_, ry, rk⟩
    change Word.Rel R (if t = num 0 then b else a) (if t' = num 0 then b' else a')
    by_cases c : t = num 0
    · rw [ite_eq_left c, ite_eq_left (ht.2 c)]; exact rb
    · rw [ite_eq_right c, ite_eq_right (mt ht.1 c)]; exact ra
  | @call h p x k d q w c e hp hx hq =>
    cases hb
    replace H : Same R h g := H
    replace rp : p.Rel R p' := rp
    replace rx : x.Rel R x' := rx
    replace rk : k.Rel R k' := rk
    obtain ⟨_, d', ep, rfl, rd⟩ := H.at rp hp
    obtain ⟨q', w', ex, rq, rw'⟩ := H.at rx hx
    obtain ⟨c', e', eq, rc, re⟩ := H.at rq hq
    exact ⟨⟨g, true, c', x', k'⟩, R, by simp [step, State.get, ep, ex, eq], fun _ _ r => r, id, H, rfl, rc, rx, rk⟩
  | @prim h p x k v o hp hv =>
    cases hb
    replace H : Same R h g := H
    replace rp : p.Rel R p' := rp
    replace rx : x.Rel R x' := rx
    replace rk : k.Rel R k' := rk
    obtain ⟨_, d', ep, rfl, rfl⟩ := H.at rp hp
    obtain ⟨v', ev, rv⟩ := prim_rename (s := ⟨h, true, p, x, k⟩) (s' := ⟨g, true, p', x', k'⟩) ⟨H, rfl, rp, rx, rk⟩ rx hv
    exact ⟨⟨g, false, p', v', k'⟩, R, by simp [step, State.get, ep, ev], fun _ _ r => r, id, H, rfl, rp, rv, rk⟩
  | @idle h p x z =>
    cases hb
    replace H : Same R h g := H
    replace rp : p.Rel R p' := rp
    replace rx : x.Rel R x' := rx
    cases (show k' = num z from rk)
    exact ⟨⟨g, false, p', x', num z⟩, R, rfl, fun _ _ r => r, id, H, rfl, rp, rx, rk⟩
  | @next h p x k f r q hk hf =>
    cases hb
    replace H : Same R h g := H
    replace rp : p.Rel R p' := rp
    replace rx : x.Rel R x' := rx
    replace rk : k.Rel R k' := rk
    obtain ⟨f', r', ek, rf, rr⟩ := H.at rk hk
    obtain ⟨_, q', ef, rfl, rq⟩ := H.at rf hf
    obtain ⟨c, rfl, -⟩ : ∃ c, k' = ptr c ∧ True := by cases k' with
      | num z => cases ek
      | ptr c => exact ⟨c, rfl, trivial⟩
    exact ⟨⟨g, true, q', x', r'⟩, R, by simp [step, State.get, ek, ef], fun _ _ r => r, id, H, rfl, rq, rx, rr⟩
  | @second h p x k f r q b y hk hf hq =>
    cases hb
    replace H : Same R h g := H
    replace rp : p.Rel R p' := rp
    replace rx : x.Rel R x' := rx
    replace rk : k.Rel R k' := rk
    obtain ⟨f', r', ek, rf, rr⟩ := H.at rk hk
    obtain ⟨_, q', ef, rfl, rq⟩ := H.at rf hf
    obtain ⟨b', y', eq, rb, ry⟩ := H.at rq hq
    obtain ⟨c, rfl, -⟩ : ∃ c, k' = ptr c ∧ True := by cases k' with
      | num z => cases ek
      | ptr c => exact ⟨c, rfl, trivial⟩
    have H1 := H.push (rel_num R 2) rx
    have H2 := H1.push (rel_new R h.size g.size) rr.also
    refine ⟨⟨(g.push (num 2, x')).push (ptr g.size, r'), true, b', y', ptr (g.size + 1)⟩, _, by simp [step, State.get, ek, ef, eq, cons], up, fun f => (f.also H _).also H1 _, H2, rfl, rb.also.also, ry.also.also, ?_⟩
    simpa using rel_new (Also R h.size g.size) (h.push (num 2, x)).size (g.push (num 2, x')).size
  | @join h p x k f r q hk hf =>
    cases hb
    replace H : Same R h g := H
    replace rp : p.Rel R p' := rp
    replace rx : x.Rel R x' := rx
    replace rk : k.Rel R k' := rk
    obtain ⟨f', r', ek, rf, rr⟩ := H.at rk hk
    obtain ⟨_, q', ef, rfl, rq⟩ := H.at rf hf
    obtain ⟨c, rfl, -⟩ : ∃ c, k' = ptr c ∧ True := by cases k' with
      | num z => cases ek
      | ptr c => exact ⟨c, rfl, trivial⟩
    exact ⟨⟨g.push (q', x'), false, p', ptr g.size, r'⟩, _, by simp [step, State.get, ek, ef, cons], fun _ _ r => .inl r, fun f => f.also H _, H.push rq rx, rfl, rp.also, rel_new R h.size g.size, rr.also⟩

theorem steps_rename : ∀ (t : ℕ) {R : ℕ → ℕ → Prop} {s₁ s₁' s₂ : State}, Alike R s₁ s₂ → steps M t s₁ = some s₁' →
    ∃ s₂' R', steps M t s₂ = some s₂' ∧ (∀ a b, R a b → R' a b) ∧ Alike R' s₁' s₂'
  | 0, R, _, _, s₂, a, e => by cases e; exact ⟨s₂, R, rfl, fun _ _ r => r, a⟩
  | t + 1, _, _, _, _, a, e => by
    obtain ⟨u, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨u', R1, f1, le1, -, a1⟩ := step_rename a e1
    obtain ⟨s', R2, f2, le2, a2⟩ := steps_rename t a1 e2
    exact ⟨s', R2, Option.bind_eq_some_iff.2 ⟨u', f1, f2⟩, fun a b r => le2 a b (le1 a b r), a2⟩

end RangeLIS.Final
