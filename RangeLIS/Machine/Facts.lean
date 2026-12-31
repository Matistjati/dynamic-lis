import RangeLIS.Machine.Statement

/-!
# Basic facts about the machine of `Statement.lean`

For every program, tape and word size:
* `step_cases`: a step written out as ten cases; so it reads at most three pairs and makes at most three.
* `steps_add`, `steps_done`, `Runs.unique`: steps add up, a state that has returned stays, the result is unique.
* `step_shape`: what a step can write: small numbers, words that it can reach, and addresses of pairs made in the same step.

The consequences are in `Safe.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Final

open Word

variable {M : Machine}

/-- One step, written out. -/
inductive Move (M : Machine) : State → State → Prop
  | quote {h : Heap} {p x k d : Word} : Heap.at h p = some (num 0, d) → Move M ⟨h, true, p, x, k⟩ ⟨h, false, p, d, k⟩
  | seq {h : Heap} {p x k d a b : Word} : Heap.at h p = some (num 1, d) → Heap.at h d = some (a, b) →
      Move M ⟨h, true, p, x, k⟩ ⟨(h.push (num 0, b)).push (ptr h.size, k), true, a, x, ptr (h.size + 1)⟩
  | both {h : Heap} {p x k d a b : Word} : Heap.at h p = some (num 2, d) → Heap.at h d = some (a, b) →
      Move M ⟨h, true, p, x, k⟩ ⟨((h.push (b, x)).push (num 1, ptr h.size)).push (ptr (h.size + 1), k), true, a, x, ptr (h.size + 2)⟩
  | branch {h : Heap} {p x k d a b t y : Word} : Heap.at h p = some (num 3, d) → Heap.at h d = some (a, b) → Heap.at h x = some (t, y) →
      Move M ⟨h, true, p, x, k⟩ ⟨h, true, if t = num 0 then b else a, y, k⟩
  | call {h : Heap} {p x k d q w c e : Word} : Heap.at h p = some (num 4, d) → Heap.at h x = some (q, w) → Heap.at h q = some (c, e) →
      Move M ⟨h, true, p, x, k⟩ ⟨h, true, c, x, k⟩
  | prim {h : Heap} {p x k v : Word} {o : ℤ} : Heap.at h p = some (num 5, num o) → prim M ⟨h, true, p, x, k⟩ o x = some v →
      Move M ⟨h, true, p, x, k⟩ ⟨h, false, p, v, k⟩
  | idle {h : Heap} {p x : Word} {z : ℤ} : Move M ⟨h, false, p, x, num z⟩ ⟨h, false, p, x, num z⟩
  | next {h : Heap} {p x k f r q : Word} : Heap.at h k = some (f, r) → Heap.at h f = some (num 0, q) →
      Move M ⟨h, false, p, x, k⟩ ⟨h, true, q, x, r⟩
  | second {h : Heap} {p x k f r q b y : Word} : Heap.at h k = some (f, r) → Heap.at h f = some (num 1, q) → Heap.at h q = some (b, y) →
      Move M ⟨h, false, p, x, k⟩ ⟨(h.push (num 2, x)).push (ptr h.size, r), true, b, y, ptr (h.size + 1)⟩
  | join {h : Heap} {p x k f r q : Word} : Heap.at h k = some (f, r) → Heap.at h f = some (num 2, q) →
      Move M ⟨h, false, p, x, k⟩ ⟨h.push (q, x), false, p, ptr h.size, r⟩

theorem step_cases {s s' : State} (e : step M s = some s') : Move M s s' := by
  obtain ⟨h, busy, p, x, k⟩ := s
  cases busy with
  | true =>
    simp only [step, State.get, cons, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at e
    obtain ⟨i, d, hp, e⟩ := e
    split at e
    · simp only [Option.pure_def, Option.some.injEq] at e; subst e; exact .quote hp
    · simp only [Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq, Array.size_push] at e
      obtain ⟨a, b, hd, rfl⟩ := e; exact .seq hp hd
    · simp only [Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq, Array.size_push] at e
      obtain ⟨a, b, hd, rfl⟩ := e; exact .both hp hd
    · simp only [Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq] at e
      obtain ⟨a, b, hd, t, y, hx, rfl⟩ := e; exact .branch hp hd hx
    · simp only [Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq] at e
      obtain ⟨q, w, hx, c, e, hq, rfl⟩ := e; exact .call hp hx hq
    · split at e
      · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
        obtain ⟨v, hv, rfl⟩ := e; exact .prim hp hv
      · cases e
    · cases e
  | false =>
    simp only [step, State.get, cons, Bool.false_eq_true, ite_false] at e
    split at e
    · cases e; exact .idle
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at e
      obtain ⟨f, r, hk, i, q, hf, e⟩ := e
      split at e
      · simp only [Option.pure_def, Option.some.injEq] at e; subst e; exact .next hk hf
      · simp only [Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq, Array.size_push] at e
        obtain ⟨b, y, hq, rfl⟩ := e; exact .second hk hf hq
      · simp only [Option.pure_def, Option.some.injEq] at e; subst e; exact .join hk hf
      · cases e

/-! ### Steps -/

theorem steps_add : ∀ (m n : ℕ) (s : State), steps M (m + n) s = (steps M m s).bind (steps M n)
  | 0, n, s => by simp [steps]
  | m + 1, n, s => by
    rw [Nat.succ_add]
    change (step M s).bind (steps M (m + n)) = ((step M s).bind (steps M m)).bind _
    rw [Option.bind_assoc]
    exact congrArg _ (funext fun s' => steps_add m n s')

theorem steps_succ (t : ℕ) (s : State) : steps M (t + 1) s = (steps M t s).bind (step M) := by
  rw [steps_add]
  refine congrArg _ (funext fun s' => ?_)
  change (step M s').bind some = _
  exact Option.bind_fun_some _

/-- A state that has returned stays as it is. -/
theorem steps_done (h : Heap) (c v : Word) (z : ℤ) : ∀ t, steps M t ⟨h, false, c, v, num z⟩ = some ⟨h, false, c, v, num z⟩
  | 0 => rfl
  | t + 1 => (steps_succ t _).trans (by rw [steps_done h c v z t]; rfl)

/-- There is one result, whatever numbers of steps are given for it. -/
theorem result_unique {s : State} {t t' : ℕ} {h₁ h₂ : Heap} {c c' v₁ v₂ : Word} {z z' : ℤ} (e : steps M t s = some ⟨h₁, false, c, v₁, num z⟩)
    (e' : steps M t' s = some ⟨h₂, false, c', v₂, num z'⟩) : h₁ = h₂ ∧ v₁ = v₂ := by
  have key : ∀ {t t' : ℕ} {c c' : Word} {z z' : ℤ} {h₁ h₂ : Heap} {v₁ v₂ : Word}, t ≤ t' →
      steps M t s = some ⟨h₁, false, c, v₁, num z⟩ → steps M t' s = some ⟨h₂, false, c', v₂, num z'⟩ → h₁ = h₂ ∧ v₁ = v₂ := by
    intro t t' c c' z z' h₁ h₂ v₁ v₂ le e e'
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [steps_add, e, Option.bind_some, steps_done] at e'
    cases e'; exact ⟨rfl, rfl⟩
  rcases le_total t t' with le | le
  · exact key le e e'
  · exact (key le e' e).imp Eq.symm Eq.symm

theorem Runs.unique {S S' t t' : ℕ} {h h₁ h₂ : Heap} {p x v₁ v₂ : Word} (r : Runs M S t h p x h₁ v₁) (r' : Runs M S' t' h p x h₂ v₂) :
    h₁ = h₂ ∧ v₁ = v₂ :=
  let ⟨⟨_, _, e⟩, _⟩ := r; let ⟨⟨_, _, e'⟩, _⟩ := r'; result_unique e e'

/-- Returning takes a step: no program is for free. -/
theorem Runs.pos {S t : ℕ} {h h' : Heap} {p x v : Word} (r : Runs M S t h p x h' v) : 1 ≤ t := by
  obtain ⟨⟨c, z, e⟩, -⟩ := r
  rcases t with _ | t
  · cases e
  · omega

theorem Within.larger {h : Heap} {ds : List Word} {S S' : ℕ} (w : Within h ds S) (le : S ≤ S') : Within h ds S' :=
  let ⟨F, c, a, b⟩ := w; ⟨F, c.trans le, a, b⟩

/-- Larger bounds are weaker. -/
theorem Runs.mono {S S' t t' : ℕ} {h h' : Heap} {p x v : Word} (r : Runs M S t h p x h' v) (hS : S ≤ S') (ht : t ≤ t') : Runs M S' t' h p x h' v := by
  obtain ⟨⟨c, z, e⟩, w⟩ := r
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  refine ⟨⟨c, z, by rw [steps_add, e, Option.bind_some, steps_done]⟩, fun i hi s hs => ?_⟩
  rcases le_total i t with le | le
  · exact (w i le s hs).larger hS
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [steps_add, e, Option.bind_some, steps_done] at hs
    cases hs
    exact (w t le_rfl _ e).larger hS

/-! ### What a step can write -/

/-- The words that can be reached in the heap `h` from the words `ds`. -/
inductive Seen (h : Heap) (ds : List Word) : Word → Prop
  | root {w : Word} : w ∈ ds → Seen h ds w
  | left {w u v : Word} : Seen h ds w → Heap.at h w = some (u, v) → Seen h ds u
  | right {w u v : Word} : Seen h ds w → Heap.at h w = some (u, v) → Seen h ds v

/-- The numbers that a step can make: `0`, `1`, `2`, numbers of `L` bits, numbers from the tape. -/
def Small (M : Machine) (z : ℤ) : Prop := z.natAbs ≤ 2 ∨ z.natAbs < 2 ^ M.L ∨ ∃ y ∈ M.tape, z = (y : ℕ)

/-- A word that a step may write if the heap was `h`, the registers `ds`, and it has made `j` pairs already. -/
def New (M : Machine) (h : Heap) (ds : List Word) (j : ℕ) (w : Word) : Prop :=
  (∃ z, w = num z ∧ Small M z) ∨ Seen h ds w ∨ ∃ i < j, w = ptr (h.size + i)

/-- The registers. -/
def State.regs (s : State) : List Word := [s.code, s.val, s.stack]

theorem prim_new {s : State} {o : ℤ} {x v : Word} {ds : List Word} (hx : Seen s.heap ds x)
    (e : prim M s o x = some v) (j : ℕ) : New M s.heap ds j v := by
  unfold prim at e
  split_ifs at e with h0 h1 h2
  · cases e; exact .inr (.inl hx)
  · cases e; exact .inl ⟨_, rfl, .inr (.inl (by simpa using Nat.lt_two_pow_self))⟩
  · split at e
    · simp only [Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := e
      exact .inl ⟨_, rfl, .inr (.inr ⟨z, List.mem_of_getElem? hz, rfl⟩)⟩
    · cases e
  all_goals
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, State.get] at e
    obtain ⟨u, w, hu, e⟩ := e
  · cases e; exact .inr (.inl (hx.left hu))
  · cases e; exact .inr (.inl (hx.right hu))
  · · split at e
      · simp only [Option.bind_eq_some_iff] at e
        obtain ⟨z, -, e⟩ := e
        split_ifs at e with h5
        cases e; exact .inl ⟨z, rfl, .inr (.inl h5)⟩
      · cases e

/-- **What a step can write.** It makes the pairs `ps`, at most three. Every word in them and in the registers is a number as in `Small`, or could be
reached before, or is the address of a pair made earlier in the same step. The old pairs stay. -/
theorem step_shape {s s' : State} (e : step M s = some s') :
    ∃ ps : List (Word × Word), ps.length ≤ 3 ∧ s'.heap = s.heap ++ ps.toArray ∧ (∀ w ∈ s'.regs, New M s.heap s.regs ps.length w) ∧
      ∀ (j : ℕ) (q : Word × Word), ps[j]? = some q → New M s.heap s.regs j q.1 ∧ New M s.heap s.regs j q.2 := by
  have c0 : ∀ s : State, Seen s.heap s.regs s.code := fun s => .root (by simp [State.regs])
  have x0 : ∀ s : State, Seen s.heap s.regs s.val := fun s => .root (by simp [State.regs])
  have k0 : ∀ s : State, Seen s.heap s.regs s.stack := fun s => .root (by simp [State.regs])
  have old : ∀ {h : Heap} {ds : List Word} {j : ℕ} {w : Word}, Seen h ds w → New M h ds j w := fun a => .inr (.inl a)
  have one : ∀ {h : Heap} {ds : List Word} {j : ℕ} {z : ℤ}, z.natAbs ≤ 2 → New M h ds j (num z) := fun a => .inl ⟨_, rfl, .inl a⟩
  have fresh : ∀ {h : Heap} {ds : List Word} {j : ℕ} (i : ℕ), i < j → New M h ds j (ptr (h.size + i)) := fun i a => .inr (.inr ⟨i, a, rfl⟩)
  have C := c0 s
  have X := x0 s
  have K := k0 s
  cases step_cases e with
  | quote hp =>
    refine ⟨[], by simp, by simp, ?_, by simp⟩
    simp only [State.regs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨old C, old (C.right hp), old K⟩
  | @seq h p x k d a b hp hd =>
    refine ⟨[(num 0, b), (ptr h.size, k)], by simp, by simp [← Array.toList_inj], ?_, ?_⟩
    · simp only [State.regs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨old ((C.right hp).left hd), old X, fresh 1 (by simp)⟩
    · rintro (_ | _ | j) q hq <;> simp at hq <;> subst hq
      · exact ⟨one (by simp), old ((C.right hp).right hd)⟩
      · exact ⟨fresh 0 (by simp), old K⟩
  | @both h p x k d a b hp hd =>
    refine ⟨[(b, x), (num 1, ptr h.size), (ptr (h.size + 1), k)], by simp, by simp [← Array.toList_inj], ?_, ?_⟩
    · simp only [State.regs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨old ((C.right hp).left hd), old X, fresh 2 (by simp)⟩
    · rintro (_ | _ | _ | j) q hq <;> simp at hq <;> subst hq
      · exact ⟨old ((C.right hp).right hd), old X⟩
      · exact ⟨one (by simp), fresh 0 (by simp)⟩
      · exact ⟨fresh 1 (by simp), old K⟩
  | @branch h p x k d a b t y hp hd hx =>
    refine ⟨[], by simp, by simp, ?_, by simp⟩
    simp only [State.regs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, old (X.right hx), old K⟩
    split_ifs
    · exact old ((C.right hp).right hd)
    · exact old ((C.right hp).left hd)
  | call hp hx hq =>
    refine ⟨[], by simp, by simp, ?_, by simp⟩
    simp only [State.regs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨old ((X.left hx).left hq), old X, old K⟩
  | prim hp hv =>
    refine ⟨[], by simp, by simp, ?_, by simp⟩
    simp only [State.regs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨old C, prim_new X hv _, old K⟩
  | idle =>
    refine ⟨[], by simp, by simp, ?_, by simp⟩
    simp only [State.regs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨old C, old X, old K⟩
  | next hk hf =>
    refine ⟨[], by simp, by simp, ?_, by simp⟩
    simp only [State.regs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨old ((K.left hk).right hf), old X, old (K.right hk)⟩
  | @second h p x k f r q b y hk hf hq =>
    refine ⟨[(num 2, x), (ptr h.size, r)], by simp, by simp [← Array.toList_inj], ?_, ?_⟩
    · simp only [State.regs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨old (((K.left hk).right hf).left hq), old (((K.left hk).right hf).right hq), fresh 1 (by simp)⟩
    · rintro (_ | _ | j) q hq <;> simp at hq <;> subst hq
      · exact ⟨one (by simp), old X⟩
      · exact ⟨fresh 0 (by simp), old (K.right hk)⟩
  | @join h p x k f r q hk hf =>
    refine ⟨[(q, x)], by simp, by simp, ?_, ?_⟩
    · simp only [State.regs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨old C, fresh 0 (by simp), old (K.right hk)⟩
    · rintro (_ | j) q hq <;> simp at hq <;> subst hq
      exact ⟨old ((K.left hk).right hf), old X⟩

end RangeLIS.Final
