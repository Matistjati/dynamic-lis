import RangeLIS.Machine.HandFrame

/-!
# Small programs on words

A certificate says which TREE a program returns. For memory one must know which WORDS are in the result: that the state in a new pair is the same word as before, not a copy. Here for the small
programs between two calls: `Shape` describes a value down to given words, `Adm c X Y t`: on a value of shape `X` the program `c` returns one of shape `Y` after at most `t` steps, with every stack.
`To`: from the start of one program to the start of another, with the shapes of the two stacks.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Under

open RangeLIS.Machine.Sim
open Final (Word Heap Within)
open Final.Word

/-- A pair of two shapes, a given word, or any word for a given tree. -/
inductive Shape
  | word (w : Word)
  | tree (v : V)
  | two (a b : Shape)

open Shape

def Is (h : Heap) : Word → Shape → Prop
  | x, word w => x = w
  | x, tree v => Rep h x v
  | x, two a b => ∃ u v, h.at x = some (u, v) ∧ Is h u a ∧ Is h v b

variable {h h' h'' : Heap} {u v w x y k p : Word} {X Y Z R K K' K'' : Shape} {a b c c' c'' : V} {M : Final.Machine} {t t' : ℕ} {s s' s'' : Final.State}

theorem at_ext (e : Ext h h') {q : Word × Word} (i : h.at w = some q) : h'.at w = some q := by
  cases w with
  | num z => cases i
  | ptr a => exact e a q i

theorem Is.ext (e : Ext h h') : ∀ {X : Shape} {x : Word}, Is h x X → Is h' x X
  | word _, _, i => i
  | tree _, _, i => Rep.mono e i
  | two _ _, _, ⟨u, v, h1, h2, h3⟩ => ⟨u, v, at_ext e h1, h2.ext e, h3.ext e⟩

theorem cons_at (h : Heap) (u v : Word) : (Final.cons h u v).1.at (Final.cons h u v).2 = some (u, v) := by simp [Final.cons, Final.Heap.at]

theorem Is.cons (i : Is h u X) (j : Is h v Y) : Is (Final.cons h u v).1 (Final.cons h u v).2 (two X Y) := ⟨u, v, cons_at h u v, i.ext (Ext.cons _ _ _), j.ext (Ext.cons _ _ _)⟩

/-- A code is a pair with a number. -/
theorem code_at {o : ℤ} {d : V} (r : Rep h p (.pair (.int o) d)) : ∃ q, h.at p = some (num o, q) ∧ Rep h q d := by
  obtain ⟨_, u, v, rfl, h1, h2, h3⟩ := r
  cases show u = num o from h2
  exact ⟨v, h1, h3⟩

theorem parts_at (r : Rep h p (.pair a b)) : ∃ u v, h.at p = some (u, v) ∧ Rep h u a ∧ Rep h v b := let ⟨_, u, v, e, h1, h2⟩ := r; ⟨u, v, e ▸ h1, h2⟩

theorem pair_rep (e : h.at x = some (u, v)) (r : Rep h u a) (r' : Rep h v b) : Rep h x (.pair a b) := by
  cases x with
  | num z => cases e
  | ptr p => exact ⟨p, u, v, rfl, e, r, r'⟩

/-! ### Steps -/

theorem one (r : StepR M s s') : Final.steps M 1 s = some s' := by simp [Final.steps, step_of r]

theorem more {i j : ℕ} (e : Final.steps M i s = some s') (e' : Final.steps M j s' = some s'') : Final.steps M (i + j) s = some s'' := by rw [steps_add, e]; exact e'

/-- The frames of `seq` and `both` as shapes. -/
def after₀ (b : V) (K : Shape) : Shape := two (two (word (num 0)) (tree b)) K
def after₂ (X K : Shape) : Shape := two (two (word (num 2)) X) K

/-- `c` on `X` returns `Y`. -/
def Adm (M : Final.Machine) (c : V) (X Y : Shape) (t : ℕ) : Prop := ∀ (h : Heap) (p x k : Word), Rep h p c → Is h x X →
  ∃ m ≤ t, ∃ h' y c', Final.steps M m ⟨h, true, p, x, k⟩ = some ⟨h', false, c', y, k⟩ ∧ Is h' y Y

/-- From the start of `c` on `X` to the start of `c'` on `X'`. -/
def To (M : Final.Machine) (t : ℕ) (c : V) (X K : Shape) (c' : V) (X' K' : Shape) : Prop := ∀ (h : Heap) (p x k : Word), Rep h p c → Is h x X → Is h k K →
  ∃ m ≤ t, ∃ h' p' x' k', Final.steps M m ⟨h, true, p, x, k⟩ = some ⟨h', true, p', x', k'⟩ ∧ Rep h' p' c' ∧ Is h' x' X' ∧ Is h' k' K'

theorem Adm.mono (i : Adm M c X Y t) (l : t ≤ t') : Adm M c X Y t' := fun h p x k hp hx => let ⟨m, l', r⟩ := i h p x k hp hx; ⟨m, l'.trans l, r⟩

theorem To.trans {X' X'' : Shape} (i : To M t c X K c' X' K') (j : To M t' c' X' K' c'' X'' K'') : To M (t + t') c X K c'' X'' K'' := fun h p x k hp hx hk => by
  obtain ⟨m, l, h', p', x', k', e, h1, h2, h3⟩ := i h p x k hp hx hk
  obtain ⟨m', l', h'', p'', x'', k'', e', r⟩ := j h' p' x' k' h1 h2 h3
  exact ⟨m + m', Nat.add_le_add l l', h'', p'', x'', k'', more e e', r⟩

theorem To.mono {X' : Shape} (i : To M t c X K c' X' K') (l : t ≤ t') : To M t' c X K c' X' K' := fun h p x k hp hx hk => let ⟨m, l', r⟩ := i h p x k hp hx hk; ⟨m, l'.trans l, r⟩

theorem Adm.quote (v : V) : Adm M (Machine.quote v) X (tree v) 1 := fun h p x k hp _ => by
  obtain ⟨q, h1, h2⟩ := code_at hp
  exact ⟨1, le_rfl, h, q, p, one (.quote h1), h2⟩

theorem Adm.quote_num (z : ℤ) : Adm M (Machine.quote (.int z)) X (word (num z)) 1 := Adm.quote (.int z)

theorem Adm.prim {o : ℕ} (e : ∀ (s : Final.State) (x : Word), Is s.heap x X → ∃ r, Final.prim M s o x = some r ∧ Is s.heap r Y) : Adm M (Machine.prim o) X Y 1 := fun h p x k hp hx => by
  obtain ⟨q, h1, h2⟩ := code_at hp
  cases show q = Word.num o from h2
  obtain ⟨r, h3, h4⟩ := e ⟨h, true, p, x, k⟩ x hx
  exact ⟨1, le_rfl, h, r, p, one (.prim h1 h3), h4⟩

theorem Adm.ident : Adm M Machine.ident X X 1 := Adm.prim fun _ x i => ⟨x, rfl, i⟩
theorem Adm.fst : Adm M Machine.fst (two X Y) X 1 := Adm.prim fun _ _ ⟨u, v, h1, h2, _⟩ => ⟨u, by simp [Final.prim, Final.State.get, h1], h2⟩
theorem Adm.snd : Adm M Machine.snd (two X Y) Y 1 := Adm.prim fun _ _ ⟨u, v, h1, _, h3⟩ => ⟨v, by simp [Final.prim, Final.State.get, h1], h3⟩

theorem Adm.add {i j : ℤ} (l : (i + j).natAbs < 2 ^ M.L) : Adm M (Machine.prim 3) (two (word (num i)) (word (num j))) (word (num (i + j))) 1 :=
  Adm.prim fun _ _ ⟨u, v, h1, h2, h3⟩ => by
    cases show u = _ from h2
    cases show v = _ from h3
    exact ⟨num (i + j), by simp [Final.prim, Final.State.get, h1, Final.arith, l], rfl⟩

/-- `seq`: the second program starts with the stack as it was. -/
theorem To.seq (i : Adm M a X Y t) : To M (t + 2) (seq a b) X K b Y K := fun h p x k hp hx hk => by
  obtain ⟨d, h1, h2⟩ := code_at hp
  obtain ⟨pa, pb, h3, h4, h5⟩ := parts_at h2
  have e1 : Ext h (push2 h (Word.num 0) pb k).1 := (Ext.cons _ _ _).trans (Ext.cons _ _ _)
  obtain ⟨m, l, h', y, c', e, r⟩ := i _ pa x (push2 h (Word.num 0) pb k).2 (h4.mono e1) (hx.ext e1)
  have e2 := steps_ext m e
  have s1 := at_ext e2 (cons_at (Final.cons h (Word.num 0) pb).1 (Final.cons h (Word.num 0) pb).2 k)
  have s2 := at_ext e2 (at_ext (Ext.cons _ _ _) (cons_at h (Word.num 0) pb))
  exact ⟨1 + m + 1, by omega, h', pb, y, k, more (more (one (.seq h1 h3)) e) (one (.ret0 s1 s2)), h5.mono (e1.trans e2), r, hk.ext (e1.trans e2)⟩

/-- The first program of `seq`: the second waits. -/
theorem To.enter : To M 1 (Machine.seq a b) X K a X (after₀ b K) := fun h p x k hp hx hk => by
  obtain ⟨d, h1, h2⟩ := code_at hp
  obtain ⟨pa, pb, h3, h4, h5⟩ := parts_at h2
  have e1 : Ext h (push2 h (Word.num 0) pb k).1 := (Ext.cons _ _ _).trans (Ext.cons _ _ _)
  exact ⟨1, le_rfl, _, pa, x, _, one (.seq h1 h3), h4.mono e1, hx.ext e1, (Is.cons (X := word (num 0)) (Y := tree b) rfl h5).cons (hk.ext (Ext.cons _ _ _))⟩

/-- `both`: while the second program works, the first result is on the stack, not the argument. -/
theorem To.both (i : Adm M a X Y t) : To M (t + 2) (both a b) X K b X (after₂ Y K) := fun h p x k hp hx hk => by
  obtain ⟨d, h1, h2⟩ := code_at hp
  obtain ⟨pa, pb, h3, h4, h5⟩ := parts_at h2
  have e0 := Ext.cons h pb x
  have e1 : Ext h (push2 (Final.cons h pb x).1 (num 1) (Final.cons h pb x).2 k).1 := e0.trans ((Ext.cons _ _ _).trans (Ext.cons _ _ _))
  obtain ⟨m, l, h', y, c', e, r⟩ := i _ pa x (push2 (Final.cons h pb x).1 (num 1) (Final.cons h pb x).2 k).2 (h4.mono e1) (hx.ext e1)
  have e2 := steps_ext m e
  have s1 := at_ext e2 (cons_at (Final.cons (Final.cons h pb x).1 (num 1) (Final.cons h pb x).2).1 (Final.cons (Final.cons h pb x).1 (num 1) (Final.cons h pb x).2).2 k)
  have s2 := at_ext e2 (at_ext (Ext.cons _ _ _) (cons_at (Final.cons h pb x).1 (num 1) (Final.cons h pb x).2))
  have s3 := at_ext e2 (at_ext ((Ext.cons _ _ _).trans (Ext.cons _ _ _)) (cons_at h pb x))
  have e3 : Ext h' (push2 h' (num 2) y k).1 := (Ext.cons _ _ _).trans (Ext.cons _ _ _)
  exact ⟨1 + m + 1, by omega, _, pb, x, _, more (more (one (.both h1 h3)) e) (one (.ret1 s1 s2 s3)), h5.mono (e1.trans (e2.trans e3)), hx.ext (e1.trans (e2.trans e3)),
    (Is.cons (X := word (num 2)) (Y := Y) rfl r).cons (hk.ext ((e1.trans e2).trans (Ext.cons _ _ _)))⟩

theorem To.call (i : ∀ h x, Is h x X → ∃ f y, h.at x = some (f, y) ∧ ∃ q r, h.at f = some (q, r) ∧ Rep h q c) : To M 1 call X K c X K := fun h p x k hp hx hk => by
  obtain ⟨d, h1, -⟩ := code_at hp
  obtain ⟨f, y, h2, q, r, h3, h4⟩ := i h x hx
  exact ⟨1, le_rfl, h, q, x, k, one (.call h1 h2 h3), h4, hx, hk⟩

theorem To.branch_true {A B : Shape} : To M 1 (branch a b) (two (two A B) X) K a X K := fun h p x k hp hx hk => by
  obtain ⟨d, h1, h2⟩ := code_at hp
  obtain ⟨pa, pb, h3, h4, h5⟩ := parts_at h2
  obtain ⟨f, y, h6, ⟨_, _, h7, -⟩, h8⟩ := hx
  have ne : f ≠ num 0 := by rintro rfl; cases h7
  exact ⟨1, le_rfl, h, _, y, k, one (.branch h1 h3 h6), by rw [ite_eq_right ne]; exact h4, h8, hk⟩

theorem To.branch_false : To M 1 (branch a b) (two (word (num 0)) X) K b X K := fun h p x k hp hx hk => by
  obtain ⟨d, h1, h2⟩ := code_at hp
  obtain ⟨pa, pb, h3, h4, h5⟩ := parts_at h2
  obtain ⟨f, y, h6, rfl, h8⟩ := hx
  exact ⟨1, le_rfl, h, _, y, k, one (.branch h1 h3 h6), by rw [ite_eq_left rfl]; exact h5, h8, hk⟩

/-! ### Returning -/

/-- The end of `both`. -/
theorem pop₂ (hy : Is h y Y) (hk : Is h k (after₂ R K)) (c : Word) : ∃ h' v k', Final.steps M 1 ⟨h, false, c, y, k⟩ = some ⟨h', false, c, v, k'⟩ ∧ Is h' v (two R Y) ∧ Is h' k' K := by
  obtain ⟨f, k', h1, ⟨_, r, h2, rfl, h3⟩, h4⟩ := hk
  exact ⟨_, _, k', one (.ret2 h1 h2), h3.cons hy, h4.ext (Ext.cons _ _ _)⟩

/-- A result goes to a waiting `both`, and the pair to a waiting `seq`. -/
theorem back (hy : Is h y Y) (hk : Is h k (after₂ R (after₀ b K))) (c : Word) :
    ∃ h' p' x' k', Final.steps M 2 ⟨h, false, c, y, k⟩ = some ⟨h', true, p', x', k'⟩ ∧ Rep h' p' b ∧ Is h' x' (two R Y) ∧ Is h' k' K := by
  obtain ⟨h', v, k', e, h1, f, k'', h2, ⟨_, r, h3, rfl, h4⟩, h5⟩ := pop₂ (M := M) hy hk c
  exact ⟨h', r, v, k'', more e (one (.ret0 h2 h3)), h4, h1, h5⟩

theorem Adm.of_to {X' : Shape} (i : ∀ k, To M t c X (word k) c' X' (word k)) (j : Adm M c' X' Y t') : Adm M c X Y (t + t') := fun h p x k hp hx => by
  obtain ⟨m, l, h', p', x', k', e, h1, h2, rfl⟩ := i k h p x k hp hx rfl
  obtain ⟨m', l', h'', y, c'', e', r⟩ := j h' p' x' _ h1 h2
  exact ⟨m + m', Nat.add_le_add l l', h'', y, c'', more e e', r⟩

theorem Adm.seq (i : Adm M a X Y t) (j : Adm M b Y Z t') : Adm M (Machine.seq a b) X Z (t + 2 + t') := Adm.of_to (fun _ => To.seq i) j

theorem Adm.both (i : Adm M a X Y t) (j : Adm M b X Z t') : Adm M (Machine.both a b) X (two Y Z) (t + 2 + t' + 1) := fun h p x k hp hx => by
  obtain ⟨m, l, h', p', x', k', e, h1, h2, h3⟩ := To.both (K := word k) i h p x k hp hx rfl
  obtain ⟨m', l', h'', y, c'', e', r⟩ := j h' p' x' k' h1 h2
  obtain ⟨h₃, v, k'', e'', r', rfl⟩ := pop₂ (M := M) r (h3.ext (steps_ext m' e')) c''
  exact ⟨m + m' + 1, by omega, h₃, v, c'', more (more e e') e'', r'⟩

def Shape.at : List Bool → Shape → Shape
  | false :: p, two a _ => a.at p
  | true :: p, two _ b => b.at p
  | _, x => x

def Shape.has : List Bool → Shape → Bool
  | [], _ => true
  | false :: p, two a _ => a.has p
  | true :: p, two _ b => b.has p
  | _ :: _, _ => false

theorem Adm.path : ∀ (p : List Bool) (X : Shape), X.has p = true → Adm M (Machine.path p) X (X.at p) (3 * p.length + 1)
  | [], X, _ => by cases X <;> exact Adm.ident
  | [false], two a _, _ => by cases a <;> exact Adm.fst.mono (by simp)
  | [true], two _ b, _ => by cases b <;> exact Adm.snd.mono (by simp)
  | false :: q :: p, two a _, h => (Adm.fst.seq (Adm.path (q :: p) a h)).mono (by simp; omega)
  | true :: q :: p, two _ b, h => (Adm.snd.seq (Adm.path (q :: p) b h)).mono (by simp; omega)
  | false :: _, word _, h | true :: _, word _, h | false :: _, tree _, h | true :: _, tree _, h => absurd h (by simp [Shape.has])

end RangeLIS.Machine.Under
