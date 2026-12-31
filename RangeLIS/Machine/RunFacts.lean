import RangeLIS.Machine.Safe

/-!
# Facts about whole runs (`Run`, `Play` of `Statement.lean`)

* `Run.unique`: operations and answers of a run are determined by programs, tape, array and policy. So `∃ es` in the three statements
  chooses nothing but the times, and these can only be too large.
* `Run.take`: the first `s'` operations of a run of `s` are the run of `s'`. So one event for `n ^ a` operations is one for all `s ≤ n ^ a`.
* `Run.mono`: larger `S` is weaker; `run_policy`: only what the policy says after the answers that occur matters.
* `RunTo`: `Run` with the last heap and state; `RunTo.size`: a run makes at most `3 · time + 4` pairs for each operation;
  `RunTo.fine`: all numbers that are ever stored fit into words, and all addresses are those of existing pairs.
* For runs from the start see `Addresses.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Final

open Word

variable {M : Machine}

/-! ### Loading a tree -/

/-- The number of pairs of a tree. -/
def Tree.size : Tree → ℕ
  | .num _ => 0
  | .pair a b => a.size + b.size + 1

theorem load_append : ∀ (T : Tree) (h : Heap), ∃ ps : List (Word × Word), ps.length = T.size ∧ (T.load h).1 = h ++ ps.toArray
  | .num _, h => ⟨[], rfl, by simp [Tree.load]⟩
  | .pair a b, h => by
    obtain ⟨ps, l, e⟩ := load_append a h
    obtain ⟨qs, l', e'⟩ := load_append b (a.load h).1
    refine ⟨ps ++ qs ++ [((a.load h).2, (b.load (a.load h).1).2)], by simp [l, l', Tree.size]; omega, ?_⟩
    change (b.load (a.load h).1).1.push _ = _
    rw [e', e]
    simp [← Array.toList_inj]

theorem load_size (T : Tree) (h : Heap) : (T.load h).1.size = h.size + T.size := by
  obtain ⟨ps, l, e⟩ := load_append T h
  rw [e, Array.size_append]; exact congrArg _ l

theorem Fine.push {L : ℕ} {h : Heap} {ds : List Word} (f : Fine L h ds) {u v : Word} (hu : u.Ok L h.size) (hv : v.Ok L h.size) :
    Fine L (h.push (u, v)) (ptr h.size :: ds) := by
  constructor
  · intro a q hq
    rw [Array.getElem?_push] at hq
    split_ifs at hq with e
    · cases hq; subst e; exact ⟨hu, hv⟩
    · exact f.heap a q hq
  · intro w hw
    rw [Array.size_push]
    rcases List.mem_cons.1 hw with rfl | hw
    · exact Nat.lt_succ_self _
    · exact (f.regs w hw).mono (Nat.le_succ _)

theorem Fine.load {L : ℕ} : ∀ (T : Tree) {h : Heap} {ds : List Word}, Fine L h ds → T.Fits L → Fine L (T.load h).1 ((T.load h).2 :: ds)
  | .num z, h, ds, f, t => ⟨f.heap, fun w hw => by
      rcases List.mem_cons.1 hw with rfl | hw
      · exact t
      · exact f.regs w hw⟩
  | .pair a b, h, ds, f, t => by
    have f1 := f.load a t.1
    have f2 := f1.load b t.2
    have := f2.push (u := (a.load h).2) (v := (b.load (a.load h).1).2) (f2.regs _ (by simp)) (f2.regs _ (by simp))
    exact ⟨this.heap, fun w hw => this.regs w (by
      rcases List.mem_cons.1 hw with rfl | hw
      · exact List.mem_cons_self
      · simp [hw])⟩

/-! ### Runs -/

/-- `Run`, with the heap and the state at the end. -/
def RunTo (M : Machine) (p : Word) (policy : List ℤ → Op) (S : ℕ) : ℕ → Heap → Word → List ℤ → List Event → Heap → Word → Prop
  | 0, h, d, _, es, h', d' => es = [] ∧ h' = h ∧ d' = d
  | s + 1, h, d, seen, es, H, D =>
    ∃ t h' v d' z es', Runs M S t (cons ((policy seen).tree.load h).1 d ((policy seen).tree.load h).2).1 p
        (cons ((policy seen).tree.load h).1 d ((policy seen).tree.load h).2).2 h' v ∧
      Heap.at h' v = some (d', num z) ∧ es = ⟨policy seen, z, t⟩ :: es' ∧ RunTo M p policy S s h' d' (z :: seen) es' H D

variable {p : Word} {policy : List ℤ → Op}

theorem run_iff {S : ℕ} : ∀ (s : ℕ) (h : Heap) (d : Word) (seen : List ℤ) (es : List Event),
    Run M p policy S s h d seen es ↔ ∃ h' d', RunTo M p policy S s h d seen es h' d'
  | 0, h, d, seen, es => by simp [Run, RunTo]
  | s + 1, h, d, seen, es => by
    simp only [Run, RunTo]
    constructor
    · rintro ⟨t, h', v, d', z, es', r, e, rfl, rest⟩
      obtain ⟨H, D, rest⟩ := (run_iff s _ _ _ _).1 rest
      exact ⟨H, D, t, h', v, d', z, es', r, e, rfl, rest⟩
    · rintro ⟨H, D, t, h', v, d', z, es', r, e, rfl, rest⟩
      exact ⟨t, h', v, d', z, es', r, e, rfl, (run_iff s _ _ _ _).2 ⟨H, D, rest⟩⟩

theorem Run.length {S : ℕ} : ∀ {s : ℕ} {h : Heap} {d : Word} {seen : List ℤ} {es : List Event}, Run M p policy S s h d seen es → es.length = s
  | 0, _, _, _, _, r => by rw [show _ = [] from r]; rfl
  | s + 1, _, _, _, _, r => by
    obtain ⟨t, h', v, d', z, es', -, -, rfl, rest⟩ := r
    rw [List.length_cons, rest.length]

/-- What happens is determined. Only the times can be given too large. -/
theorem Run.unique {S S' : ℕ} : ∀ {s : ℕ} {h : Heap} {d : Word} {seen : List ℤ} {es es' : List Event},
    Run M p policy S s h d seen es → Run M p policy S' s h d seen es' → es.map (fun e => (e.op, e.out)) = es'.map fun e => (e.op, e.out)
  | 0, _, _, _, _, _, r, r' => by rw [show _ = [] from r, show _ = [] from r']
  | s + 1, _, _, _, _, _, r, r' => by
    obtain ⟨t, h', v, d', z, es, r, e, rfl, rest⟩ := r
    obtain ⟨t₂, h₂, v₂, d₂, z₂, es₂, r₂, e₂, rfl, rest₂⟩ := r'
    obtain ⟨rfl, rfl⟩ := r.unique r₂
    rw [e] at e₂; cases e₂
    simp only [List.map_cons, rest.unique rest₂]

theorem Run.take {S : ℕ} : ∀ {s s' : ℕ} {h : Heap} {d : Word} {seen : List ℤ} {es : List Event}, s' ≤ s →
    Run M p policy S s h d seen es → Run M p policy S s' h d seen (es.take s')
  | _, 0, _, _, _, _, _, _ => by simp [Run]
  | s + 1, s' + 1, _, _, _, _, le, r => by
    obtain ⟨t, h', v, d', z, es, r, e, rfl, rest⟩ := r
    exact ⟨t, h', v, d', z, _, r, e, rfl, rest.take (by omega)⟩

theorem Run.mono {S S' : ℕ} (le : S ≤ S') : ∀ {s : ℕ} {h : Heap} {d : Word} {seen : List ℤ} {es : List Event},
    Run M p policy S s h d seen es → Run M p policy S' s h d seen es
  | 0, _, _, _, _, r => r
  | s + 1, _, _, _, _, r => by
    obtain ⟨t, h', v, d', z, es, r, e, rfl, rest⟩ := r
    exact ⟨t, h', v, d', z, _, r.mono le le_rfl, e, rfl, rest.mono le⟩

/-- Only what the policy says after the answers that occur matters: a policy that says the same there has the same run. So it is no loss that the
statements ask that a policy is in range after **every** list of answers. -/
theorem run_policy {S : ℕ} {π : List ℤ → Op} : ∀ {s : ℕ} {h : Heap} {d : Word} {seen : List ℤ} {es : List Event},
    (∀ k < s, π (((es.take k).map Event.out).reverse ++ seen) = policy (((es.take k).map Event.out).reverse ++ seen)) →
    Run M p policy S s h d seen es → Run M p π S s h d seen es
  | 0, _, _, _, _, _, r => r
  | s + 1, _, _, _, _, e, r => by
    obtain ⟨t, h', v, d', z, es, r, e', rfl, rest⟩ := r
    have e0 := e 0 (Nat.succ_pos _)
    simp only [List.take_zero, List.map_nil, List.reverse_nil, List.nil_append] at e0
    rw [← e0] at r ⊢
    exact ⟨t, h', v, d', z, _, r, e', rfl, run_policy (fun k hk => by simpa using e (k + 1) (by omega)) rest⟩

/-- The pairs that an operation needs. -/
theorem op_size (o : Op) : o.tree.size ≤ 3 := by
  cases o with
  | assign x v => cases v <;> simp [Op.tree, cell, Tree.size]
  | query l r => simp [Op.tree, Tree.size]

/-- **All pairs that a run makes**: three for each step and four for each operation. -/
theorem RunTo.size {S : ℕ} : ∀ {s : ℕ} {h h' : Heap} {d d' : Word} {seen : List ℤ} {es : List Event}, RunTo M p policy S s h d seen es h' d' →
    h.size ≤ h'.size ∧ h'.size ≤ h.size + (es.map fun e => 3 * e.time + 4).sum
  | 0, _, _, _, _, _, _, r => by obtain ⟨rfl, rfl, rfl⟩ := r; simp
  | s + 1, h, H, d, _, seen, _, r => by
    obtain ⟨t, h', v, d', z, es, r, e, rfl, rest⟩ := r
    have a := rest.size
    have b := r.size
    have c := op_size (policy seen)
    rw [cons, Array.size_push, load_size] at b
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **All numbers that are ever stored are words, and all addresses exist.** -/
theorem RunTo.fine (g : M.Good) {S : ℕ} (ok : ∀ seen, (policy seen).tree.Fits M.L) : ∀ {s : ℕ} {h h' : Heap} {d d' : Word} {seen : List ℤ}
    {es : List Event}, Fine M.L h [d, p] → RunTo M p policy S s h d seen es h' d' → Fine M.L h' [d', p]
  | 0, _, _, _, _, _, _, f, r => by obtain ⟨-, rfl, rfl⟩ := r; exact f
  | s + 1, h, H, d, _, seen, _, f, r => by
    obtain ⟨t, h', v, d', z, es, r, e, rfl, rest⟩ := r
    have f1 := f.load (policy seen).tree (ok seen)
    have f2 := f1.push (u := d) (v := ((policy seen).tree.load h).2) (f1.regs _ (by simp)) (f1.regs _ (by simp))
    have f3 : Fine M.L h' [v] := r.fine g ⟨f2.heap, fun w hw => f2.regs w (by simp [cons] at hw ⊢; tauto)⟩
    refine RunTo.fine g ok ⟨f3.heap, fun w hw => ?_⟩ rest
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact f3.seen (.left (.root List.mem_cons_self) e)
    · exact (f2.regs _ (by simp)).mono r.size.1

end RangeLIS.Final
