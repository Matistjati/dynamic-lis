import RangeLIS.Machine.Facts

/-!
# What every run of the machine of `Statement.lean` respects

For every program, whatever it does:
* `Fine`: all numbers in the heap and in the registers fit into a word, and every address is smaller than the address of the pair in which it stands
  (so there are no cycles), or than the size of the heap. `Fine.steps`: this stays true.
* `steps_grow`: old pairs are never touched, and `t` steps make at most `3 t` pairs. So all addresses are below the first size plus `3 t`.
* `Within.steps`: if `S` pairs are in use at the start, at most `S + 3 i` are in use after `i` steps. So a bound for the memory **between** operations and
  one for the time of an operation give the bound for **every moment** which `Runs` asks for (`Runs.of_steps`).
* `load_fine`, `load_grow`: loading a tree.
-/

set_option autoImplicit false

namespace RangeLIS.Final

open Word

variable {M : Machine}

/-! ### Numbers fit and addresses go down -/

/-- A number of `L` bits, or an address below `n`. -/
def Word.Ok (L n : ℕ) : Word → Prop
  | num z => z.natAbs < 2 ^ L
  | ptr a => a < n

theorem Word.Ok.mono {L n m : ℕ} (le : n ≤ m) : ∀ {w : Word}, w.Ok L n → w.Ok L m
  | num _, h => h
  | ptr _, h => lt_of_lt_of_le h le

/-- Everything in the heap and in the words `ds` fits into words, and addresses go down. -/
structure Fine (L : ℕ) (h : Heap) (ds : List Word) : Prop where
  heap : ∀ (a : ℕ) (q : Word × Word), h[a]? = some q → q.1.Ok L a ∧ q.2.Ok L a
  regs : ∀ w ∈ ds, w.Ok L h.size

theorem at_some {h : Heap} {w : Word} {q : Word × Word} (e : Heap.at h w = some q) : ∃ a, w = ptr a ∧ h[a]? = some q ∧ a < h.size := by
  cases w with
  | num z => cases e
  | ptr a => exact ⟨a, rfl, e, (Array.getElem?_eq_some_iff.1 e).1⟩

theorem Fine.seen {L : ℕ} {h : Heap} {ds : List Word} (f : Fine L h ds) {w : Word} (s : Seen h ds w) : w.Ok L h.size := by
  induction s with
  | root m => exact f.regs _ m
  | left _ e _ => obtain ⟨a, -, e, lt⟩ := at_some e; exact (f.heap a _ e).1.mono lt.le
  | right _ e _ => obtain ⟨a, -, e, lt⟩ := at_some e; exact (f.heap a _ e).2.mono lt.le

/-- The machine has words that can hold `0`, `1`, `2` and what stands on the tape. -/
def Machine.Good (M : Machine) : Prop := 2 ≤ M.L ∧ ∀ y ∈ M.tape, y < 2 ^ M.L

theorem Machine.Good.small (g : M.Good) {z : ℤ} (s : Small M z) : z.natAbs < 2 ^ M.L := by
  rcases s with s | s | ⟨y, m, rfl⟩
  · exact lt_of_lt_of_le (show z.natAbs < 2 ^ 2 by omega) (Nat.pow_le_pow_right (by norm_num) g.1)
  · exact s
  · simpa using g.2 y m

theorem Fine.new (g : M.Good) {h : Heap} {ds : List Word} (f : Fine M.L h ds) {j : ℕ} {w : Word} (s : New M h ds j w) : w.Ok M.L (h.size + j) := by
  rcases s with ⟨z, rfl, hz⟩ | s | ⟨i, lt, rfl⟩
  · exact g.small hz
  · exact (f.seen s).mono (Nat.le_add_right _ _)
  · exact Nat.add_lt_add_left lt _

/-- What is in a heap with some pairs behind it. -/
theorem get_append {h : Heap} {ps : List (Word × Word)} {a : ℕ} {q : Word × Word} (e : (h ++ ps.toArray)[a]? = some q) :
    h[a]? = some q ∨ ∃ j, a = h.size + j ∧ ps[j]? = some q := by
  rw [Array.getElem?_append] at e
  split_ifs at e with lt
  · exact .inl e
  · exact .inr ⟨a - h.size, by omega, by simpa using e⟩

theorem Fine.step (g : M.Good) {s s' : State} (f : Fine M.L s.heap s.regs) (e : step M s = some s') : Fine M.L s'.heap s'.regs := by
  obtain ⟨ps, -, eh, hr, hp⟩ := step_shape e
  constructor
  · intro a q hq
    rw [eh] at hq
    rcases get_append hq with hs | ⟨j, rfl, hs⟩
    · exact f.heap a q hs
    · exact ⟨f.new g (hp j q hs).1, f.new g (hp j q hs).2⟩
  · intro w hw
    rw [eh]
    simpa using f.new g (hr w hw)

/-- **Every number that is made fits into a word, every address is that of a pair that exists, and there are no cycles**, at every moment. -/
theorem Fine.steps (g : M.Good) : ∀ (t : ℕ) {s s' : State}, Fine M.L s.heap s.regs → steps M t s = some s' → Fine M.L s'.heap s'.regs
  | 0, _, _, f, e => by cases e; exact f
  | t + 1, _, _, f, e => by
    obtain ⟨u, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    exact Fine.steps g t (f.step g e1) e2

/-! ### Old pairs stay, and three new ones for each step -/

theorem steps_grow : ∀ (t : ℕ) {s s' : State}, steps M t s = some s' → ∃ ps : List (Word × Word), ps.length ≤ 3 * t ∧ s'.heap = s.heap ++ ps.toArray
  | 0, _, _, e => by cases e; exact ⟨[], by simp, by simp⟩
  | t + 1, _, _, e => by
    obtain ⟨u, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨ps, l, eh, -⟩ := step_shape e1
    obtain ⟨qs, l', eh'⟩ := steps_grow t e2
    exact ⟨ps ++ qs, by rw [List.length_append]; omega, by rw [eh', eh, Array.append_assoc]; simp⟩

theorem Runs.grow {S t : ℕ} {h h' : Heap} {p x v : Word} (r : Runs M S t h p x h' v) :
    ∃ ps : List (Word × Word), ps.length ≤ 3 * t ∧ h' = h ++ ps.toArray :=
  let ⟨⟨_, _, e⟩, _⟩ := r; steps_grow t e

/-- **A run never changes a pair that exists.** -/
theorem Runs.old {S t : ℕ} {h h' : Heap} {p x v : Word} (r : Runs M S t h p x h' v) {a : ℕ} (ha : a < h.size) : h'[a]? = h[a]? := by
  obtain ⟨ps, -, rfl⟩ := r.grow
  rw [Array.getElem?_append, ite_eq_left ha]

/-- **At most `3 t` pairs are made in `t` steps**; so all addresses are below `h.size + 3 t`. -/
theorem Runs.size {S t : ℕ} {h h' : Heap} {p x v : Word} (r : Runs M S t h p x h' v) : h.size ≤ h'.size ∧ h'.size ≤ h.size + 3 * t := by
  obtain ⟨ps, l, rfl⟩ := r.grow
  simp only [Array.size_append, List.size_toArray]; omega

theorem Runs.fine (g : M.Good) {S t : ℕ} {h h' : Heap} {p x v : Word} (r : Runs M S t h p x h' v) (f : Fine M.L h [p, x]) :
    Fine M.L h' [v] := by
  obtain ⟨⟨c, z, e⟩, -⟩ := r
  have := Fine.steps g t (s := ⟨h, true, p, x, num 0⟩) ⟨f.heap, fun w hw => by
    simp only [State.regs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact f.regs _ (by simp)
    · exact f.regs _ (by simp)
    · exact Nat.two_pow_pos _⟩ e
  exact ⟨this.heap, fun w hw => this.regs w (by simp [State.regs] at hw ⊢; exact .inr (.inl hw))⟩

/-! ### The memory at every moment -/

/-- One step needs at most three pairs more. `p` is a word that is kept besides the registers. -/
theorem Within.step {s s' : State} {p : Word} {S : ℕ} (w : Within s.heap (p :: s.regs) S) (e : step M s = some s') :
    Within s'.heap (p :: s'.regs) (S + 3) := by
  obtain ⟨F, card, roots, closed⟩ := w
  obtain ⟨ps, len, eh, hr, hp⟩ := step_shape e
  have seen : ∀ {w : Word}, Seen s.heap s.regs w → ∀ a, w = ptr a → a ∈ F := by
    intro w sw
    induction sw with
    | root m => rintro a rfl; exact roots a (List.mem_cons_of_mem _ m)
    | left _ e ih => obtain ⟨b, hb, e, -⟩ := at_some e; exact fun a ha => closed b (ih b hb) _ e a (.inl ha)
    | right _ e ih => obtain ⟨b, hb, e, -⟩ := at_some e; exact fun a ha => closed b (ih b hb) _ e a (.inr ha)
  let G := F ∪ (Finset.range ps.length).image (s.heap.size + ·)
  have new : ∀ {j : ℕ} {w : Word}, j ≤ ps.length → New M s.heap s.regs j w → ∀ a, w = ptr a → a ∈ G := by
    rintro j w le (⟨z, rfl, -⟩ | sw | ⟨i, lt, rfl⟩) a ha
    · cases ha
    · exact Finset.mem_union_left _ (seen sw a ha)
    · cases ha; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
  refine ⟨G, ?_, ?_, ?_⟩
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add card (Finset.card_image_le.trans ?_))
    rw [Finset.card_range]; exact len
  · intro a ha
    rcases List.mem_cons.1 ha with ha | ha
    · exact Finset.mem_union_left _ (roots a (ha ▸ List.mem_cons_self))
    · exact new le_rfl (hr _ ha) a rfl
  · intro a ha q hq b hb
    rw [eh] at hq
    rcases get_append hq with hs | ⟨j, rfl, hs⟩
    · have : a ∈ F := by
        rcases Finset.mem_union.1 ha with ha | ha
        · exact ha
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
          have := (Array.getElem?_eq_some_iff.1 hs).1; omega
      exact Finset.mem_union_left _ (closed a this q hs b hb)
    · have lt : j < ps.length := (List.getElem?_eq_some_iff.1 hs).1
      rcases hb with hb | hb
      · exact new lt.le (hp j q hs).1 b hb
      · exact new lt.le (hp j q hs).2 b hb

theorem Within.steps : ∀ (t : ℕ) {s s' : State} {p : Word} {S : ℕ}, Within s.heap (p :: s.regs) S → steps M t s = some s' →
    Within s'.heap (p :: s'.regs) (S + 3 * t)
  | 0, _, _, _, _, w, e => by cases e; exact w
  | t + 1, _, _, _, _, w, e => by
    obtain ⟨u, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    exact (Within.steps t (w.step e1) e2).larger (by omega)

/-- **The memory during a run is bounded by that before it and by its steps.** -/
theorem Runs.of_steps {S t : ℕ} {h h' : Heap} {p x c v : Word} {z : ℤ} (w : Within h [p, x] S)
    (e : steps M t ⟨h, true, p, x, num 0⟩ = some ⟨h', false, c, v, num z⟩) : Runs M (S + 3 * t) t h p x h' v := by
  refine ⟨⟨c, z, e⟩, fun i hi s hs => ?_⟩
  obtain ⟨F, card, roots, closed⟩ := w
  have w' : Within (⟨h, true, p, x, num 0⟩ : State).heap (p :: (⟨h, true, p, x, num 0⟩ : State).regs) S :=
    ⟨F, card, fun a ha => roots a (by simpa [State.regs] using ha), closed⟩
  exact (w'.steps i hs).larger (by omega)

/-- What is in use at the end is part of the bound. -/
theorem Runs.within {S t : ℕ} {h h' : Heap} {p x v : Word} (r : Runs M S t h p x h' v) : Within h' [p, v] S := by
  obtain ⟨⟨c, z, e⟩, w⟩ := r
  obtain ⟨F, card, roots, closed⟩ := w t le_rfl _ e
  exact ⟨F, card, fun a ha => roots a (by simp at ha ⊢; tauto), closed⟩

end RangeLIS.Final
