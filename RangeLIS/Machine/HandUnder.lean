import RangeLIS.Machine.HeapSpace

/-!
# A run with something under its stack

`Final.Runs` starts with the empty stack. **`under`** (in `HandFrame.lean`): the same program also runs with any stack `k`, in at most as many steps, returns the same word, and has at every moment at most the pairs of the
first run in use and those that `k` reaches.

The two runs make their pairs at the same addresses, but the lowest stack pair ends in `num 0` in one and in `k` in the other, and it stays in the heap. So the second heap is not an extension of the
first. What is the same is all that can be reached from the result: `Keeps`. A property of a stored word that is to be carried over must be stable under `Keeps`, not only under `Ext`.

Here: `Solid`, `Keeps` and the relation `Twins` between the two heaps.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Under

open RangeLIS.Machine.Sim
open Final (Word Heap Within)
open Final.Word

/-! ### Sets of pairs without holes -/

def InS (D : Set ℕ) (w : Word) : Prop := ∀ a, w = ptr a → a ∈ D

/-- All pairs of `D` exist, and nothing outside `D` can be reached from them. -/
def Solid (D : Set ℕ) (h : Heap) : Prop := ∀ a ∈ D, ∃ u v, h[a]? = some (u, v) ∧ InS D u ∧ InS D v

variable {D E K : Set ℕ} {h h' : Heap} {u v w k₀ : Word} {S : ℕ}

theorem InS.num (z : ℤ) : InS D (num z) := fun _ e => by cases e
theorem InS.mono (i : InS D w) (le : D ⊆ E) : InS E w := fun a e => le (i a e)

theorem Solid.ext (s : Solid D h) (e : Ext h h') : Solid D h' := fun a ha => let ⟨u, v, h1, h2⟩ := s a ha; ⟨u, v, e a _ h1, h2⟩

theorem Solid.union (s : Solid D h) (t : Solid E h) : Solid (D ∪ E) h := fun a ha => ha.elim
  (fun ha => let ⟨u, v, h1, h2, h3⟩ := s a ha; ⟨u, v, h1, h2.mono Set.subset_union_left, h3.mono Set.subset_union_left⟩)
  (fun ha => let ⟨u, v, h1, h2, h3⟩ := t a ha; ⟨u, v, h1, h2.mono Set.subset_union_right, h3.mono Set.subset_union_right⟩)

theorem Solid.at (s : Solid D h) (i : InS D w) (e : h.at w = some (u, v)) : InS D u ∧ InS D v := by
  cases w with
  | num z => cases e
  | ptr a =>
    obtain ⟨u', v', h1, h2⟩ := s a (i a rfl)
    cases h1.symm.trans e
    exact h2

/-- All pairs that stand for a tree. -/
def trees (h : Heap) : Set ℕ := {a | ∃ y, Rep h (ptr a) y}

theorem trees_solid (h : Heap) : Solid (trees h) h := by
  rintro a ⟨y, hy⟩
  cases y with
  | int z => cases show ptr a = num z from hy
  | pair x y =>
    obtain ⟨b, u, v, e, h1, h2, h3⟩ := hy
    cases e
    exact ⟨u, v, h1, fun b hb => ⟨x, hb ▸ h2⟩, fun b hb => ⟨y, hb ▸ h3⟩⟩

theorem trees_in {y : V} (r : Rep h w y) : InS (trees h) w := fun a e => ⟨y, e ▸ r⟩

/-- Words that stand for trees reach a set without holes. -/
theorem solid_of {ds : List Word} (r : Within h ds S) (t : ∀ d ∈ ds, ∃ y, Rep h d y) : ∃ G : Finset ℕ, G.card ≤ S ∧ Solid ↑G h ∧ ∀ d ∈ ds, InS ↑G d := by
  classical
  obtain ⟨F, f1, f2, f3⟩ := within_iff.1 r
  refine ⟨F.filter (· ∈ trees h), (Finset.card_filter_le _ _).trans f1, fun a ha => ?_, fun d hd _ e => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
    obtain ⟨u, v, e, h3, h4⟩ := trees_solid h a h2
    exact ⟨u, v, e, fun b hb => Finset.mem_filter.2 ⟨f3 a h1 _ e b (.inl hb), h3 b hb⟩, fun b hb => Finset.mem_filter.2 ⟨f3 a h1 _ e b (.inr hb), h4 b hb⟩⟩
  · obtain ⟨y, hy⟩ := t d hd
    exact Finset.mem_filter.2 ⟨f2 d hd _ e, trees_in hy _ e⟩

theorem Solid.closed {G : Finset ℕ} (s : Solid ↑G h) : Closed G h := fun a ha p hp b hb => by
  obtain ⟨u, v, e, h1, h2⟩ := s a ha
  cases e.symm.trans hp
  exact hb.elim (h1 b) (h2 b)

/-! ### What a word reaches is the same -/

/-- Everything that `w` reaches in `h` is the same in `h'`. -/
def Keeps (h h' : Heap) (w : Word) : Prop := ∃ D : Set ℕ, Solid D h ∧ InS D w ∧ ∀ a ∈ D, h'[a]? = h[a]?

theorem Keeps.of_ext {y : V} (r : Rep h w y) (e : Ext h h') : Keeps h h' w := ⟨_, trees_solid h, trees_in r, fun a ha => by
  obtain ⟨u, v, h1, -⟩ := trees_solid h a ha
  rw [h1, e a _ h1]⟩

theorem Keeps.at (r : Keeps h h' w) (e : h.at w = some (u, v)) : h'.at w = some (u, v) ∧ Keeps h h' u ∧ Keeps h h' v := by
  obtain ⟨D, h1, h2, h3⟩ := r
  obtain ⟨h4, h5⟩ := h1.at h2 e
  cases w with
  | num z => cases e
  | ptr a => exact ⟨(h3 a (h2 a rfl)).trans e, ⟨D, h1, h4, h3⟩, ⟨D, h1, h5, h3⟩⟩

theorem Keeps.rep (y : V) : ∀ {w : Word}, Keeps h h' w → Rep h w y → Rep h' w y := by
  induction y with
  | int _ => exact fun _ r => r
  | pair x y ih₁ ih₂ =>
    rintro _ k ⟨a, u, v, rfl, h1, h2, h3⟩
    obtain ⟨h4, h5, h6⟩ := k.at (u := u) (v := v) h1
    exact ⟨a, u, v, rfl, h4, ih₁ h5 h2, ih₂ h6 h3⟩

theorem Keeps.within (k : Keeps h h' w) (r : Within h [w] S) : Within h' [w] S := by
  classical
  obtain ⟨D, h1, h2, h3⟩ := k
  obtain ⟨F, f1, f2, f3⟩ := within_iff.1 r
  refine within_iff.2 ⟨F.filter (· ∈ D), (Finset.card_filter_le _ _).trans f1, fun d hd a e => ?_, fun a ha p hp b hb => ?_⟩
  · cases List.mem_singleton.1 hd
    exact Finset.mem_filter.2 ⟨f2 w (by simp) a e, h2 a e⟩
  · obtain ⟨h4, h5⟩ := Finset.mem_filter.1 ha
    obtain ⟨u, v, e, h6, h7⟩ := h1 a h5
    rw [h3 a h5, e] at hp
    cases hp
    exact Finset.mem_filter.2 ⟨f3 a h4 _ e b hb, hb.elim (h6 b) (h7 b)⟩

/-! ### Twin heaps -/

/-- The rest of the stack in the two runs: the bottom is `num 0` in the first and `k₀` in the second. -/
def Tail (K : Set ℕ) (k₀ r r' : Word) : Prop := (r = num 0 ∧ r' = k₀) ∨ ∃ b ∈ K, r = ptr b ∧ r' = ptr b

theorem Tail.mono {r r' : Word} (t : Tail K k₀ r r') (le : K ⊆ E) : Tail E k₀ r r' := t.imp_right fun ⟨b, hb, e⟩ => ⟨b, le hb, e⟩

/-- `D`: pairs that are data, `K`: pairs of the stack. Nothing is said about others. -/
structure Twins (D K : Set ℕ) (k₀ : Word) (h h' : Heap) : Prop where
  size : h'.size = h.size
  data : Solid D h
  same : ∀ a ∈ D, h'[a]? = h[a]?
  cells : ∀ a ∈ K, ∃ f r r', h[a]? = some (f, r) ∧ h'[a]? = some (f, r') ∧ InS D f ∧ Tail K k₀ r r'

theorem Twins.at (t : Twins D K k₀ h h') (i : InS D w) (e : h.at w = some (u, v)) : h'.at w = some (u, v) ∧ InS D u ∧ InS D v := by
  refine ⟨?_, t.data.at i e⟩
  cases w with
  | num z => cases e
  | ptr a => exact (t.same a (i a rfl)).trans e

theorem Twins.top (t : Twins D K k₀ h h') {r r' f q : Word} (i : Tail K k₀ r r') (e : h.at r = some (f, q)) : ∃ q', h'.at r' = some (f, q') ∧ InS D f ∧ Tail K k₀ q q' := by
  obtain ⟨rfl, -⟩ | ⟨b, hb, rfl, rfl⟩ := i
  · cases e
  · obtain ⟨f', q₁, q', h1, h2, h3⟩ := t.cells b hb
    cases h1.symm.trans e
    exact ⟨q', h2, h3⟩

theorem get_cons (h : Heap) (u v : Word) (a : ℕ) : (Final.cons h u v).1[a]? = if a = h.size then some (u, v) else h[a]? := by simp only [Final.cons, Array.getElem?_push]

theorem lt_size {a : ℕ} {p : Word × Word} (e : h[a]? = some p) : a ≠ h.size := by
  rintro rfl
  simp at e

/-- A new pair of data in both heaps. -/
theorem Twins.cons (t : Twins D K k₀ h h') (hu : InS D u) (hv : InS D v) : Twins (insert h.size D) K k₀ (Final.cons h u v).1 (Final.cons h' u v).1 ∧
    (Final.cons h' u v).2 = (Final.cons h u v).2 ∧ InS (insert h.size D) (Final.cons h u v).2 := by
  have le : D ⊆ insert h.size D := Set.subset_insert _ _
  refine ⟨⟨by rw [size_cons, size_cons, t.size], fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩, congrArg ptr t.size, fun a e => by cases e; exact Set.mem_insert _ _⟩
  · rw [get_cons]
    split_ifs with e
    · exact ⟨u, v, rfl, hu.mono le, hv.mono le⟩
    · obtain ⟨x, y, h1, h2, h3⟩ := t.data a (ha.resolve_left e)
      exact ⟨x, y, h1, h2.mono le, h3.mono le⟩
  · rw [get_cons, get_cons, t.size]
    split_ifs with e
    · rfl
    · exact t.same a (ha.resolve_left e)
  · obtain ⟨f, r, r', h1, h2, h3, h4⟩ := t.cells a ha
    have ne := lt_size h1
    exact ⟨f, r, r', by rw [get_cons, ite_eq_right ne, h1], by rw [get_cons, t.size, ite_eq_right ne, h2], h3.mono le, h4⟩

/-- A new pair of the stack in both heaps. -/
theorem Twins.frame (t : Twins D K k₀ h h') {f r r' : Word} (hf : InS D f) (hr : Tail K k₀ r r') : Twins D (insert h.size K) k₀ (Final.cons h f r).1 (Final.cons h' f r').1 ∧
    Tail (insert h.size K) k₀ (Final.cons h f r).2 (Final.cons h' f r').2 := by
  have le : K ⊆ insert h.size K := Set.subset_insert _ _
  refine ⟨⟨by rw [size_cons, size_cons, t.size], fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩, .inr ⟨_, Set.mem_insert _ _, rfl, congrArg ptr t.size⟩⟩
  · obtain ⟨x, y, h1, h2⟩ := t.data a ha
    exact ⟨x, y, by rw [get_cons, ite_eq_right (lt_size h1), h1], h2⟩
  · obtain ⟨x, y, h1, h2⟩ := t.data a ha
    rw [get_cons, get_cons, t.size, ite_eq_right (lt_size h1), ite_eq_right (lt_size h1), t.same a ha]
  · rw [get_cons, get_cons, t.size]
    split_ifs with c
    · exact ⟨f, r, r', rfl, rfl, hf, hr.mono le⟩
    · obtain ⟨f', r₁, r₂, h1, h2, h3, h4⟩ := t.cells a (ha.resolve_left c)
      exact ⟨f', r₁, r₂, h1, h2, h3, h4.mono le⟩

theorem Twins.push2 (t : Twins D K k₀ h h') {f g r r' : Word} (hf : InS D f) (hg : InS D g) (hr : Tail K k₀ r r') : ∃ D' K', D ⊆ D' ∧ K ⊆ K' ∧
    Twins D' K' k₀ (push2 h f g r).1 (push2 h' f g r').1 ∧ Tail K' k₀ (push2 h f g r).2 (push2 h' f g r').2 := by
  obtain ⟨t', e, i⟩ := t.cons hf hg
  have := t'.frame i hr
  refine ⟨insert h.size D, insert (Final.cons h f g).1.size K, Set.subset_insert _ _, Set.subset_insert _ _, ?_⟩
  rw [Sim.push2, Sim.push2, e]
  exact this

end RangeLIS.Machine.Under
