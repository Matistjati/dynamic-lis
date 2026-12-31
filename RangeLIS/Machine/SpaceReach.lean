import RangeLIS.Machine.HeapSpace

/-!
# How many pairs one word reaches

`Final.Within h ds S` counts what is reached from several words together. For the space of the state between two operations we follow the words of the state one by one:
`Rch h w S`: the word `w` stands for a tree, and at most `S` pairs are reached from it. All these pairs exist in `h` (`Clo`), so the bound stays true when the heap grows (`Rch.mono`):
pairs never change, so what is reached from an old word stays the same. This is why nothing has to be proved again for a word that is only kept.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Space

open Final (Word Heap Within)
open Final.Word
open Sim

variable {h h' : Heap} {F G : Finset ℕ} {u v w : Word} {x y : V} {S S' : ℕ}

/-- A set of pairs that exist, with everything that can be reached from it. -/
def Clo (F : Finset ℕ) (h : Heap) : Prop := ∀ a ∈ F, ∃ u v, h[a]? = some (u, v) ∧ In F u ∧ In F v

theorem Clo.mono (c : Clo F h) (e : Ext h h') : Clo F h' := fun a ha => let ⟨u, v, h1, h2, h3⟩ := c a ha; ⟨u, v, e _ _ h1, h2, h3⟩

theorem Clo.closed (c : Clo F h) : Closed F h := fun a ha p hp b hb => by
  obtain ⟨u, v, h1, h2, h3⟩ := c a ha
  cases hp.symm.trans h1
  exact hb.elim (h2 b) (h3 b)

theorem Clo.empty : Clo ∅ h := fun a ha => by simp at ha

theorem Clo.union (c : Clo F h) (d : Clo G h) : Clo (F ∪ G) h := fun a ha => by
  rcases Finset.mem_union.1 ha with ha | ha
  · obtain ⟨u, v, h1, h2, h3⟩ := c a ha
    exact ⟨u, v, h1, h2.mono Finset.subset_union_left, h3.mono Finset.subset_union_left⟩
  · obtain ⟨u, v, h1, h2, h3⟩ := d a ha
    exact ⟨u, v, h1, h2.mono Finset.subset_union_right, h3.mono Finset.subset_union_right⟩

theorem Clo.insert {a : ℕ} (c : Clo F h) (e : h[a]? = some (u, v)) (hu : In F u) (hv : In F v) : Clo (insert a F) h := fun b hb => by
  rcases Finset.mem_insert.1 hb with rfl | hb
  · exact ⟨u, v, e, hu.mono (Finset.subset_insert _ _), hv.mono (Finset.subset_insert _ _)⟩
  · obtain ⟨u, v, h1, h2, h3⟩ := c b hb
    exact ⟨u, v, h1, h2.mono (Finset.subset_insert _ _), h3.mono (Finset.subset_insert _ _)⟩

theorem get_cons (h : Heap) (u v : Word) : (Final.cons h u v).1[h.size]? = some (u, v) := by simp [Final.cons]

theorem in_ptr {a : ℕ} (ha : a ∈ F) : In F (ptr a) := fun b e => by cases e; exact ha

theorem Clo.cons (c : Clo F h) (hu : In F u) (hv : In F v) : Clo (Insert.insert h.size F) (Final.cons h u v).1 ∧ In (Insert.insert h.size F) (Final.cons h u v).2 :=
  ⟨(c.mono (Ext.cons h u v)).insert (get_cons h u v) hu hv, in_ptr (Finset.mem_insert_self _ _)⟩

/-- `w` stands for a tree and reaches at most `S` pairs. -/
def Rch (h : Heap) (w : Word) (S : ℕ) : Prop := ∃ (F : Finset ℕ) (y : V), F.card ≤ S ∧ Clo F h ∧ In F w ∧ Rep h w y

theorem Rch.mono (r : Rch h w S) (e : Ext h h') : Rch h' w S := let ⟨F, y, h1, h2, h3, h4⟩ := r; ⟨F, y, h1, h2.mono e, h3, h4.mono e⟩
theorem Rch.le (r : Rch h w S) (e : S ≤ S') : Rch h w S' := let ⟨F, y, h1, h2⟩ := r; ⟨F, y, h1.trans e, h2⟩
theorem Rch.num (z : ℤ) : Rch h (num z) 0 := ⟨∅, .int z, by simp, Clo.empty, In.num z, rfl⟩

theorem Rch.pair {a : ℕ} (e : h[a]? = some (u, v)) (r : Rch h u S) (r' : Rch h v S') : Rch h (ptr a) (S + S' + 1) := by
  obtain ⟨F, x, h1, h2, h3, h4⟩ := r
  obtain ⟨G, y, k1, k2, k3, k4⟩ := r'
  refine ⟨Insert.insert a (F ∪ G), .pair x y, ?_, (h2.union k2).insert e (h3.mono Finset.subset_union_left) (k3.mono Finset.subset_union_right),
    in_ptr (Finset.mem_insert_self _ _), ⟨a, u, v, rfl, e, h4, k4⟩⟩
  have := Finset.card_insert_le a (F ∪ G)
  have := Finset.card_union_le F G
  omega

theorem Rch.parts {a : ℕ} (e : h[a]? = some (u, v)) (r : Rch h (ptr a) S) : Rch h u S ∧ Rch h v S := by
  obtain ⟨F, y, h1, h2, h3, h4⟩ := r
  obtain ⟨u', v', k1, k2, k3⟩ := h2 a (h3 a rfl)
  cases k1.symm.trans e
  cases y with
  | int z => cases h4
  | pair x y =>
    obtain ⟨b, u', v', eb, k4, k5, k6⟩ := h4
    cases eb
    cases k4.symm.trans e
    exact ⟨⟨F, x, h1, h2, k2, k5⟩, ⟨F, y, h1, h2, k3, k6⟩⟩

/-- The pairs of the tree: a bound that does not see sharing. -/
theorem Rch.tree : ∀ {y : V} {w : Word}, Rep h w y → Rch h w y.pairs
  | .int z, _, r => by cases show _ = Word.num z from r; exact Rch.num z
  | .pair _ _, _, ⟨_, _, _, e, h1, h2, h3⟩ => by subst e; exact Rch.pair h1 (Rch.tree h2) (Rch.tree h3)

/-- From the count of `Statement.lean`: only pairs that stand for a tree are kept in the set. -/
theorem Rch.of_within {ds : List Word} (i : Within h ds S) (hw : w ∈ ds) (r : Rep h w y) : Rch h w S := by
  classical
  obtain ⟨F, h1, h2, h3⟩ := within_iff.1 i
  refine ⟨F.filter fun a => ∃ y, Rep h (ptr a) y, y, (Finset.card_filter_le _ _).trans h1, fun a ha => ?_, fun a e => ?_, r⟩
  · obtain ⟨ha, z, hz⟩ := Finset.mem_filter.1 ha
    cases z with
    | int z => cases hz
    | pair p q =>
      obtain ⟨b, u, v, eb, k1, k2, k3⟩ := hz
      cases eb
      exact ⟨u, v, k1, fun b e => Finset.mem_filter.2 ⟨h3 a ha _ k1 b (.inl e), p, e ▸ k2⟩, fun b e => Finset.mem_filter.2 ⟨h3 a ha _ k1 b (.inr e), q, e ▸ k3⟩⟩
  · exact Finset.mem_filter.2 ⟨h2 w hw a e, y, e ▸ r⟩

/-- Two words together. -/
theorem Rch.within (r : Rch h u S) (r' : Rch h v S') : Within h [u, v] (S + S') := by
  obtain ⟨F, _, h1, h2, h3, _⟩ := r
  obtain ⟨G, _, k1, k2, k3, _⟩ := r'
  refine within_iff.2 ⟨F ∪ G, (Finset.card_union_le F G).trans (by omega), fun w hw => ?_, (h2.union k2).closed⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  exacts [h3.mono Finset.subset_union_left, k3.mono Finset.subset_union_right]

/-- A word stands for one tree. -/
theorem rep_unique : ∀ {x y : V} {w : Word}, Rep h w x → Rep h w y → x = y
  | .int _, .int _, _, r, r' => by cases (show _ = Word.num _ from r).symm.trans r'; rfl
  | .int _, .pair _ _, _, r, ⟨_, _, _, e, _⟩ => by cases (show _ = Word.num _ from r).symm.trans e
  | .pair _ _, .int _, _, ⟨_, _, _, e, _⟩, r => by cases (show _ = Word.num _ from r).symm.trans e
  | .pair _ _, .pair _ _, _, ⟨_, _, _, e, h1, h2, h3⟩, ⟨_, _, _, e', k1, k2, k3⟩ => by
    subst e; cases e'; cases h1.symm.trans k1
    rw [rep_unique h2 k2, rep_unique h3 k3]

end RangeLIS.Machine.Space
