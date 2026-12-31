import RangeLIS.Machine.RunFacts

/-!
# A step looks at three pairs, and nothing is for free

* `step_local`: a step depends on the registers and on at most **three** pairs of the heap; `steps_local`: `t` steps on at most `3 t`. In any other
  heap of the same size that agrees at these addresses the machine does the same and makes the same pairs.
* `run_local`: the same for a run.

`MustRead.lean` uses this: no programs answer correctly without having looked at the array.
-/

set_option autoImplicit false

namespace RangeLIS.Final

open Word

variable {M : Machine}

/-- The address in a word. -/
def Word.adr : Word → Finset ℕ
  | num _ => ∅
  | ptr a => {a}

theorem adr_card (w : Word) : w.adr.card ≤ 1 := by cases w <;> simp [Word.adr]

/-- Two heaps look the same at the addresses in `F`. -/
def Agree (F : Finset ℕ) (h g : Heap) : Prop := h.size = g.size ∧ ∀ a ∈ F, g[a]? = h[a]?

theorem Agree.at {F : Finset ℕ} {h g : Heap} (e : Agree F h g) {w : Word} {q : Word × Word} (m : w.adr ⊆ F) (hq : Heap.at h w = some q) :
    Heap.at g w = some q := by
  cases w with
  | num z => cases hq
  | ptr a => exact (e.2 a (m (by simp [Word.adr]))).trans hq

theorem Agree.append {F : Finset ℕ} {h g : Heap} (e : Agree F h g) (ps : List (Word × Word)) {G : Finset ℕ} (sub : ∀ a ∈ G, a < h.size → a ∈ F) :
    Agree G (h ++ ps.toArray) (g ++ ps.toArray) := by
  refine ⟨by simp [e.1], fun a ha => ?_⟩
  rw [Array.getElem?_append, Array.getElem?_append, ← e.1]
  split_ifs with lt
  · exact e.2 a (sub a ha lt)
  · rfl

/-- **A step depends on at most three pairs.** -/
theorem step_local {s s' : State} (e : step M s = some s') : ∃ (F : Finset ℕ) (ps : List (Word × Word)), F.card ≤ 3 ∧
    s'.heap = s.heap ++ ps.toArray ∧ ∀ g : Heap, Agree F s.heap g →
      step M ⟨g, s.busy, s.code, s.val, s.stack⟩ = some ⟨g ++ ps.toArray, s'.busy, s'.code, s'.val, s'.stack⟩ := by
  have three : ∀ u v w : Word, (u.adr ∪ v.adr ∪ w.adr).card ≤ 3 := fun u v w =>
    (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add (adr_card u) (adr_card v))) (adr_card w))
  have i1 : ∀ u v w : Word, u.adr ⊆ u.adr ∪ v.adr ∪ w.adr := fun u v w => Finset.subset_union_left.trans Finset.subset_union_left
  have i2 : ∀ u v w : Word, v.adr ⊆ u.adr ∪ v.adr ∪ w.adr := fun u v w => Finset.subset_union_right.trans Finset.subset_union_left
  have i3 : ∀ u v w : Word, w.adr ⊆ u.adr ∪ v.adr ∪ w.adr := fun u v w => Finset.subset_union_right
  cases step_cases e with
  | @quote h p x k d hp =>
    refine ⟨p.adr ∪ p.adr ∪ p.adr, [], three _ _ _, by simp, fun g a => ?_⟩
    simp [step, State.get, a.at (i1 _ _ _) hp]
  | @seq h p x k d a b hp hd =>
    refine ⟨p.adr ∪ d.adr ∪ d.adr, [(num 0, b), (ptr h.size, k)], three _ _ _, by simp [← Array.toList_inj], fun g a => ?_⟩
    simp [step, State.get, a.at (i1 _ _ _) hp, a.at (i2 _ _ _) hd, cons, a.1, ← Array.toList_inj]
  | @both h p x k d a b hp hd =>
    refine ⟨p.adr ∪ d.adr ∪ d.adr, [(b, x), (num 1, ptr h.size), (ptr (h.size + 1), k)], three _ _ _, by simp [← Array.toList_inj], fun g a => ?_⟩
    simp [step, State.get, a.at (i1 _ _ _) hp, a.at (i2 _ _ _) hd, cons, a.1, ← Array.toList_inj]
  | @branch h p x k d a b t y hp hd hx =>
    refine ⟨p.adr ∪ d.adr ∪ x.adr, [], three _ _ _, by simp, fun g a => ?_⟩
    simp [step, State.get, a.at (i1 _ _ _) hp, a.at (i2 _ _ _) hd, a.at (i3 _ _ _) hx]
  | @call h p x k d q w c e hp hx hq =>
    refine ⟨p.adr ∪ x.adr ∪ q.adr, [], three _ _ _, by simp, fun g a => ?_⟩
    simp [step, State.get, a.at (i1 _ _ _) hp, a.at (i2 _ _ _) hx, a.at (i3 _ _ _) hq]
  | @prim h p x k v o hp hv =>
    refine ⟨p.adr ∪ x.adr ∪ x.adr, [], three _ _ _, by simp, fun g a => ?_⟩
    have : prim M ⟨g, true, p, x, k⟩ o x = some v := by
      cases hx : Heap.at h x with
      | none =>
        rw [← hv]; unfold prim
        split_ifs with h0 h1 h2 <;> try rfl
        all_goals
          exfalso; unfold prim at hv
          simp [h0, h1, h2, State.get, hx] at hv
      | some q =>
        rw [← hv]; unfold prim
        simp only [State.get, hx, a.at (i2 _ _ _) hx]
    simp [step, State.get, a.at (i1 _ _ _) hp, this]
  | @idle h p x z =>
    exact ⟨(num 0).adr ∪ (num 0).adr ∪ (num 0).adr, [], three _ _ _, by simp, fun g a => by simp [step]⟩
  | @next h p x k f r q hk hf =>
    refine ⟨k.adr ∪ f.adr ∪ f.adr, [], three _ _ _, by simp, fun g a => ?_⟩
    obtain ⟨b, rfl, -⟩ := at_some hk
    simp [step, State.get, a.at (i1 _ _ _) hk, a.at (i2 _ _ _) hf]
  | @second h p x k f r q b y hk hf hq =>
    refine ⟨k.adr ∪ f.adr ∪ q.adr, [(num 2, x), (ptr h.size, r)], three _ _ _, by simp [← Array.toList_inj], fun g a => ?_⟩
    obtain ⟨b, rfl, -⟩ := at_some hk
    simp [step, State.get, a.at (i1 _ _ _) hk, a.at (i2 _ _ _) hf, a.at (i3 _ _ _) hq, cons, a.1, ← Array.toList_inj]
  | @join h p x k f r q hk hf =>
    refine ⟨k.adr ∪ f.adr ∪ f.adr, [(q, x)], three _ _ _, by simp, fun g a => ?_⟩
    obtain ⟨b, rfl, -⟩ := at_some hk
    simp [step, State.get, a.at (i1 _ _ _) hk, a.at (i2 _ _ _) hf, cons, a.1, ← Array.toList_inj]

/-- **`t` steps depend on at most `3 t` pairs.** -/
theorem steps_local : ∀ (t : ℕ) {s s' : State}, steps M t s = some s' → ∃ (F : Finset ℕ) (ps : List (Word × Word)), F.card ≤ 3 * t ∧
    s'.heap = s.heap ++ ps.toArray ∧ ∀ g : Heap, Agree F s.heap g →
      steps M t ⟨g, s.busy, s.code, s.val, s.stack⟩ = some ⟨g ++ ps.toArray, s'.busy, s'.code, s'.val, s'.stack⟩
  | 0, s, _, e => by cases e; exact ⟨∅, [], by simp, by simp, fun g _ => by simp [steps]⟩
  | t + 1, s, s', e => by
    obtain ⟨u, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨F, ps, cF, hF, lF⟩ := step_local e1
    obtain ⟨G, qs, cG, hG, lG⟩ := steps_local t e2
    refine ⟨F ∪ G, ps ++ qs, (Finset.card_union_le _ _).trans (by omega), ?_, fun g a => ?_⟩
    · rw [hG, hF, Array.append_assoc]; simp
    · have a1 : Agree F s.heap g := ⟨a.1, fun b hb => a.2 b (Finset.mem_union_left _ hb)⟩
      have a2 : Agree G u.heap (g ++ ps.toArray) := by
        rw [hF]; exact a.append ps fun b hb _ => Finset.mem_union_right _ hb
      change (step M _).bind (steps M t) = _
      rw [lF g a1, Option.bind_some, lG _ a2, Array.append_assoc]; simp

theorem run_local {S t : ℕ} {h h' : Heap} {p x v : Word} (r : Runs M S t h p x h' v) : ∃ (F : Finset ℕ) (ps : List (Word × Word)), F.card ≤ 3 * t ∧
    h' = h ++ ps.toArray ∧ ∀ (g : Heap) (S' t' : ℕ) (g' : Heap) (v' : Word), Agree F h g → Runs M S' t' g p x g' v' → g' = g ++ ps.toArray ∧ v' = v := by
  obtain ⟨⟨c, z, e⟩, -⟩ := r
  obtain ⟨F, ps, cF, hF, lF⟩ := steps_local t e
  exact ⟨F, ps, cF, hF, fun g S' t' g' v' a ⟨⟨_, _, e'⟩, _⟩ => result_unique e' (lF g a)⟩

end RangeLIS.Final
