import RangeLIS.Curve.HWeights
import RangeLIS.Curve.OPhys

/-!
# The way of the inputs, seen from the child

**Paper:** `lem:group-points`, `lem:frozen`, `lem:group-line`.

`Fits.way` speaks of the row of the parent: its names, its clips, its frozen profiles.  The desk speaks of the family of the group.  Both have the same rows and, on the names, the same clips; so a way (`High.Way`) goes over from one to the other.  Entries that do not exist may differ, hence a new last matrix.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.High

open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed Edit)

variable {S S' : Shape} {M M' N N' : Mat}

theorem feas_part (r : ∀ i, S'.Row i → S.Row i ∧ S'.adm i = S.adm i) (hs : S'.stop = S.stop) {i x : ℤ} (h : S'.Feas i x) : S.Feas i x :=
  ⟨(r i h.1).1, by rw [← (r i h.1).2]; exact h.2.1, by rw [← hs]; exact h.2.2⟩

theorem step_part (r : ∀ i, S'.Row i → S.Row i ∧ S'.adm i = S.adm i) (hs : S'.stop = S.stop) (h : OneStep S M M') (e : ∀ i x, S'.Feas i x → N i x = M i x) (e' : ∀ i x, S'.Feas i x → N' i x = M' i x) : OneStep S' N N' := by
  have f := fun {i x : ℤ} (h : S'.Feas i x) => feas_part r hs h
  have b : ∀ {A : ℤ → ℤ → Prop}, (∀ z x, A z x → S.Feas z x) → Boxed A → Boxed fun i x => S'.Feas i x ∧ A i x := by
    intro A sub h s t j k z x ⟨f1, a1⟩ ⟨f2, a2⟩ h1 h2 h3 h4
    have a := h s t j k z x a1 a2 h1 h2 h3 h4
    have rz : S'.Row z := ⟨f1.1.1.trans h1, h2.trans_lt f2.1.2⟩
    exact ⟨⟨rz, by rw [(r z rz).2]; exact (sub z x a).2.1, by rw [hs]; exact (sub z x a).2.2⟩, a⟩
  obtain ⟨A, h | h⟩ := h
  · exact ⟨fun i x => S'.Feas i x ∧ A i x, Or.inl ⟨fun _ _ a => a.1, b h.sub h.box, fun i x a => by rw [e i x a.1, e' i x a.1]; exact h.gain i x a.2,
      fun i x g a => by rw [e i x g, e' i x g]; exact h.same i x (f g) fun a' => a ⟨g, a'⟩⟩⟩
  · exact ⟨fun i x => S'.Feas i x ∧ A i x, Or.inr ⟨fun _ _ a => a.1, b h.sub h.box, fun i x a => by rw [e i x a.1, e' i x a.1]; exact h.gain i x a.2,
      fun i x g a => by rw [e i x g, e' i x g]; exact h.same i x (f g) fun a' => a ⟨g, a'⟩⟩⟩

/-- **A way on fewer rows, with another start that has the same entries.** -/
theorem Way.part {k : ℕ} (r : ∀ i, S'.Row i → S.Row i ∧ S'.adm i = S.adm i) (hs : S'.stop = S.stop) (up : ∀ i i', S'.Row i → S'.Row i' → i ≤ i' → S'.adm i ≤ S'.adm i') (h : Way S k M M') (e : ∀ i x, S'.Feas i x → N i x = M i x) :
    ∃ N', Way S' k N N' ∧ ∀ i x, S'.Feas i x → N' i x = M' i x := by
  have rise : ∀ {M : Mat}, Rising S M → Rising S' M := fun h s t j k a b c d e => h s t j k (r s a).1 b (feas_part r hs c) d (by rw [← hs]; exact e)
  induction h with
  | refl h => exact ⟨N, .refl (Low.rising_congr (rise h) e up), e⟩
  | @step k M M' M'' ps _ o s g ih =>
    obtain ⟨N', h', e'⟩ := ih e
    have a1 : ∀ w ∈ ps.map (fun w : ℤ × ℤ => (max w.1 S'.lo, min w.2 (S'.hi - 1))), OneStep (rowsOf S' w.1 w.2) N' M'' := by
      intro w' hw'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
      have key : ∀ i, (rowsOf S' (max w.1 S'.lo) (min w.2 (S'.hi - 1))).Row i → S'.Row i ∧ (rowsOf S w.1 w.2).Row i := fun i hi => by
        obtain ⟨a, b⟩ := hi
        simp only [rowsOf] at a b
        exact ⟨⟨by omega, by omega⟩, by change w.1 ≤ i; omega, by change i < w.2 + 1; omega⟩
      exact step_part (fun i hi => ⟨(key i hi).2, (r i (key i hi).1).2⟩) hs (o w hw) (fun i x c => e' i x ⟨(key i c.1).1, c.2⟩) fun _ _ _ => rfl
    have a2 : ∀ i x, S'.Feas i x → (∀ w ∈ ps.map (fun w : ℤ × ℤ => (max w.1 S'.lo, min w.2 (S'.hi - 1))), ¬(w.1 ≤ i ∧ i ≤ w.2)) → M'' i x = N' i x := fun i x c n => by
      rw [e' i x c]
      refine s i x (feas_part r hs c) fun w hw z => n _ (List.mem_map_of_mem hw) ⟨max_le z.1 c.1.1, le_min z.2 ?_⟩
      have := c.1.2; omega
    have := Way.step _ h' a1 a2 (rise g)
    rw [List.length_map] at this
    exact ⟨M'', this, fun _ _ _ => rfl⟩

end RangeLIS.Curve.High
