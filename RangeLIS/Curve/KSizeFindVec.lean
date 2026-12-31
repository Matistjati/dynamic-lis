import RangeLIS.Curve.DoorSizeSmall

/-!
# The size of the stored numbers, searches 2: lazy stores whose readers are known on their range only

**Paper:** `sec:formal`, "The size of the numbers".

`Vec.add_size`, `Vec.set_size` of paper 2 (`SizeVec.lean`) ask for a bound of the initial reader **at all integers**.  The readers of a live maximum (`Birth.base`) are right on their range only.
Here the same for a store with a right range: the reader is used only for the least value on an interval inside of `lo … hi` (`LeastIn`).  And a value that is set on no place of the range is not stored (`set_on`).

| here | says |
|---|---|
| `add_on`, `set_on` | one change |
| `runs_on` | the pieces of a list, each with a value at most `M`: both bounds grow by `length · M` |
| `all_on` | `setAll`: nothing grows |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps
open RangeLIS.BelowHalf.Store (Vec Cold Node setAll)
open DynLIS.CubeBlock.K3 (mid)

/-- The least values on intervals inside of `lo … hi` are small. -/
def LeastIn (C : Cold) (lo hi C₀ : ℤ) : Prop := ∀ l h, lo ≤ l → l ≤ h → h ≤ hi → |(C.least l h).val| ≤ C₀

variable {C : Cold} {lo hi C₀ O V M : ℤ} {s : ℤ} {t : Node} {v : Vec}

theorem top_on (hC : LeastIn C lo hi C₀) (hV : C₀ + O ≤ V) (h : Node.Fits O V s t) {a b : ℤ} (h1 : lo ≤ a) (h2 : a < b) (h3 : b ≤ hi + 1) : |s + (Node.top C t a b).val| ≤ V := by
  cases t with
  | cold =>
    have h4 := hC a (b - 1) h1 (by omega) (by omega); have h5 : |s| ≤ O := h
    simp only [Node.top]; rw [abs_le] at *; omega
  | flat v => exact h.2
  | tag k m l r => exact h.2.1

theorem whole_on (hC : LeastIn C lo hi C₀) (hV : C₀ + O ≤ V) (h : Node.Fits O V s t) (c : ℤ) {a b : ℤ} (h1 : lo ≤ a) (h2 : a < b) (h3 : b ≤ hi + 1) :
    Node.Fits (O + |c|) (V + |c|) s (Node.whole C false c a b t).val := by
  have key := top_on hC hV h h1 h2 h3
  -- a reader that is right on this interval, and small everywhere
  let C' : Cold := ⟨fun _ => return 0, fun l r => if l = a ∧ r = b - 1 then C.least l r else return 0⟩
  have C0 : 0 ≤ C₀ := (abs_nonneg _).trans (hC a (b - 1) h1 (by omega) (by omega))
  have e : Node.whole C false c a b t = Node.whole C' false c a b t := by
    cases t <;> simp [Node.whole, C']
  rw [e]
  refine Node.whole_add (C₀ := C₀) ⟨fun _ => by simpa [C'] using C0, fun l r => ?_⟩ hV h c a b
  simp only [C', val_ite]
  split_ifs with q
  · rw [q.1, q.2]; exact hC _ _ h1 (by omega) (by omega)
  · simpa using C0

theorem mid_in {a b : ℤ} (h : a + 2 ≤ b) : a < mid a b ∧ mid a b < b := by unfold mid; omega

/-- **Add `c`.** -/
theorem edit_add_on (hC : LeastIn C lo hi C₀) (hV : C₀ + O ≤ V) (l h c : ℤ) : ∀ (d : ℕ) (a b s : ℤ) (t : Node), Node.Fits O V s t → lo ≤ a → a < b → b ≤ hi + 1 →
    Node.Fits (O + |c|) (V + |c|) s (Node.edit C false l h d c a b t).val := by
  have nn := abs_nonneg c
  intro d
  induction d with
  | zero =>
    intro a b s t ht a1 a2 a3
    simp only [Node.edit, val_bind, val_ite]
    split_ifs with h1
    · exact ht.mono (by omega) (by omega)
    · exact whole_on hC hV ht c a1 a2 a3
  | succ d ih =>
    intro a b s t ht a1 a2 a3
    simp only [Node.edit, val_bind, val_ite, Bool.false_eq_true, ↓reduceIte, val_pure]
    split_ifs with h1 h2
    · exact ht.mono (by omega) (by omega)
    · exact whole_on hC hV ht c a1 a2 a3
    · obtain ⟨m1, m2⟩ := mid_in (a := a) (b := b) (by omega)
      obtain ⟨hl, hr⟩ := Node.tagOf_fits ht
      have h0 := ht.above
      have x := ih a (mid a b) _ _ hl a1 m1 (by omega)
      have y := ih (mid a b) b _ _ hr (by omega) m2 a3
      have x' := top_on hC (by omega) x a1 m1 (by omega)
      have y' := top_on hC (by omega) y (by omega) m2 a3
      refine ⟨by omega, ?_, x, y⟩
      simp only [abs_le] at x' y' ⊢; omega

/-- **Set to `c`**, seen from above.  If `l … h` has no place in the range, `c` may be anything. -/
theorem edit_set_on (hC : LeastIn C lo hi C₀) (hV : C₀ + O ≤ V) (l h : ℤ) : ∀ (d : ℕ) (c a b s : ℤ) (t : Node), Node.Fits O V s t → lo ≤ a → a < b → b ≤ hi + 1 → b - a ≤ 2 ^ d →
    ((∃ i, l ≤ i ∧ i ≤ h ∧ a ≤ i ∧ i < b) → |s + c| ≤ V) → Node.Fits O V s (Node.edit C true l h d c a b t).val := by
  intro d
  induction d with
  | zero =>
    intro c a b s t ht a1 a2 a3 a4 hc
    simp only [pow_zero] at a4
    simp only [Node.edit, val_bind, val_ite]
    split_ifs with h1
    · exact ht
    · exact ⟨ht.above, hc ⟨a, by omega, by omega, le_rfl, a2⟩⟩
  | succ d ih =>
    intro c a b s t ht a1 a2 a3 a4 hc
    simp only [Node.edit, val_bind, val_ite, ↓reduceIte, val_pure]
    split_ifs with h1 h2
    · exact ht
    · exact ⟨ht.above, hc ⟨a, by omega, by omega, le_rfl, a2⟩⟩
    · obtain ⟨m1, m2⟩ := mid_in (a := a) (b := b) (by omega)
      have a5 : mid a b - a ≤ 2 ^ d ∧ b - mid a b ≤ 2 ^ d := by
        rw [pow_succ] at a4; unfold mid; omega
      obtain ⟨hl, hr⟩ := Node.tagOf_fits ht
      have e : s + t.tagOf + (c - t.tagOf) = s + c := by ring
      have x := ih (c - t.tagOf) a (mid a b) _ _ hl a1 m1 (by omega) a5.1 fun ⟨i, i1, i2, i3, i4⟩ => e ▸ hc ⟨i, i1, i2, i3, by omega⟩
      have y := ih (c - t.tagOf) (mid a b) b _ _ hr (by omega) m2 a3 a5.2 fun ⟨i, i1, i2, i3, i4⟩ => e ▸ hc ⟨i, i1, i2, by omega, i4⟩
      have x' := top_on hC hV x a1 m1 (by omega)
      have y' := top_on hC hV y (by omega) m2 a3
      refine ⟨ht.above, ?_, x, y⟩
      simp only [abs_le] at x' y' ⊢; omega

/-! ### Stores -/

/-- The range and the depth of a store. -/
def OnRange (lo hi : ℤ) (v : Vec) : Prop := v.lo = lo ∧ v.hi = hi ∧ hi + 1 - lo ≤ 2 ^ v.d

theorem add_on (hC : LeastIn C lo hi C₀) (hV : C₀ + O ≤ V) (h0 : lo ≤ hi) (hv : OnRange lo hi v) (h : v.Fits O V) (l r c : ℤ) : (v.add C l r c).val.Fits (O + |c|) (V + |c|) := by
  obtain ⟨rfl, rfl, -⟩ := hv
  exact edit_add_on hC hV l r c _ _ _ _ _ h le_rfl (by omega) le_rfl

theorem set_on (hC : LeastIn C lo hi C₀) (hV : C₀ + O ≤ V) (h0 : lo ≤ hi) (hv : OnRange lo hi v) (h : v.Fits O V) (l r : ℤ) {c : ℤ} (hc : ∀ i, l ≤ i → i ≤ r → lo ≤ i → i ≤ hi → |c| ≤ V) : (v.set C l r c).val.Fits O V := by
  obtain ⟨rfl, rfl, w⟩ := hv
  exact edit_set_on hC hV l r _ _ _ _ _ _ h le_rfl (by omega) le_rfl w fun ⟨i, i1, i2, i3, i4⟩ => by rw [zero_add]; exact hc i i1 i2 i3 (by omega)

/-- **The pieces of a list, each with a value at most `M`**, and `c` is `1` or `-1`. -/
theorem runs_on (hC : LeastIn C lo hi C₀) (h0 : lo ≤ hi) {c : ℤ} (hc : |c| = 1) (hM : 0 ≤ M) : ∀ (L : List Piece) (v : Vec) (O V : ℤ), C₀ + O ≤ V → OnRange lo hi v → v.Fits O V → (∀ r ∈ L, |r.2.2| ≤ M) →
    OnRange lo hi (addRunsT C c v L).val ∧ (addRunsT C c v L).val.Fits (O + L.length * M) (V + L.length * M)
  | [], v, O, V, _, hv, h, _ => ⟨hv, by simpa [addRunsT] using h⟩
  | r :: L, v, O, V, hV, hv, h, hL => by
    have r1 := hL r List.mem_cons_self
    have e : |c * r.2.2| ≤ M := by rw [abs_mul, hc, one_mul]; exact r1
    have a := (add_on hC hV h0 hv h r.1 r.2.1 (c * r.2.2)).mono (O' := O + M) (V' := V + M) (by omega) (by omega)
    have b := runs_on hC h0 hc hM L (v.add C r.1 r.2.1 (c * r.2.2)).val (O + M) (V + M) (by omega) hv a fun x hx => hL x (List.mem_cons_of_mem _ hx)
    simp only [addRunsT, val_bind]
    refine ⟨b.1, b.2.mono (le_of_eq ?_) (le_of_eq ?_)⟩ <;> (simp only [List.length_cons]; push_cast; ring)

/-- **Values written on pieces**: nothing grows. -/
theorem all_on (hC : LeastIn C lo hi C₀) (hV : C₀ + O ≤ V) (h0 : lo ≤ hi) : ∀ (L : List (ℤ × ℤ × ℤ)) (v : Vec), OnRange lo hi v → v.Fits O V → (∀ r ∈ L, ∀ i, r.1 ≤ i → i ≤ r.2.1 → lo ≤ i → i ≤ hi → |r.2.2| ≤ V) →
    OnRange lo hi (setAll C v L).val ∧ (setAll C v L).val.Fits O V
  | [], v, hv, h, _ => ⟨hv, h⟩
  | r :: L, v, hv, h, hL => by
    simp only [setAll, val_bind]
    exact all_on hC hV h0 L (v.set C r.1 r.2.1 r.2.2).val hv (set_on hC hV h0 hv h _ _ (hL r List.mem_cons_self)) fun x hx => hL x (List.mem_cons_of_mem _ hx)

end RangeLIS.Curve.Size
