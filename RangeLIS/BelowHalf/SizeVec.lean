module

public import RangeLIS.BelowHalf.StoreFindDefs

/-!
# The size of the numbers in a lazy store

In the cost model arithmetic is free for numbers of any size, so the size of every number that a program makes is a separate claim. Here: the tags of `Vec`
(`StoreDefs.lean`), which are added up and never pushed down, and the values that `set` stores after it has subtracted the tags above.

`Node.Fits O V s t`: below tags with the sum `s`, every sum of tags on a path into `t` is at most `O`, and every value and every stored minimum, with the tags above, is at most `V`, in absolute
value. So all stored numbers are at most `O + V` (`Fits.stored`), and so are the partial sums of a reading (`read_size`). One `add c` adds `|c|` to both bounds, one `set c` leaves `O`
(`edit_fits`), and `C₀ + O ≤ V` for a bound `C₀` of the initial function. **Nothing is asked of the intervals, the order of the operations or the meaning of the store**, so this
holds on every tape. A bound for each tag alone would not do: `set` subtracts a whole path, so it would grow by a factor.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Store

open Steps
open DynLIS.CubeBlock.K3 (mid wide)

/-- The readers of the initial function never return more than `C₀`. -/
def Cold.Small (C : Cold) (C₀ : ℤ) : Prop := (∀ i, |(C.at' i).val| ≤ C₀) ∧ ∀ l h, |(C.least l h).val| ≤ C₀

namespace Node

def Fits (O V : ℤ) : ℤ → Node → Prop
  | s, cold => |s| ≤ O
  | s, flat v => |s| ≤ O ∧ |s + v| ≤ V
  | s, tag k m l r => |s| ≤ O ∧ |s + m| ≤ V ∧ Fits O V (s + k) l ∧ Fits O V (s + k) r

/-- All numbers in the tree. -/
def nums : Node → List ℤ
  | cold => []
  | flat v => [v]
  | tag k m l r => k :: m :: (nums l ++ nums r)

variable {O V O' V' s C₀ : ℤ} {C : Cold} {t : Node}

theorem Fits.above : ∀ {t : Node}, Fits O V s t → |s| ≤ O
  | cold, h => h
  | flat _, h => h.1
  | tag .., h => h.1

theorem Fits.mono (h1 : O ≤ O') (h2 : V ≤ V') : ∀ {t : Node} {s : ℤ}, Fits O V s t → Fits O' V' s t
  | cold, _, h => le_trans h h1
  | flat _, _, h => ⟨h.1.trans h1, h.2.trans h2⟩
  | tag .., _, h => ⟨h.1.trans h1, h.2.1.trans h2, h.2.2.1.mono h1 h2, h.2.2.2.mono h1 h2⟩

/-- **All stored numbers.** -/
theorem Fits.stored (hO : 0 ≤ O) (hV : O ≤ V) : ∀ {t : Node} {s : ℤ}, Fits O V s t → ∀ x ∈ nums t, |x| ≤ O + V
  | cold, _, _, x, hx => by simp [nums] at hx
  | flat v, s, h, x, hx => by
    obtain rfl := List.mem_singleton.1 hx
    obtain ⟨h1, h2⟩ := h; rw [abs_le] at *; omega
  | tag k m l r, s, h, x, hx => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    have h5 := h3.above
    simp only [nums, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | rfl | hx | hx
    · rw [abs_le] at *; omega
    · rw [abs_le] at *; omega
    · exact h3.stored hO hV x hx
    · exact h4.stored hO hV x hx

theorem tagOf_fits (h : Fits O V s t) : Fits O V (s + t.tagOf) t.left ∧ Fits O V (s + t.tagOf) t.right := by
  cases t with
  | cold => simp only [tagOf, left, right, add_zero]; exact ⟨h, h⟩
  | flat v => simp only [tagOf, left, right, add_zero]; exact ⟨h, h⟩
  | tag k m l r => exact h.2.2

/-- The least value of a range that fits. -/
theorem top_size (hC : C.Small C₀) (hV : C₀ + O ≤ V) (h : Fits O V s t) (a b : ℤ) : |s + (top C t a b).val| ≤ V := by
  cases t with
  | cold =>
    have h1 := hC.2 a (b - 1); have h2 : |s| ≤ O := h
    simp only [top]; rw [abs_le] at *; omega
  | flat v => exact h.2
  | tag k m l r => exact h.2.1

/-- `c` more on the whole range. -/
theorem Fits.raise (c : ℤ) : ∀ {t : Node} {s : ℤ}, Fits O V s t → Fits (O + |c|) (V + |c|) (s + c) t := by
  have hc := neg_abs_le c; have hc' := le_abs_self c
  intro t
  induction t with
  | cold => intro s h; have h : |s| ≤ O := h; change |s + c| ≤ _; rw [abs_le] at h ⊢; omega
  | flat v => intro s h; obtain ⟨h, h'⟩ := h; refine ⟨?_, ?_⟩ <;> rw [abs_le] at h h' ⊢ <;> omega
  | tag k m l r ihl ihr =>
    intro s h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨by rw [abs_le] at h1 ⊢; omega, by rw [abs_le] at h2 ⊢; omega, ?_, ?_⟩
    · have := ihl h3; rwa [add_right_comm] at this
    · have := ihr h4; rwa [add_right_comm] at this

theorem whole_add (hC : C.Small C₀) (hV : C₀ + O ≤ V) (h : Fits O V s t) (c a b : ℤ) : Fits (O + |c|) (V + |c|) s (whole C false c a b t).val := by
  have nn := abs_nonneg c
  have r := h.raise c
  have h0 := h.above
  simp only [whole, Bool.false_eq_true, ↓reduceIte]
  cases t with
  | cold =>
    have h1 := top_size hC hV h a b
    have r : |s + c| ≤ O + |c| := r
    simp only [top] at h1
    simp only [val_bind, val_pure]
    refine ⟨by omega, ?_, r, r⟩
    have hc := neg_abs_le c; have hc' := le_abs_self c
    rw [abs_le] at h1 ⊢; omega
  | flat v =>
    refine ⟨by omega, ?_⟩
    have := r.2; rwa [add_assoc, add_comm c v] at this
  | tag k m l r' =>
    obtain ⟨-, r2, r3, r4⟩ := r
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rwa [add_assoc, add_comm c m] at r2
    · rwa [add_assoc, add_comm c k] at r3
    · rwa [add_assoc, add_comm c k] at r4

/-- **Add `c`** on any interval. -/
theorem edit_add (hC : C.Small C₀) (hV : C₀ + O ≤ V) (l h c : ℤ) : ∀ (d : ℕ) (a b s : ℤ) (t : Node), Fits O V s t →
    Fits (O + |c|) (V + |c|) s (edit C false l h d c a b t).val := by
  have nn := abs_nonneg c
  intro d
  induction d with
  | zero =>
    intro a b s t ht
    simp only [edit, val_bind, val_ite]
    split_ifs with h1
    · exact ht.mono (by omega) (by omega)
    · exact whole_add hC hV ht c a b
  | succ d ih =>
    intro a b s t ht
    simp only [edit, val_bind, val_ite, Bool.false_eq_true, ↓reduceIte, val_pure]
    split_ifs with h1 h2
    · exact ht.mono (by omega) (by omega)
    · exact whole_add hC hV ht c a b
    · obtain ⟨hl, hr⟩ := tagOf_fits ht
      have h0 := ht.above
      have x := ih a (mid a b) _ _ hl
      have y := ih (mid a b) b _ _ hr
      have x' := top_size hC (by omega) x a (mid a b)
      have y' := top_size hC (by omega) y (mid a b) b
      refine ⟨by omega, ?_, x, y⟩
      rw [abs_le] at x' y' ⊢; omega

/-- **Set to `c`**, seen from above, on any interval. -/
theorem edit_set (hC : C.Small C₀) (hV : C₀ + O ≤ V) (l h : ℤ) : ∀ (d : ℕ) (c a b s : ℤ) (t : Node), Fits O V s t → |s + c| ≤ V →
    Fits O V s (edit C true l h d c a b t).val := by
  intro d
  induction d with
  | zero =>
    intro c a b s t ht hc
    simp only [edit, val_bind, val_ite]
    split_ifs with h1
    · exact ht
    · exact ⟨ht.above, hc⟩
  | succ d ih =>
    intro c a b s t ht hc
    simp only [edit, val_bind, val_ite, ↓reduceIte, val_pure]
    split_ifs with h1 h2
    · exact ht
    · exact ⟨ht.above, hc⟩
    · obtain ⟨hl, hr⟩ := tagOf_fits ht
      have e : s + t.tagOf + (c - t.tagOf) = s + c := by ring
      have x := ih (c - t.tagOf) a (mid a b) _ _ hl (e ▸ hc)
      have y := ih (c - t.tagOf) (mid a b) b _ _ hr (e ▸ hc)
      have x' := top_size hC hV x a (mid a b)
      have y' := top_size hC hV y (mid a b) b
      refine ⟨ht.above, ?_, x, y⟩
      rw [abs_le] at x' y' ⊢; omega

/-- **A reading.** The same holds for each partial sum `k + v` on the way up, since it is a reading below the tag. -/
theorem read_size (hC : C.Small C₀) (hV : C₀ + O ≤ V) (i : ℤ) : ∀ (t : Node) (a b s : ℤ), Fits O V s t → |s + (read C i t a b).val| ≤ V
  | cold, _, _, s, h => by
    have h1 := hC.1 i; have h2 : |s| ≤ O := h
    simp only [read, val_bind]; rw [abs_le] at *; omega
  | flat v, _, _, s, h => h.2
  | tag k m l r, a, b, s, h => by
    simp only [read, val_bind, val_ite, val_pure]
    split_ifs
    · rw [← add_assoc]; exact read_size hC hV i l _ _ _ h.2.2.1
    · rw [← add_assoc]; exact read_size hC hV i r _ _ _ h.2.2.2

theorem low_size (hC : C.Small C₀) (hV : C₀ + O ≤ V) (l h : ℤ) : ∀ (t : Node) (a b s : ℤ), Fits O V s t → |s + (low C l h t a b).val| ≤ V
  | cold, a, b, s, H => by
    have h1 := hC.2 (max l a) (min h (b - 1)); have h2 : |s| ≤ O := H
    simp only [low, val_bind]; rw [abs_le] at *; omega
  | flat v, _, _, s, H => H.2
  | tag k m x y, a, b, s, H => by
    have h1 := low_size hC hV l h x a (mid a b) _ H.2.2.1
    have h2 := low_size hC hV l h y (mid a b) b _ H.2.2.2
    have h3 := H.2.1
    simp only [low, val_bind, val_ite, val_pure]
    split_ifs
    · exact h3
    · rwa [add_assoc] at h1
    · rwa [add_assoc] at h2
    · rw [abs_le] at h1 h2 ⊢; omega

end Node

/-! ### The store -/

namespace Vec

variable {C : Cold} {C₀ O V O' V' : ℤ} {v : Vec}

/-- The sums of tags are at most `O`, the values at most `V`. -/
def Fits (O V : ℤ) (v : Vec) : Prop := Node.Fits O V 0 v.t

theorem Fits.mono (h : v.Fits O V) (h1 : O ≤ O') (h2 : V ≤ V') : v.Fits O' V' := Node.Fits.mono h1 h2 h

theorem Fits.pos (h : v.Fits O V) : 0 ≤ O := (abs_nonneg _).trans (Node.Fits.above h)

/-- **All numbers in the store.** -/
theorem Fits.stored (h : v.Fits O V) (hV : O ≤ V) : ∀ x ∈ v.t.nums, |x| ≤ O + V := Node.Fits.stored h.pos hV h

theorem start_size (lo hi : ℤ) (hO : 0 ≤ O) : (start lo hi).val.Fits O V := by
  change |(0 : ℤ)| ≤ O; simpa using hO

theorem add_size (hC : C.Small C₀) (hV : C₀ + O ≤ V) (h : v.Fits O V) (l r c : ℤ) : (v.add C l r c).val.Fits (O + |c|) (V + |c|) :=
  Node.edit_add hC hV l r c _ _ _ _ _ h

/-- One more or one less. -/
theorem add_one (hC : C.Small C₀) (hV : C₀ + O ≤ V) (h : v.Fits O V) (l r : ℤ) {c : ℤ} (hc : |c| ≤ 1) : (v.add C l r c).val.Fits (O + 1) (V + 1) :=
  (add_size hC hV h l r c).mono (by omega) (by omega)

theorem set_size (hC : C.Small C₀) (hV : C₀ + O ≤ V) (h : v.Fits O V) (l r : ℤ) {c : ℤ} (hc : |c| ≤ V) : (v.set C l r c).val.Fits O V :=
  Node.edit_set hC hV l r _ _ _ _ _ _ h (by rwa [zero_add])

theorem get_size (hC : C.Small C₀) (hV : C₀ + O ≤ V) (h : v.Fits O V) (i : ℤ) : |(v.get C i).val| ≤ V := by
  have := Node.read_size hC hV i v.t v.lo (v.hi + 1) 0 h; rwa [zero_add] at this

end Vec

end RangeLIS.BelowHalf.Store
