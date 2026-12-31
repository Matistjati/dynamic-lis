module

public import RangeLIS.Corridor.Spec

/-!
# Small general lemmas about `opt`, `IsLeast`, `IsGreatest` and `T`

* `opt`: the value is attained (`exists_eq_opt`), it is an upper bound (`le_opt`), least such (`opt_le`), congruence
  (`opt_congr`), monotone in the function and in the interval, shifts by a constant, empty and one-point intervals, split.
* Least and greatest maximisers exist (`exists_isLeast`, `exists_isGreatest`), are unique, and have the value `opt`.
* `T`: every chain is counted (`le_T`), some chain is best (`exists_T`), `T` is nonnegative, monotone in the end, antitone in
  the start, monotone in the word, zero on empty windows, at most the window width and at most the word length.
-/

@[expose] public section

namespace RangeLIS.Corridor

/-! ### `opt` -/

theorem opt_empty (f : ℕ → ℤ) {lo hi : ℕ} (h : hi < lo) : opt f lo hi = 0 := by
  unfold opt
  rw [dite_eq_right]
  rw [Finset.nonempty_Icc]; omega

/-- The maximum is attained. -/
theorem exists_eq_opt (f : ℕ → ℤ) {lo hi : ℕ} (h : lo ≤ hi) : ∃ t, lo ≤ t ∧ t ≤ hi ∧ f t = opt f lo hi := by
  have hn : (Finset.Icc lo hi).Nonempty := Finset.nonempty_Icc.2 h
  obtain ⟨t, ht, he⟩ := Finset.exists_mem_eq_sup' hn f
  rw [Finset.mem_Icc] at ht
  exact ⟨t, ht.1, ht.2, by unfold opt; rw [dite_eq_left hn, he]⟩

/-- The maximum is an upper bound. -/
theorem le_opt (f : ℕ → ℤ) {lo hi t : ℕ} (h1 : lo ≤ t) (h2 : t ≤ hi) : f t ≤ opt f lo hi := by
  have hn : (Finset.Icc lo hi).Nonempty := Finset.nonempty_Icc.2 (h1.trans h2)
  unfold opt
  rw [dite_eq_left hn]
  exact Finset.le_sup' f (Finset.mem_Icc.2 ⟨h1, h2⟩)

/-- The maximum is the least upper bound. -/
theorem opt_le (f : ℕ → ℤ) {lo hi : ℕ} {c : ℤ} (h : lo ≤ hi) (hc : ∀ t, lo ≤ t → t ≤ hi → f t ≤ c) :
    opt f lo hi ≤ c := by
  obtain ⟨t, h1, h2, h3⟩ := exists_eq_opt f h
  exact h3 ▸ hc t h1 h2

/-- An attained upper bound is the maximum. -/
theorem opt_eq {f : ℕ → ℤ} {lo hi t : ℕ} (h1 : lo ≤ t) (h2 : t ≤ hi) (h : ∀ s, lo ≤ s → s ≤ hi → f s ≤ f t) :
    opt f lo hi = f t :=
  le_antisymm (opt_le f (h1.trans h2) h) (le_opt f h1 h2)

theorem opt_congr {f g : ℕ → ℤ} {lo hi : ℕ} (h : ∀ t, lo ≤ t → t ≤ hi → f t = g t) : opt f lo hi = opt g lo hi := by
  rcases Nat.lt_or_ge hi lo with hl | hl
  · rw [opt_empty f hl, opt_empty g hl]
  · obtain ⟨t, h1, h2, h3⟩ := exists_eq_opt g hl
    rw [← h3, ← h t h1 h2]
    exact opt_eq h1 h2 fun s hs hs' => by rw [h s hs hs', h t h1 h2, h3]; exact le_opt g hs hs'

theorem opt_add_const (f : ℕ → ℤ) (c : ℤ) {lo hi : ℕ} (h : lo ≤ hi) :
    opt (fun t => f t + c) lo hi = opt f lo hi + c := by
  obtain ⟨t, h1, h2, h3⟩ := exists_eq_opt f h
  rw [← h3]
  exact opt_eq (f := fun t => f t + c) h1 h2 fun s hs hs' => by have := le_opt f hs hs'; omega

theorem opt_self (f : ℕ → ℤ) (t : ℕ) : opt f t t = f t :=
  opt_eq le_rfl le_rfl fun s h1 h2 => by rw [le_antisymm h2 h1]

/-! ### Least and greatest maximisers -/

theorem IsLeast.opt_eq {f : ℕ → ℤ} {lo hi z : ℕ} (h : IsLeast f lo hi z) : opt f lo hi = f z :=
  Corridor.opt_eq h.1.1 h.1.2 h.2.1

theorem IsGreatest.opt_eq {f : ℕ → ℤ} {lo hi z : ℕ} (h : IsGreatest f lo hi z) : opt f lo hi = f z :=
  Corridor.opt_eq h.1.1 h.1.2 h.2.1

theorem exists_isLeast (f : ℕ → ℤ) {lo hi : ℕ} (h : lo ≤ hi) : ∃ z, IsLeast f lo hi z := by
  classical
  have hex : ∃ t, lo ≤ t ∧ t ≤ hi ∧ f t = opt f lo hi := exists_eq_opt f h
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, ⟨h1, h2⟩, fun t a b => (le_opt f a b).trans_eq h3.symm, fun t a b => ?_⟩
  have hb : t ≤ hi := (Nat.le_of_lt b).trans h2
  refine lt_of_le_of_ne ((le_opt f a hb).trans_eq h3.symm) fun he => Nat.find_min hex b ⟨a, hb, he.trans h3⟩

theorem exists_isGreatest (f : ℕ → ℤ) {lo hi : ℕ} (h : lo ≤ hi) : ∃ z, IsGreatest f lo hi z := by
  classical
  obtain ⟨t₀, a₀, b₀, c₀⟩ := exists_eq_opt f h
  let P : ℕ → Prop := fun t => lo ≤ t ∧ f t = opt f lo hi
  have hP : P (Nat.findGreatest P hi) := Nat.findGreatest_spec (P := P) b₀ ⟨a₀, c₀⟩
  refine ⟨Nat.findGreatest P hi, ⟨hP.1, Nat.findGreatest_le hi⟩, fun t a b => (le_opt f a b).trans_eq hP.2.symm, fun t a b => ?_⟩
  have ha : lo ≤ t := hP.1.trans a.le
  exact lt_of_le_of_ne ((le_opt f ha b).trans_eq hP.2.symm) fun he => Nat.findGreatest_is_greatest a b ⟨ha, he.trans hP.2⟩

theorem IsLeast.unique {f : ℕ → ℤ} {lo hi z z' : ℕ} (h : IsLeast f lo hi z) (h' : IsLeast f lo hi z') : z = z' := by
  rcases lt_trichotomy z z' with hl | hl | hl
  · exact absurd (h.2.1 z' h'.1.1 h'.1.2) (not_le.2 (h'.2.2 z h.1.1 hl))
  · exact hl
  · exact absurd (h'.2.1 z h.1.1 h.1.2) (not_le.2 (h.2.2 z' h'.1.1 hl))

theorem IsGreatest.unique {f : ℕ → ℤ} {lo hi z z' : ℕ} (h : IsGreatest f lo hi z) (h' : IsGreatest f lo hi z') :
    z = z' := by
  rcases lt_trichotomy z z' with hl | hl | hl
  · exact absurd (h'.2.1 z h.1.1 h.1.2) (not_le.2 (h.2.2 z' hl h'.1.2))
  · exact hl
  · exact absurd (h.2.1 z' h'.1.1 h'.1.2) (not_le.2 (h'.2.2 z hl h.1.2))

/-- A least maximiser of a function is one of every function that agrees on the interval. -/
theorem IsLeast.congr {f g : ℕ → ℤ} {lo hi z : ℕ} (h : IsLeast f lo hi z) (e : ∀ t, lo ≤ t → t ≤ hi → f t = g t) :
    IsLeast g lo hi z := by
  refine ⟨h.1, fun t a b => ?_, fun t a b => ?_⟩
  · rw [← e t a b, ← e z h.1.1 h.1.2]; exact h.2.1 t a b
  · rw [← e t a (b.le.trans h.1.2), ← e z h.1.1 h.1.2]; exact h.2.2 t a b

/-! ### `T`: chains of heights -/

/-- `T` as the LIS of a list of integers. Use this instead of unfolding `T`: in `Spec.lean` the elaborator turned the
cast of the heights into a monadic `do` block, which is equal to this list but not definitionally. -/
theorem T_eq (w : Word) (x z : ℕ) :
    T w x z = (lis ((w.filter fun h => decide (x < h ∧ h ≤ z)).map (Nat.cast : ℕ → ℤ)) : ℤ) := by
  have h : ∀ l : List ℕ, List.flatMap (fun a : ℕ => [(a : ℤ)]) l = l.map (Nat.cast : ℕ → ℤ) := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, ih]; rfl
  first
  | rfl
  | rw [← h]; unfold T; simp

/-- `c` is an increasing sequence of heights of `w` in `(x, z]`. -/
def Chain (w : Word) (x z : ℕ) (c : List ℕ) : Prop :=
  c.Sublist w ∧ c.Pairwise (· < ·) ∧ ∀ h ∈ c, x < h ∧ h ≤ z

/-- Every chain is at most `T` long. -/
theorem le_T {w : Word} {x z : ℕ} {c : List ℕ} (h : Chain w x z c) : (c.length : ℤ) ≤ T w x z := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : c.Sublist (w.filter fun h => decide (x < h ∧ h ≤ z)) := by
    have := h1.filter fun h => decide (x < h ∧ h ≤ z)
    rwa [List.filter_eq_self.2 fun a ha => by simpa using h3 a ha] at this
  have := le_lis (hs.map (Nat.cast : ℕ → ℤ)) (List.pairwise_map.2 (h2.imp fun h => by exact_mod_cast h))
  rw [T_eq]
  rw [List.length_map] at this
  exact_mod_cast this

/-- Some chain is `T` long. -/
theorem exists_T (w : Word) (x z : ℕ) : ∃ c, Chain w x z c ∧ (c.length : ℤ) = T w x z := by
  obtain ⟨s, hs, hinc, hlen⟩ := exists_lis ((w.filter fun h => decide (x < h ∧ h ≤ z)).map (Nat.cast : ℕ → ℤ))
  obtain ⟨c, hc, rfl⟩ := List.sublist_map_iff.1 hs
  refine ⟨c, ⟨hc.trans List.filter_sublist, (List.pairwise_map.1 hinc).imp fun h => by exact_mod_cast h, fun h hh => ?_⟩, ?_⟩
  · simpa using (List.mem_filter.1 (hc.subset hh)).2
  · rw [T_eq, ← hlen, List.length_map]

/-- `T` is at most `B` if every chain is. -/
theorem T_le {w : Word} {x z : ℕ} {B : ℤ} (h : ∀ c, Chain w x z c → (c.length : ℤ) ≤ B) : T w x z ≤ B := by
  obtain ⟨c, hc, he⟩ := exists_T w x z
  exact he ▸ h c hc

theorem Chain.mono {w w' : Word} {x x' z z' : ℕ} {c : List ℕ} (h : Chain w x z c) (hw : w.Sublist w') (hx : x' ≤ x)
    (hz : z ≤ z') : Chain w' x' z' c :=
  ⟨h.1.trans hw, h.2.1, fun a ha => ⟨lt_of_le_of_lt hx (h.2.2 a ha).1, (h.2.2 a ha).2.trans hz⟩⟩

theorem T_nonneg (w : Word) (x z : ℕ) : 0 ≤ T w x z := Int.natCast_nonneg _

/-- `T` is monotone in the word, monotone in the end and antitone in the start. -/
theorem T_mono {w w' : Word} {x x' z z' : ℕ} (hw : w.Sublist w') (hx : x' ≤ x) (hz : z ≤ z') : T w x z ≤ T w' x' z' :=
  T_le fun _ hc => le_T (hc.mono hw hx hz)

theorem T_mono_right (w : Word) (x : ℕ) {z z' : ℕ} (h : z ≤ z') : T w x z ≤ T w x z' :=
  T_mono (List.Sublist.refl w) le_rfl h

theorem T_anti_left (w : Word) (z : ℕ) {x x' : ℕ} (h : x ≤ x') : T w x' z ≤ T w x z :=
  T_mono (List.Sublist.refl w) h le_rfl

theorem T_nil (x z : ℕ) : T [] x z = 0 := rfl

theorem T_empty (w : Word) {x z : ℕ} (h : z ≤ x) : T w x z = 0 := by
  refine le_antisymm (T_le fun c hc => ?_) (T_nonneg _ _ _)
  cases c with
  | nil => simp
  | cons a c => have := hc.2.2 a (by simp); omega

end RangeLIS.Corridor
