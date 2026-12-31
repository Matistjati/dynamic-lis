import RangeLIS.Curve.QNetFlat

/-!
# P6, physical sources: the common cuts of one box

**Paper:** `lem:row-screen`, `cor:row-long`.

`cuts_exist`: a finite set of cuts in order.  `span`: with the ends of the touched roles of one route as cuts, a span between two neighbours is a touched role or meets none.  `ch_same`: without a change in its box a score is the same at both dates.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Net

open RangeLIS.PaperText.Below (ch tr btw)

/-- The members of a finite set in order; `z` is the last one. -/
theorem cuts_exist : ∀ (n : ℕ) (S : Finset ℤ) (z : ℤ), S.card = n → z ∈ S → (∀ s ∈ S, s ≤ z) →
    ∃ (g : ℕ) (cut : ℕ → ℤ), (cut g = z ∧ ∀ s ∈ S, cut 0 ≤ s) ∧ (∀ k < g, cut k < cut (k + 1)) ∧ (∀ k ≤ g, cut k ∈ S) ∧ ∀ k < g, ∀ s ∈ S, s ≤ cut k ∨ cut (k + 1) ≤ s
  | 0, S, z, h, hz, _ => by rw [Finset.card_eq_zero] at h; subst h; exact absurd hz (Finset.notMem_empty z)
  | n + 1, S, z, h, hz, hm => by
    by_cases he : (S.erase z).Nonempty
    · have m1 := Finset.max'_mem _ he
      obtain ⟨g, cut, ⟨h1, h2⟩, h3, h4, h5⟩ := cuts_exist n (S.erase z) ((S.erase z).max' he) (by rw [Finset.card_erase_of_mem hz, h]; rfl) m1 fun s hs => Finset.le_max' _ s hs
      have m2 : (S.erase z).max' he < z := lt_of_le_of_ne (hm _ (Finset.mem_of_mem_erase m1)) (Finset.ne_of_mem_erase m1)
      have up : ∀ k ≤ g, cut k ≤ (S.erase z).max' he := fun k hk => Finset.le_max' _ _ (h4 k hk)
      refine ⟨g + 1, fun k => if k ≤ g then cut k else z, ⟨if_neg (by omega), fun s hs => ?_⟩, fun k hk => ?_, fun k hk => ?_, fun k hk s hs => ?_⟩
      · dsimp only
        rw [if_pos (Nat.zero_le g)]
        by_cases e : s = z
        · have := up 0 (Nat.zero_le g); omega
        · exact h2 s (Finset.mem_erase.2 ⟨e, hs⟩)
      · dsimp only
        rw [if_pos (by omega : k ≤ g)]
        split_ifs with q
        · exact h3 k (by omega)
        · have := up k (by omega); omega
      · dsimp only
        split_ifs with q
        · exact Finset.mem_of_mem_erase (h4 k q)
        · exact hz
      · dsimp only
        rw [if_pos (by omega : k ≤ g)]
        by_cases e : s = z
        · right; split_ifs with q
          · have := up (k + 1) q; omega
          · exact e.ge
        · have hs' := Finset.mem_erase.2 ⟨e, hs⟩
          split_ifs with q
          · exact h5 k (by omega) s hs'
          · left
            have : k = g := by omega
            rw [this, h1]; exact Finset.le_max' _ _ hs'
    · rw [Finset.not_nonempty_iff_eq_empty] at he
      have all : ∀ s ∈ S, s = z := fun s hs => by
        by_contra e
        have := Finset.mem_erase.2 ⟨e, hs⟩
        rw [he] at this; exact absurd this (Finset.notMem_empty s)
      exact ⟨0, fun _ => z, ⟨rfl, fun s hs => (all s hs).ge⟩, fun k hk => absurd hk (Nat.not_lt_zero k), fun _ _ => hz, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

/-! ### Routes -/

theorem linked_bounds : ∀ {L : List Role} {c z : ℤ}, Linked c L z → c ≤ z ∧ ∀ r ∈ L, c ≤ r.x ∧ r.y ≤ z
  | [], _, _, h => ⟨le_of_eq h, fun _ h => absurd h List.not_mem_nil⟩
  | r :: L, c, z, h => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨i1, i2⟩ := linked_bounds h3
    refine ⟨by omega, fun r' hr' => ?_⟩
    rcases List.mem_cons.1 hr' with rfl | hr'
    · exact ⟨h1.ge, i1⟩
    · have := i2 r' hr'; exact ⟨by omega, this.2⟩

theorem linked_cover : ∀ {L : List Role} {c z : ℤ}, Linked c L z → ∀ t, c < t → t ≤ z → ∃ r ∈ L, r.Holds t
  | [], c, z, h, t, h1, h2 => by have : c = z := h; omega
  | r :: L, c, z, h, t, h1, h2 => by
    obtain ⟨⟨e1, _⟩, h4⟩ := h
    by_cases q : t ≤ r.y
    · exact ⟨r, List.mem_cons_self, by unfold Role.Holds; omega⟩
    · obtain ⟨r', hr', h'⟩ := linked_cover h4 t (by omega) h2
      exact ⟨r', List.mem_cons_of_mem _ hr', h'⟩

theorem linked_apart : ∀ {L : List Role} {c z : ℤ}, Linked c L z → ∀ r ∈ L, ∀ r' ∈ L, r = r' ∨ r.y ≤ r'.x ∨ r'.y ≤ r.x
  | [], _, _, _, _, h, _, _ => absurd h List.not_mem_nil
  | a :: L, c, z, h, r, hr, r', hr' => by
    have b := (linked_bounds h.2).2
    rcases List.mem_cons.1 hr with e | hr <;> rcases List.mem_cons.1 hr' with e' | hr'
    · exact Or.inl (e.trans e'.symm)
    · rw [e]; exact Or.inr (Or.inl (b r' hr').1)
    · rw [e']; exact Or.inr (Or.inr (b r hr).1)
    · exact linked_apart h.2 r hr r' hr'

/-- The ends of the roles, and the last cut. -/
def endsOf (T : List Role) (z : ℤ) : Finset ℤ := (T.map Role.x ++ T.map Role.y ++ [z]).toFinset

theorem mem_ends {T : List Role} {z s : ℤ} : s ∈ endsOf T z ↔ (∃ r ∈ T, s = r.x ∨ s = r.y) ∨ s = z := by
  simp only [endsOf, List.mem_toFinset, List.mem_append, List.mem_map, List.mem_singleton]
  constructor
  · rintro ((⟨r, h, rfl⟩ | ⟨r, h, rfl⟩) | h)
    · exact Or.inl ⟨r, h, Or.inl rfl⟩
    · exact Or.inl ⟨r, h, Or.inr rfl⟩
    · exact Or.inr h
  · rintro (⟨r, h, rfl | rfl⟩ | h)
    · exact Or.inl (Or.inl ⟨r, h, rfl⟩)
    · exact Or.inl (Or.inr ⟨r, h, rfl⟩)
    · exact Or.inr h

/-- "The intervening spans … can be merged into single factors": between two neighbouring cuts there is one touched role, or none. -/
theorem span {T : List Role} {z lo hi : ℤ} (apart : ∀ r ∈ T, ∀ r' ∈ T, r = r' ∨ r.y ≤ r'.x ∨ r'.y ≤ r.x) (solid : ∀ r ∈ T, r.x < r.y ∧ r.y ≤ z) (h1 : lo < hi) (hz : hi ≤ z) (m1 : lo ∈ endsOf T z) (m2 : hi ∈ endsOf T z)
    (gap : ∀ s ∈ endsOf T z, s ≤ lo ∨ hi ≤ s) {r : Role} (hr : r ∈ T) : (r.y ≤ lo ∨ hi ≤ r.x) ∨ (lo = r.x ∧ hi = r.y) := by
  have s := solid r hr
  have a1 := gap r.x (mem_ends.2 (Or.inl ⟨r, hr, Or.inl rfl⟩))
  have a2 := gap r.y (mem_ends.2 (Or.inl ⟨r, hr, Or.inr rfl⟩))
  by_cases q : r.y ≤ lo ∨ hi ≤ r.x
  · exact Or.inl q
  · right
    constructor
    · rcases mem_ends.1 m1 with ⟨r', hr', e⟩ | e
      · have s' := solid r' hr'
        rcases apart r hr r' hr' with rfl | h | h <;> omega
      · omega
    · rcases mem_ends.1 m2 with ⟨r', hr', e⟩ | e
      · have s' := solid r' hr'
        rcases apart r hr r' hr' with rfl | h | h <;> omega
      · omega

/-! ### Scores without a change -/

theorem ch_same {P P' : Finset Dot} {u w : Dot} (h : ∀ c y, u.1 < c → c ≤ w.1 → u.2 < y → y ≤ w.2 → ((c, y) ∈ P ↔ (c, y) ∈ P')) : ch P u w = ch P' u w := by
  unfold ch
  congr 1
  unfold PaperText.Below.btw
  ext ⟨c, y⟩
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(h c y h2.1.1 h2.2.1 h2.1.2 h2.2.2).1 h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(h c y h2.1.1 h2.2.1 h2.1.2 h2.2.2).2 h1, h2⟩

end RangeLIS.Curve.Net
