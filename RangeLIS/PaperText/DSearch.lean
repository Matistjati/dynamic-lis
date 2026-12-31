import RangeLIS.PaperText.DFullLayer

/-!
# The binary searches of `Legs`: `first`, `colLo`, `colHi`, and search (B) in a later strip
-/

namespace RangeLIS.PaperText.Legs

variable {M Y r : ℕ}

theorem first_spec (Q : ℕ → Prop) {a b : ℕ} (h : a ≤ b + 1) : IsFirst Q a b (first Q a b) := by
  classical
  unfold first
  split_ifs with hex
  · have hs := Nat.find_spec hex
    have hm : ∀ m < Nat.find hex, ¬ (a ≤ m ∧ m ≤ b ∧ Q m) := fun m hm => Nat.find_min hex hm
    exact ⟨hs.1, by omega, fun t h1 h2 hQ => hm t h2 ⟨h1, by omega, hQ⟩, fun _ => hs.2.2⟩
  · exact ⟨h, le_rfl, fun t h1 h2 hQ => hex ⟨t, h1, by omega, hQ⟩, fun h' => absurd h' (by omega)⟩

theorem IsFirst.unique {Q : ℕ → Prop} {a b x y : ℕ} (h : IsFirst Q a b x) (h' : IsFirst Q a b y) : x = y := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := h'
  rcases lt_trichotomy x y with h | h | h
  · exact absurd (a4 (by omega)) (b3 x a1 h)
  · exact h
  · exact absurd (b4 (by omega)) (a3 y b1 h)

/-- The columns `t` with `u ≤ Γ(t)` form an interval, and `colLo`, `colHi` are its ends. -/
theorem col_spec (Γ : Staircase M Y) {u : Pair} (h : Under Γ u) :
    colLo Γ u ≤ colHi Γ u ∧ colHi Γ u ≤ M + Y ∧ ∀ t ≤ M + Y, u ≤ Γ t ↔ colLo Γ u ≤ t ∧ t ≤ colHi Γ u := by
  obtain ⟨t, ht, hut⟩ := h
  have f1 := first_spec (fun t => u ≤ Γ t) (Nat.zero_le (M + Y + 1))
  have e1 : first (fun t => u ≤ Γ t) 0 (M + Y) = colLo Γ u := rfl
  rw [e1] at f1
  obtain ⟨_, _, a3, a4⟩ := f1
  have hle : colLo Γ u ≤ t := by by_contra h'; exact a3 t (Nat.zero_le _) (by omega) hut
  have f2 := first_spec (fun t => ¬ u ≤ Γ t) (show colLo Γ u ≤ M + Y + 1 by omega)
  have e2 : first (fun t => ¬ u ≤ Γ t) (colLo Γ u) (M + Y) - 1 = colHi Γ u := rfl
  obtain ⟨b1, b2, b3, b4⟩ := f2
  have h0 := a4 (by omega)
  -- positions fall and keys rise, so the columns in question are consecutive
  have conv : ∀ x y z, x ≤ y → y ≤ z → z ≤ M + Y → u ≤ Γ x → u ≤ Γ z → u ≤ Γ y := by
    intro x y z hxy hyz hz hx hz'
    have n1 := Γ.nw hxy (hyz.trans hz)
    have n2 := Γ.nw hyz hz
    exact ⟨hz'.1.trans n2.1, hx.2.trans n1.2⟩
  have hlt : t < first (fun t => ¬ u ≤ Γ t) (colLo Γ u) (M + Y) := by
    by_contra h'
    exact b4 (by omega) (conv _ _ t b1 (by omega) ht h0 hut)
  refine ⟨by omega, by omega, fun s hs => ⟨fun h' => ?_, fun h' => ?_⟩⟩
  · refine ⟨by by_contra h''; exact a3 s (Nat.zero_le _) (by omega) h', ?_⟩
    by_contra h''
    exact b4 (by omega) (conv _ _ s b1 (by omega) hs h0 h')
  · exact not_not.mp (b3 s h'.1 (by omega))

theorem col_unique (Γ : Staircase M Y) {u : Pair} {t₀ t₁ : ℕ} (h1 : t₀ ≤ t₁) (h2 : t₁ ≤ M + Y)
    (h : ∀ t ≤ M + Y, u ≤ Γ t ↔ t₀ ≤ t ∧ t ≤ t₁) : colLo Γ u = t₀ ∧ colHi Γ u = t₁ := by
  obtain ⟨c1, c2, c3⟩ := col_spec Γ ⟨t₀, h1.trans h2, (h t₀ (h1.trans h2)).mpr ⟨le_rfl, h1⟩⟩
  have a1 := (c3 t₀ (by omega)).mp ((h t₀ (by omega)).mpr ⟨le_rfl, h1⟩)
  have a2 := (c3 t₁ (by omega)).mp ((h t₁ (by omega)).mpr ⟨h1, le_rfl⟩)
  have a3 := (h (colLo Γ u) (by omega)).mp ((c3 _ (by omega)).mpr ⟨le_rfl, c1⟩)
  have a4 := (h (colHi Γ u) (by omega)).mp ((c3 _ (by omega)).mpr ⟨c1, le_rfl⟩)
  omega

/-- **(B)** "By Lemma "Interval" the new `H_i` consists of the `t` for which all best rows in the state `↑` lie in
`[x₁,x₂]`, and two binary searches over `t` find its ends."  Assumed: the best rows do not decrease. -/
theorem searchB_spec (B : ℕ → ℕ → Prop) (x : ℕ × ℕ) {τ₀ τ₁ : ℕ} (hτ : τ₀ ≤ τ₁ + 1)
    (hlow : ∀ t t', τ₀ ≤ t → t ≤ t' → t' ≤ τ₁ → ∀ s', B t' s' → ∃ s, B t s ∧ s ≤ s')
    (hhigh : ∀ t t', τ₀ ≤ t → t ≤ t' → t' ≤ τ₁ → ∀ s, B t s → ∃ s', B t' s' ∧ s ≤ s') :
    ∀ t, τ₀ ≤ t → t ≤ τ₁ →
      ((∀ s, B t s → x.1 ≤ s ∧ s ≤ x.2) ↔ (searchB B x τ₀ τ₁).1 ≤ t ∧ t ≤ (searchB B x τ₀ τ₁).2) := by
  intro t h0 h1
  have fa := first_spec (fun t => ∀ s, B t s → x.1 ≤ s) hτ
  have fb := first_spec (fun t => ∃ s, B t s ∧ x.2 < s) hτ
  unfold searchB
  simp only
  generalize first (fun t => ∀ s, B t s → x.1 ≤ s) τ₀ τ₁ = a at fa ⊢
  generalize first (fun t => ∃ s, B t s ∧ x.2 < s) τ₀ τ₁ = b at fb ⊢
  obtain ⟨a1, a2, a3, a4⟩ := fa
  obtain ⟨b1, b2, b3, b4⟩ := fb
  have key : (∀ s, B t s → x.1 ≤ s ∧ s ≤ x.2) ↔ a ≤ t ∧ t < b := by
    constructor
    · intro h
      constructor
      · by_contra h'
        exact a3 t h0 (by omega) fun s hs => (h s hs).1
      · by_contra h'
        obtain ⟨s, hs, hlt⟩ := b4 (by omega)
        obtain ⟨s', hs', hle⟩ := hhigh b t b1 (by omega) h1 s hs
        have := (h s' hs').2; omega
    · rintro ⟨h2, h3⟩ s hs
      constructor
      · obtain ⟨s', hs', hle⟩ := hlow a t a1 h2 h1 s hs
        exact (a4 (by omega) s' hs').trans hle
      · by_contra h'
        exact b3 t h0 h3 ⟨s, hs, by omega⟩
  rw [key]
  split_ifs with hab
  · simp only; omega
  · simp only; omega

/-- "whether all best rows are `≥ r₀`, say, is decided by comparing the maximum over all feasible rows with the
maximum over those below `r₀`" (`x` and `y` are these maxima; if there is no row below `r₀` the answer is yes). -/
theorem all_ge_iff {R : Finset ℕ} {v : ℕ → ℤ} {x y : ℤ} {k : ℕ} (h : IsMax R v x)
    (h' : IsMax (R.filter (· < k)) v y) : (∀ s, Best R v s → k ≤ s) ↔ y < x := by
  obtain ⟨s', hs', e⟩ := h'.2
  rw [Finset.mem_filter] at hs'
  have hle := h.1 s' hs'.1
  constructor
  · intro hall
    by_contra hc
    have := hall s' (h.best.mpr ⟨hs'.1, by omega⟩); omega
  · intro hlt s hs
    by_contra hc
    obtain ⟨a, b⟩ := h.best.mp hs
    have := h'.1 s (Finset.mem_filter.mpr ⟨a, by omega⟩); omega

end RangeLIS.PaperText.Legs
