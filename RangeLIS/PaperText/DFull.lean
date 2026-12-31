import RangeLIS.PaperText.DLayerStep

/-!
# `lem:full` (Section "A local event", search (A))

First the statement about rows and columns alone (`search_full`); then the monotonicity of best rows and of
`r₀, r₁`; then `lem_full` for strip `ν₀` of a layer.
-/

namespace RangeLIS.PaperText

open Legs

variable {M Y r : ℕ}

namespace Legs

theorem isNextFull_unique {Fu : ℕ → Prop} {t₁ t u u' : ℕ} (h : IsNextFull Fu t₁ t u) (h' : IsNextFull Fu t₁ t u') :
    u = u' := by
  obtain ⟨a1, _, a3, a4⟩ := h
  obtain ⟨b1, _, b3, b4⟩ := h'
  rcases lt_trichotomy u u' with h | h | h
  · exact absurd a3 (b4 u a1 h)
  · exact h
  · exact absurd b3 (a4 u' b1 h)

/-- "Let `u(t)` be the first full column `≥ t`": it is `t` if `t` is full, and `u(t+1)` otherwise. -/
theorem isNextFull_self {Fu : ℕ → Prop} {t₁ t : ℕ} (h : Fu t) (ht : t ≤ t₁) : IsNextFull Fu t₁ t t :=
  ⟨le_rfl, ht, h, fun _ a b => absurd a (by omega)⟩

theorem exists_nextFull {Fu : ℕ → Prop} {t₁ t u : ℕ} (h : Fu u) (h1 : t ≤ u) (h2 : u ≤ t₁) :
    ∃ v, IsNextFull Fu t₁ t v ∧ v ≤ u := by
  classical
  have hex : ∃ v, t ≤ v ∧ Fu v := ⟨u, h1, h⟩
  have hle : Nat.find hex ≤ u := Nat.find_min' hex ⟨h1, h⟩
  exact ⟨Nat.find hex, ⟨(Nat.find_spec hex).1, hle.trans h2, (Nat.find_spec hex).2, fun v a b c =>
    Nat.find_min hex b ⟨a, c⟩⟩, hle⟩

theorem nextFull_mono {Fu : ℕ → Prop} {t₁ t t' u u' : ℕ} (h : IsNextFull Fu t₁ t u) (h' : IsNextFull Fu t₁ t' u')
    (htt : t ≤ t') : u ≤ u' := by
  by_contra hlt
  exact h.2.2.2 u' (htt.trans h'.1) (by omega) h'.2.2.1

end Legs

/-- The search (A), for abstract rows: `B t s` says that `s` is a best row at column `t` in the state `↑`.
Assumed: the best rows do not decrease; `r₀, r₁` do not increase from one full column to the next; and the columns that
are asked for form an interval (`hint`).  The proof uses `hint` where the text says "and `H_i` is an interval by Lemma
One point": the full columns alone need not form an interval. -/
theorem search_full (Fu : ℕ → Prop) (B : ℕ → ℕ → Prop) (r₀ r₁ : ℕ → ℕ) (t₀ t₁ : ℕ)
    (hlow : ∀ t t', t₀ ≤ t → t ≤ t' → t' ≤ t₁ → ∀ s', B t' s' → ∃ s, B t s ∧ s ≤ s')
    (hhigh : ∀ t t', t₀ ≤ t → t ≤ t' → t' ≤ t₁ → ∀ s, B t s → ∃ s', B t' s' ∧ s ≤ s')
    (hr₀ : ∀ t t', t₀ ≤ t → t ≤ t' → t' ≤ t₁ → Fu t → Fu t' → r₀ t' ≤ r₀ t)
    (hr₁ : ∀ t t', t₀ ≤ t → t ≤ t' → t' ≤ t₁ → Fu t → Fu t' → r₁ t' ≤ r₁ t)
    (hint : ∀ t t' t'', t₀ ≤ t → t ≤ t' → t' ≤ t'' → t'' ≤ t₁ → (Fu t ∧ ∀ s, B t s → r₀ t ≤ s ∧ s ≤ r₁ t) →
      (Fu t'' ∧ ∀ s, B t'' s → r₀ t'' ≤ s ∧ s ≤ r₁ t'') → Fu t' ∧ ∀ s, B t' s → r₀ t' ≤ s ∧ s ≤ r₁ t') :
    (∀ t t', t₀ ≤ t → t ≤ t' → Low Fu B r₀ t₁ t → Low Fu B r₀ t₁ t') ∧
    (∀ t t', t₀ ≤ t → t ≤ t' → High Fu B r₁ t₁ t → High Fu B r₁ t₁ t') ∧
    ∀ a b, IsFirst (Low Fu B r₀ t₁) t₀ t₁ a → IsFirst (High Fu B r₁ t₁) t₀ t₁ b →
      (a < b → ∃ ua, IsNextFull Fu t₁ a ua ∧ ∀ t, t₀ ≤ t → t ≤ t₁ →
        ((Fu t ∧ ∀ s, B t s → r₀ t ≤ s ∧ s ≤ r₁ t) ↔ ua ≤ t ∧ t ≤ b - 1)) ∧
      (b ≤ a → ∀ t, t₀ ≤ t → t ≤ t₁ → ¬ (Fu t ∧ ∀ s, B t s → r₀ t ≤ s ∧ s ≤ r₁ t)) := by
  have lowM : ∀ t t', t₀ ≤ t → t ≤ t' → Low Fu B r₀ t₁ t → Low Fu B r₀ t₁ t' := by
    intro t t' h0 htt h u' hu' s' hs'
    obtain ⟨u, hu, huu⟩ := exists_nextFull hu'.2.2.1 (htt.trans hu'.1) hu'.2.1
    obtain ⟨s, hs, hss⟩ := hlow u u' (h0.trans hu.1) huu hu'.2.1 s' hs'
    exact (hr₀ u u' (h0.trans hu.1) huu hu'.2.1 hu.2.2.1 hu'.2.2.1).trans ((h u hu s hs).trans hss)
  have highM : ∀ t t', t₀ ≤ t → t ≤ t' → High Fu B r₁ t₁ t → High Fu B r₁ t₁ t' := by
    intro t t' h0 htt h u' hu'
    obtain ⟨u, hu, huu⟩ := exists_nextFull hu'.2.2.1 (htt.trans hu'.1) hu'.2.1
    obtain ⟨s, hs, hss⟩ := h u hu
    obtain ⟨s', hs', hss'⟩ := hhigh u u' (h0.trans hu.1) huu hu'.2.1 s hs
    exact ⟨s', hs', (hr₁ u u' (h0.trans hu.1) huu hu'.2.1 hu.2.2.1 hu'.2.2.1).trans_lt (hss.trans_le hss')⟩
  -- a full column is a hit if and only if `Low` is yes and `High` is no
  have hit : ∀ t, t₀ ≤ t → t ≤ t₁ → Fu t →
      ((∀ s, B t s → r₀ t ≤ s ∧ s ≤ r₁ t) ↔ Low Fu B r₀ t₁ t ∧ ¬ High Fu B r₁ t₁ t) := by
    intro t h0 h1 hF
    have hs := isNextFull_self hF h1
    constructor
    · intro h
      refine ⟨fun u hu s hB => ?_, fun hH => ?_⟩
      · obtain rfl := isNextFull_unique hu hs; exact (h s hB).1
      · obtain ⟨s, hB, hlt⟩ := hH t hs; have := (h s hB).2; omega
    · rintro ⟨hL, hH⟩ s hB
      refine ⟨hL t hs s hB, ?_⟩
      by_contra hlt
      exact hH fun u hu => by
        obtain rfl := isNextFull_unique hu hs; exact ⟨s, hB, by omega⟩
  -- in terms of `a` and `b`
  have first : ∀ a b, IsFirst (Low Fu B r₀ t₁) t₀ t₁ a → IsFirst (High Fu B r₁ t₁) t₀ t₁ b →
      ∀ t, t₀ ≤ t → t ≤ t₁ → Fu t → ((∀ s, B t s → r₀ t ≤ s ∧ s ≤ r₁ t) ↔ a ≤ t ∧ t < b) := by
    intro a b ha hb t h0 h1 hF
    rw [hit t h0 h1 hF]
    constructor
    · rintro ⟨hL, hH⟩
      constructor
      · by_contra h; exact ha.2.2.1 t h0 (by omega) hL
      · by_contra h; exact hH (highM b t hb.1 (by omega) (hb.2.2.2 (by omega)))
    · rintro ⟨h2, h3⟩
      exact ⟨lowM a t ha.1 h2 (ha.2.2.2 (by omega)), hb.2.2.1 t h0 h3⟩
  refine ⟨lowM, highM, fun a b ha hb => ⟨fun hab => ?_, fun hba t h0 h1 h => ?_⟩⟩
  · -- `b-1` is full
    have hb1 : t₀ ≤ b - 1 := by have := ha.1; omega
    have hbt : b - 1 ≤ t₁ := by have := hb.2.1; omega
    have hno := hb.2.2.1 (b - 1) hb1 (by omega)
    have hfull : Fu (b - 1) := by
      by_contra hnf
      apply hno
      intro u hu
      have hne : u ≠ b - 1 := fun e => hnf (e ▸ hu.2.2.1)
      have hbu : b ≤ u := by have := hu.1; omega
      have hbn : IsNextFull Fu t₁ b u := ⟨hbu, hu.2.1, hu.2.2.1, fun u' h1 h2 => hu.2.2.2 u' (by omega) h2⟩
      exact hb.2.2.2 (hbu.trans hu.2.1) u hbn
    obtain ⟨ua, hua, hle⟩ := exists_nextFull hfull (show a ≤ b - 1 by omega) hbt
    refine ⟨ua, hua, fun t h0 h1 => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have := (first a b ha hb t h0 h1 h.1).mp h.2
      refine ⟨?_, by omega⟩
      by_contra hlt
      exact hua.2.2.2 t this.1 (by omega) h.1
    · have h2 := hua.1; have h3 := ha.1
      refine hint ua t (b - 1) (by omega) h.1 h.2 hbt ⟨hua.2.2.1, ?_⟩ ⟨hfull, ?_⟩
      · exact (first a b ha hb ua (by omega) hua.2.1 hua.2.2.1).mpr ⟨hua.1, by omega⟩
      · exact (first a b ha hb (b - 1) hb1 hbt hfull).mpr ⟨by omega, by omega⟩
  · have := (first a b ha hb t h0 h1 h.1).mp h.2
    omega

/-! ### Monotonicity of best rows and of `r₀, r₁` -/

namespace Legs

/-- Lemma "Winners" for rows whose feasible columns fit together (condition (crossing)). -/
theorem best_mono {R : Finset ℕ} {R' : Finset ℕ} {v v' : ℕ → ℤ}
    (cross : ∀ s s', s < s' → s ∈ R' → s' ∈ R → s ∈ R ∧ s' ∈ R' ∧ v s' + v' s ≤ v s + v' s')
    (hne : ∃ s, Best R v s) (hne' : ∃ s, Best R' v' s) :
    (∀ s', Best R' v' s' → ∃ s, Best R v s ∧ s ≤ s') ∧ (∀ s, Best R v s → ∃ s', Best R' v' s' ∧ s ≤ s') := by
  constructor
  · intro s' hs'
    obtain ⟨s, hs⟩ := hne
    rcases le_or_gt s s' with h | h
    · exact ⟨s, hs, h⟩
    · obtain ⟨a, b, e⟩ := cross s' s h hs'.1 hs.1
      have := hs'.2 s b
      exact ⟨s', ⟨a, fun x hx => (hs.2 x hx).trans (by omega)⟩, le_rfl⟩
  · intro s hs
    obtain ⟨s', hs'⟩ := hne'
    rcases le_or_gt s s' with h | h
    · exact ⟨s', hs', h⟩
    · obtain ⟨a, b, e⟩ := cross s' s h hs'.1 hs.1
      have := hs.2 s' a
      exact ⟨s, ⟨b, fun x hx => (hs'.2 x hx).trans (by omega)⟩, le_rfl⟩

theorem mem_feas {q : Pair} {G G' : Staircase M Y} {t s : ℕ} :
    s ∈ feas q G G' t ↔ s ≤ M + Y ∧ q ≤ G s ∧ G s ≤ G' t := by simp [feas, Nat.lt_succ_iff]

/-- Condition (crossing) for the feasible rows of (step). -/
theorem feas_cross {q : Pair} {G G' : Staircase M Y} {t t' s s' : ℕ} (htt : t ≤ t') (ht : t' ≤ M + Y) (hss : s ≤ s')
    (h : s ∈ feas q G G' t') (h' : s' ∈ feas q G G' t) : s ∈ feas q G G' t ∧ s' ∈ feas q G G' t' := by
  rw [mem_feas] at h h' ⊢
  rw [mem_feas]
  have a := G.nw hss h'.1
  have b := G'.nw htt ht
  have a1 := a.1; have a2 := a.2; have b1 := b.1; have b2 := b.2
  have c1 := h.2.2.1; have c2 := h.2.2.2; have d1 := h'.2.2.1; have d2 := h'.2.2.2
  exact ⟨⟨h.1, h.2.1, by omega, by omega⟩, ⟨h'.1, h'.2.1, by omega, by omega⟩⟩

variable {p : Fin r → Pair} {P₀ P : Finset Pair} {S g ν : ℕ} {Γ : ℕ → Staircase M Y} {c : Pair}

/-- The best rows of (step) do not decrease with the column. -/
theorem best_rows_mono (hP : PointSet M Y P) {i : Fin r} {t t' : ℕ} (htt : t ≤ t') (ht : t' ≤ M + Y)
    {R R' : Finset ℕ} (hR : R = rowsA p Γ ν i t ∧ R' = rowsA p Γ ν i t' ∨
      R = feas (p i) (Γ (ν - 1)) (Γ ν) t ∧ R' = feas (p i) (Γ (ν - 1)) (Γ ν) t')
    (hne : ∃ s, Best R (val p Γ P ν i t) s) (hne' : ∃ s, Best R' (val p Γ P ν i t') s) :
    (∀ s', Best R' (val p Γ P ν i t') s' → ∃ s, Best R (val p Γ P ν i t) s ∧ s ≤ s') ∧
    (∀ s, Best R (val p Γ P ν i t) s → ∃ s', Best R' (val p Γ P ν i t') s' ∧ s ≤ s') := by
  have main : R = feas (p i) (Γ (ν - 1)) (Γ ν) t ∧ R' = feas (p i) (Γ (ν - 1)) (Γ ν) t' →
      (∀ s', Best R' (val p Γ P ν i t') s' → ∃ s, Best R (val p Γ P ν i t) s ∧ s ≤ s') ∧
      (∀ s, Best R (val p Γ P ν i t) s → ∃ s', Best R' (val p Γ P ν i t') s' ∧ s ≤ s') := by
    rintro ⟨rfl, rfl⟩
    refine best_mono (fun s s' hss hs hs' => ?_) hne hne'
    obtain ⟨a, b⟩ := feas_cross htt ht hss.le hs hs'
    refine ⟨a, b, ?_⟩
    have := ch_monge (strip_pts (p := p) (Γ := Γ) (ν := ν) hP).injPos
      ((Γ (ν - 1)).nw hss.le (mem_feas.mp hs').1) ((Γ ν).nw htt ht)
    unfold val KK KM
    omega
  rcases hR with ⟨h1, h2⟩ | h
  · unfold rowsA at h1 h2
    split_ifs at h1 h2 with hν
    · subst h1 h2
      refine best_mono (fun s s' hss hs hs' => ?_) hne hne'
      simp only [Finset.mem_filter, Finset.mem_range] at hs hs'
      have d1 := (Γ 0).diag (show s ≤ M + Y by omega)
      have d2 := (Γ 0).diag (show s' ≤ M + Y by omega)
      rw [hs.2] at d1; rw [hs'.2] at d2; omega
    · exact main ⟨h1, h2⟩
  · exact main h

/-- Lemma "One point": where the intervals of rows are not empty, `r₀(t)` and `r₁(t)` do not increase with `t`. -/
theorem rows_anti {G G' : Staircase M Y} {A : Finset Pair} (hc : c ∉ A) (hA : InjPos (insert c A)) {r₀ r₁ : ℕ → ℕ}
    (hr : IsRows G G' A c r₀ r₁) {t t' : ℕ} (htt : t ≤ t') (ht : t' ≤ M + Y) (hf : Full G G' A c t)
    (hf' : Full G G' A c t') : r₀ t' ≤ r₀ t ∧ r₁ t' ≤ r₁ t := by
  obtain ⟨s, hs, g⟩ := hf
  obtain ⟨s', hs', g'⟩ := hf'
  have a := (hr.gain hs (htt.trans ht)).mp g
  have a' := (hr.gain hs' ht).mp g'
  have refl : ∀ x : Pair, NorthWest x x := fun x => ⟨le_rfl, le_rfl⟩
  constructor
  · by_contra hlt
    have b := (hr.gain (show r₀ t ≤ M + Y by omega) (htt.trans ht)).mpr ⟨le_rfl, by omega⟩
    have := gain_box hc hA b g' (refl _) (G.nw (show r₀ t ≤ s' by omega) hs') (G'.nw htt ht) (refl _)
    have := (hr.gain (by omega) ht).mp this
    omega
  · by_contra hlt
    have b := (hr.gain (show s' ≤ M + Y by omega) ht).mpr a'
    -- the largest row that gains at `t'`, or the last row of all
    by_cases h : r₁ t < s'
    · have := gain_box hc hA g b (G.nw (show s ≤ s' by omega) hs') (refl _) (refl _) (G'.nw htt ht)
      have := (hr.gain hs' (htt.trans ht)).mp this
      omega
    · -- `s' ≤ r₁(t) < r₁(t')`
      have hN : r₁ t + 1 ≤ M + Y ∨ M + Y ≤ r₁ t := by omega
      rcases hN with hN | hN
      · have b' := (hr.gain hN ht).mpr ⟨by omega, by omega⟩
        have := gain_box hc hA g b' (G.nw (show s ≤ r₁ t + 1 by omega) hN) (refl _) (refl _) (G'.nw htt ht)
        have := (hr.gain hN (htt.trans ht)).mp this
        omega
      · -- impossible: the last row does not gain, because `Γ(N) = (0,Y)`
        have := (hr.gain le_rfl (htt.trans ht)).mpr ⟨by omega, hN⟩
        have h1 := this.dom.1.2; have h2 := this.dom.2.2
        rw [G.stop] at h1
        have := (G'.vert (htt.trans ht)).2.2.2
        simp only at h1; omega

end Legs

end RangeLIS.PaperText
