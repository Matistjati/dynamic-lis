import RangeLIS.PaperText.DRank
import RangeLIS.PaperText.DSwitch

/-!
# Strips have length `≤ S` (build) and `≤ 2S` (later), and equation (step)

`eq_step`: `d_ν(i,t) = max_s (d_{ν-1}(i,s) + K_ν(s,t))` over the feasible rows, for `ν ≥ 2`, and
`d_1(i,t) = K_1(s_i,t)`; both in one statement with `rowsA`.
-/

namespace RangeLIS.PaperText.Legs

variable {M Y r : ℕ} {p : Fin r → Pair} {P₀ P : Finset Pair} {S g ν : ℕ} {Γ : ℕ → Staircase M Y} {c : Pair}

/-- "a strip has length at most `S` at the build" -/
theorem strip_len_build (hp : Pivots M Y p) (h₀ : PointSet M Y P₀) (hS : 1 ≤ S) (hΓ : LayerStairs p P₀ S g Γ)
    (h1 : 1 ≤ ν) (h2 : ν ≤ g) : len (strip p Γ P₀ ν) ≤ S := by
  rw [len_le_iff]
  intro C hC hc
  have hrel : ∀ x ∈ C, x ∈ rel p P₀ := fun x hx => by
    have := Finset.mem_filter.mp (hC hx)
    exact Finset.mem_filter.mpr ⟨this.1, this.2.1⟩
  have hmap : ∀ x ∈ C, rankIn (rel p P₀) x ∈ Finset.Ioc ((ν - 1) * S) (ν * S) := fun x hx =>
    Finset.mem_Ioc.mpr ((mem_strip_build hp h₀ hS hΓ h1 h2 (hrel x hx)).mp (hC hx))
  have hinj : Set.InjOn (rankIn (rel p P₀)) (C : Set Pair) := by
    intro x hx y hy e
    by_contra hne
    rcases hc x hx y hy hne with h | h
    · have := rankIn_lt (hrel x hx) (hrel y hy) h; omega
    · have := rankIn_lt (hrel y hy) (hrel x hx) h; omega
  have := Finset.card_le_card_of_injOn _ hmap hinj
  rw [Nat.card_Ioc] at this
  have e : ν * S = (ν - 1) * S + S := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [Nat.add_sub_cancel_left]; ring
  omega

/-- "and at most `2S` at any time": at most `S` points have appeared since the build. -/
theorem strip_len_now (hp : Pivots M Y p) (h₀ : PointSet M Y P₀) (hS : 1 ≤ S) (hΓ : LayerStairs p P₀ S g Γ)
    (h1 : 1 ≤ ν) (h2 : ν ≤ g) (hage : (P \ P₀).card ≤ S) : len (strip p Γ P ν) ≤ 2 * S := by
  have hsub : strip p Γ P ν ⊆ strip p Γ P₀ ν ∪ (P \ P₀) := by
    intro x hx
    have := Finset.mem_filter.mp hx
    rw [Finset.mem_union, Finset.mem_sdiff]
    by_cases h : x ∈ P₀
    · exact Or.inl (Finset.mem_filter.mpr ⟨h, this.2⟩)
    · exact Or.inr ⟨this.1, h⟩
  have a := (len_mono hsub).trans (len_union_le _ _)
  have b := strip_len_build hp h₀ hS hΓ h1 h2
  omega

/-- "new points join the strip in which they lie": every relevant point lies in exactly one strip. -/
theorem exists_strip (hp : Pivots M Y p) (h₀ : PointSet M Y P₀) (hP : PointSet M Y P)
    (hΓ : LayerStairs p P₀ S g Γ) (hc : c ∈ P) (hr : Relevant p c) :
    ∃! ν, (1 ≤ ν ∧ ν ≤ g) ∧ c ∈ strip p Γ P ν := by
  classical
  have hv := hP.isVertex hc
  have hex : ∃ ν, Under (Γ ν) c := ⟨g, under_top hΓ hv⟩
  have h1 := Nat.find_spec hex
  have h2 : ∀ μ < Nat.find hex, ¬ Under (Γ μ) c := fun μ hμ => Nat.find_min hex hμ
  have h3 : Nat.find hex ≤ g := Nat.find_min' hex (under_top hΓ hv)
  generalize Nat.find hex = ν at h1 h2 h3
  have h0 : 1 ≤ ν := by
    rcases Nat.eq_zero_or_pos ν with rfl | h
    · exact absurd h1 (past_zero hp hΓ hr)
    · exact h
  refine ⟨ν, ⟨⟨h0, h3⟩, Finset.mem_filter.mpr ⟨hc, hr, h2 _ (by omega), h1⟩⟩, ?_⟩
  rintro μ ⟨⟨m1, m2⟩, hm⟩
  obtain ⟨_, _, m3, m4⟩ := Finset.mem_filter.mp hm
  rcases lt_trichotomy μ ν with h | h | h
  · exact absurd m4 (h2 _ h)
  · exact h
  · exact absurd (under_of_stLe (stairs_mono hp h₀ hΓ (show ν ≤ μ - 1 by omega) (by omega)) h1) m3

/-- Between a vertex of `Γ_{ν-1}` above a pivot and a vertex of `Γ_ν` only the points of strip `ν` count. -/
theorem ch_strip {i : Fin r} {s t : ℕ} (hs : s ≤ M + Y) (ht : t ≤ M + Y) (h : p i ≤ Γ (ν - 1) s) :
    KK p Γ P ν s t = ch P (Γ (ν - 1) s) (Γ ν t) := by
  unfold KK KM
  apply ch_congr
  intro x h1 h2
  constructor
  · intro hx; exact (Finset.mem_filter.mp hx).1
  · intro hx
    exact Finset.mem_filter.mpr ⟨hx, ⟨i, h.1.trans_lt h1.1, h.2.trans_lt h1.2⟩, past_of_slt hs h1, ⟨t, ht, h2⟩⟩

/-- `x` is the maximum of `v` over `R`. -/
def IsMax (R : Finset ℕ) (v : ℕ → ℤ) (x : ℤ) : Prop := (∀ s ∈ R, v s ≤ x) ∧ ∃ s ∈ R, v s = x

/-- Every pivot is under every `Γ_μ`. -/
theorem pivot_under (hp : Pivots M Y p) (h₀ : PointSet M Y P₀) (hΓ : LayerStairs p P₀ S g Γ) {μ : ℕ} (h : μ ≤ g)
    (i : Fin r) : Under (Γ μ) (p i) :=
  under_of_stLe (stairs_mono hp h₀ hΓ (Nat.zero_le μ) h) (onSt_under (hΓ.low_on i))

/-- A vertex of a higher staircase is past the lower one or on it. -/
theorem past_or_on {G G' : Staircase M Y} (h : StLe G G') {t : ℕ} (ht : t ≤ M + Y) :
    ¬ Under G (G' t) ∨ OnSt G (G' t) := by
  by_cases hu : Under G (G' t)
  · right
    have := (under_iff_diag ht (G'.diag ht)).mp hu
    exact ⟨t, ht, le_antisymm (h t ht) this⟩
  · exact Or.inl hu

/-- Equation (step) over the feasible rows, for every `ν ≥ 1`. -/
theorem eq_step_feas (hp : Pivots M Y p) (h₀ : PointSet M Y P₀) (hP : PointSet M Y P)
    (hΓ : LayerStairs p P₀ S g Γ) (h2 : ν ≤ g) {i : Fin r} {t : ℕ} (ht : t ≤ M + Y) (hpt : p i ≤ Γ ν t) :
    IsMax (feas (p i) (Γ (ν - 1)) (Γ ν) t) (val p Γ P ν i t) (dd p Γ P ν i t) := by
  have mem : ∀ s, s ∈ feas (p i) (Γ (ν - 1)) (Γ ν) t ↔ s ≤ M + Y ∧ p i ≤ Γ (ν - 1) s ∧ Γ (ν - 1) s ≤ Γ ν t := by
    intro s; simp [feas, Nat.lt_succ_iff]
  constructor
  · intro s hs
    obtain ⟨h1, h3, _⟩ := (mem s).mp hs
    unfold val dd
    rw [ch_strip h1 ht h3]
    exact ch_join hP.injPos _ _ _
  · obtain ⟨s, h1, h3, h4, e⟩ := split hP (Γ (ν - 1)) (hp.vert i) ((Γ ν).vert ht) hpt
      (pivot_under hp h₀ hΓ (by omega) i) (past_or_on (stairs_mono hp h₀ hΓ (by omega) h2) ht)
    refine ⟨s, (mem s).mpr ⟨h1, h3, h4⟩, ?_⟩
    unfold val dd
    rw [ch_strip h1 ht h3]
    exact e

/-- **Equation (step)** of Section "Strips": for `ν ≥ 2` the maximum over the feasible rows, and for `ν = 1` the
single row `s_i` with `Γ₀(s_i) = p_i`. -/
theorem eq_step (hp : Pivots M Y p) (h₀ : PointSet M Y P₀) (hP : PointSet M Y P)
    (hΓ : LayerStairs p P₀ S g Γ) (h2 : ν ≤ g) {i : Fin r} {t : ℕ} (ht : t ≤ M + Y) (hpt : p i ≤ Γ ν t) :
    IsMax (rowsA p Γ ν i t) (val p Γ P ν i t) (dd p Γ P ν i t) := by
  unfold rowsA
  split_ifs with h
  · subst h
    have mem : ∀ s, s ∈ (Finset.range (M + Y + 1)).filter (fun s => Γ 0 s = p i) ↔ s ≤ M + Y ∧ Γ 0 s = p i := by
      intro s; simp [Nat.lt_succ_iff]
    have key : ∀ s, s ≤ M + Y → Γ 0 s = p i → val p Γ P 1 i t s = dd p Γ P 1 i t := by
      intro s hs e
      unfold val
      rw [ch_strip (i := i) hs ht (by rw [Nat.sub_self, e])]
      unfold dd
      rw [Nat.sub_self, e]
      have : ch P (p i) (p i) = 0 := by
        apply ch_empty_rect _ le_rfl
        rintro x _ ⟨a, b⟩
        have := a.1; have := b.1; omega
      omega
    constructor
    · intro s hs
      exact (key s ((mem s).mp hs).1 ((mem s).mp hs).2).le
    · obtain ⟨s, hs, e⟩ := hΓ.low_on i
      exact ⟨s, (mem s).mpr ⟨hs, e⟩, key s hs e⟩
  · exact eq_step_feas hp h₀ hP hΓ h2 ht hpt

/-- `Best` rows are those that reach the maximum. -/
theorem IsMax.best {R : Finset ℕ} {v : ℕ → ℤ} {x : ℤ} (h : IsMax R v x) {s : ℕ} : Best R v s ↔ s ∈ R ∧ v s = x := by
  obtain ⟨h1, s', h2, h3⟩ := h
  constructor
  · rintro ⟨a, b⟩; exact ⟨a, le_antisymm (h1 s a) (h3 ▸ b s' h2)⟩
  · rintro ⟨a, b⟩; exact ⟨a, fun s'' h'' => b ▸ h1 s'' h''⟩

/-- Lemma "Interval" for one column: if the values of the rows in `G` grow by one and the others stay, then the
maximum grows if and only if all best rows of the higher state are in `G`. -/
theorem IsMax.change {R : Finset ℕ} {v w : ℕ → ℤ} {x y : ℤ} (hv : IsMax R v x) (hw : IsMax R w y) {G : ℕ → Prop}
    (h1 : ∀ s ∈ R, G s → v s = w s + 1) (h2 : ∀ s ∈ R, ¬ G s → v s = w s) :
    (x ≠ y ↔ ∀ s, Best R v s → G s) ∧ (x = y ∨ x = y + 1) := by
  have b := fun s => hv.best (s := s)
  obtain ⟨u1, s1, m1, e1⟩ := hv
  obtain ⟨u2, s2, m2, e2⟩ := hw
  have k1 : y ≤ x := by
    by_cases h : G s2
    · have := h1 s2 m2 h; have := u1 s2 m2; omega
    · have := h2 s2 m2 h; have := u1 s2 m2; omega
  have k2 : x ≤ y + 1 := by
    by_cases h : G s1
    · have := h1 s1 m1 h; have := u2 s1 m1; omega
    · have := h2 s1 m1 h; have := u2 s1 m1; omega
  refine ⟨⟨fun hne s hs => ?_, fun h hxy => ?_⟩, by omega⟩
  · by_contra hG
    obtain ⟨m, e⟩ := (b s).mp hs
    have := h2 s m hG; have := u2 s m; omega
  · by_cases hG : G s2
    · have := h1 s2 m2 hG; have := u1 s2 m2; omega
    · have := h2 s2 m2 hG
      exact hG (h s2 ((b s2).mpr ⟨m2, by omega⟩))

end RangeLIS.PaperText.Legs
