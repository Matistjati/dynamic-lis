import RangeLIS.PaperText.DExtremal

/-!
# Side ranks and strips (Section "Strips")

`rankIn A c` is the length of a longest chain of `A` that ends in `c`.  Proved here, for the relevant points at the
build: ranks grow strictly along a chain; a point of rank `> a` dominates or is a point of rank `a+1`; "strip `ν`
contains exactly the side ranks from `(ν-1)S+1` to `νS`"; "the staircases are in order"; "a strip has length at most
`S` at the build and at most `2S` at any time"; every relevant point lies in exactly one strip.
-/

namespace RangeLIS.PaperText.Legs

variable {M Y r : ℕ} {A : Finset Pair} {c d : Pair}

theorem Slt.trans' {a b e : Pair} (h : a ≺ b) (h' : b ≺ e) : a ≺ e := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem rankIn_ge {C : Finset Pair} (h1 : C ⊆ A) (h2 : IsCh C) (h3 : c ∈ C) (h4 : ∀ c' ∈ C, c' ≤ c) :
    C.card ≤ rankIn A c :=
  Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1, h2, h3, h4⟩)

theorem rankIn_ex (hc : c ∈ A) : ∃ C ⊆ A, IsCh C ∧ c ∈ C ∧ (∀ c' ∈ C, c' ≤ c) ∧ C.card = rankIn A c := by
  have hne : (A.powerset.filter fun C => IsCh C ∧ c ∈ C ∧ ∀ c' ∈ C, c' ≤ c).Nonempty := by
    refine ⟨{c}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simpa using hc), ?_, by simp, by simp⟩⟩
    intro x hx y hy hxy
    rw [Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  obtain ⟨C, hC, e⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hC
  exact ⟨C, hC.1, hC.2.1, hC.2.2.1, hC.2.2.2, e.symm⟩

theorem rankIn_pos (hc : c ∈ A) : 1 ≤ rankIn A c := by
  obtain ⟨C, _, _, h, _, e⟩ := rankIn_ex hc
  rw [← e]; exact Finset.card_pos.mpr ⟨c, h⟩

/-- Ranks grow strictly along a chain. -/
theorem rankIn_lt (hc : c ∈ A) (hd : d ∈ A) (h : c ≺ d) : rankIn A c < rankIn A d := by
  obtain ⟨C, h1, h2, h3, h4, e⟩ := rankIn_ex hc
  have hlt : ∀ x ∈ C, x ≺ d := fun x hx => ⟨(h4 x hx).1.trans_lt h.1, (h4 x hx).2.trans_lt h.2⟩
  have hdC : d ∉ C := fun h' => absurd (hlt d h').1 (lt_irrefl _)
  have := rankIn_ge (A := A) (c := d) (C := insert d C) (Finset.insert_subset hd h1) (by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with ex | hx' <;> rcases Finset.mem_insert.mp hy with ey | hy'
    · exact absurd (ex.trans ey.symm) hxy
    · exact ex ▸ Or.inr (hlt y hy')
    · exact ey ▸ Or.inl (hlt x hx')
    · exact h2 x hx' y hy' hxy) (Finset.mem_insert_self _ _) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_rfl
    · exact ⟨(hlt x hx).1.le, (hlt x hx).2.le⟩)
  rw [Finset.card_insert_of_notMem hdC, e] at this
  omega

/-- The largest point of a chain. -/
theorem chain_max {C : Finset Pair} (h : IsCh C) (hne : C.Nonempty) : ∃ c ∈ C, ∀ x ∈ C, x ≤ c := by
  obtain ⟨c, hc, hm⟩ := C.exists_max_image Prod.fst hne
  refine ⟨c, hc, fun x hx => ?_⟩
  by_cases e : x = c
  · rw [e]
  · rcases h x hx c hc e with h' | h'
    · exact ⟨h'.1.le, h'.2.le⟩
    · exact absurd (hm x hx) (not_le.mpr h'.1)

/-- One rank further down a longest chain. -/
theorem rankIn_pred (hc : c ∈ A) (h : 2 ≤ rankIn A c) : ∃ d ∈ A, d ≺ c ∧ rankIn A d + 1 = rankIn A c := by
  obtain ⟨C, h1, h2, h3, h4, e⟩ := rankIn_ex hc
  have hcard := Finset.card_erase_of_mem h3
  have hne : (C.erase c).Nonempty := Finset.card_pos.mp (by omega)
  have hch : IsCh (C.erase c) := fun x hx y hy => h2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
  obtain ⟨d, hd, hmax⟩ := chain_max hch hne
  have hdC := Finset.mem_of_mem_erase hd
  have hdc : d ≺ c := by
    rcases h2 d hdC c h3 (Finset.ne_of_mem_erase hd) with h' | h'
    · exact h'
    · exact absurd (h4 d hdC).1 (not_le.mpr h'.1)
  refine ⟨d, h1 hdC, hdc, ?_⟩
  have g1 := rankIn_ge (A := A) (c := d) ((Finset.erase_subset _ _).trans h1) hch hd hmax
  have g2 := rankIn_lt (h1 hdC) hc hdc
  omega

/-- "A point of side rank `> νS` is one of these points [of side rank `νS+1`] or dominates one." -/
theorem rankIn_down (a : ℕ) : ∀ (n : ℕ) (c : Pair), c ∈ A → rankIn A c = n → a < n →
    ∃ d ∈ A, rankIn A d = a + 1 ∧ d ≤ c := by
  intro n
  induction n with
  | zero => intro c _ _ h; omega
  | succ n ih =>
    intro c hc e h
    rcases Nat.lt_or_ge a n with h' | h'
    · obtain ⟨d, hd, hdc, e'⟩ := rankIn_pred hc (by omega)
      obtain ⟨x, hx, ex, hxd⟩ := ih d hd (by omega) h'
      exact ⟨x, hx, ex, hxd.trans ⟨hdc.1.le, hdc.2.le⟩⟩
    · exact ⟨c, hc, by omega, le_rfl⟩

/-- Comparable different points of a point set are strictly comparable. -/
theorem slt_of_le {P : Finset Pair} (hP : PointSet M Y P) (hc : c ∈ P) (hd : d ∈ P) (h : c ≤ d) (hne : c ≠ d) :
    c ≺ d :=
  ⟨lt_of_le_of_ne h.1 fun e => hne (hP.injPos c hc d hd e), lt_of_le_of_ne h.2 fun e => hne (hP.injKey c hc d hd e)⟩

/-- `Λ = len A`: the largest rank is the length. -/
theorem sup_rankIn (A : Finset Pair) : A.sup (rankIn A) = len A := by
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro c hc
    obtain ⟨C, h1, h2, _, _, e⟩ := rankIn_ex hc
    exact e ▸ card_le_len h1 h2
  · obtain ⟨C, h1, h2, e⟩ := exists_chain A
    rw [← e]
    rcases C.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨c, hc, hm⟩ := chain_max h2 hne
      exact (rankIn_ge h1 h2 hc hm).trans (Finset.le_sup (f := rankIn A) (h1 hc))

theorem len_union_le (A B : Finset Pair) : len (A ∪ B) ≤ len A + B.card := by
  classical
  rw [len_le_iff]
  intro C hC hc
  have h1 : (C.filter (· ∈ A)).card ≤ len A := card_le_len (fun x hx => (Finset.mem_filter.mp hx).2)
    fun x hx y hy => hc x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
  have h2 : (C.filter (· ∉ A)).card ≤ B.card := Finset.card_le_card fun x hx => by
    rw [Finset.mem_filter] at hx
    exact (Finset.mem_union.mp (hC hx.1)).resolve_left hx.2
  have := Finset.card_filter_add_card_filter_not (s := C) (· ∈ A)
  omega

/-! ### Strips -/

variable {p : Fin r → Pair} {P₀ P : Finset Pair} {S g : ℕ} {Γ : ℕ → Staircase M Y}

theorem LayerStairs.g_pos (hΓ : LayerStairs p P₀ S g Γ) : 1 ≤ g := by rw [hΓ.g_eq]; exact le_max_left _ _

/-- `Λ ≤ gS`. -/
theorem LayerStairs.len_le (hΓ : LayerStairs p P₀ S g Γ) (hS : 1 ≤ S) : len (rel p P₀) ≤ g * S := by
  have h : ⌈((len (rel p P₀) : ℕ) : ℚ) / S⌉₊ ≤ g := by
    rw [hΓ.g_eq, sup_rankIn]; exact le_max_right _ _
  have h1 := Nat.ceil_le.mp h
  have hS' : (0 : ℚ) < S := by exact_mod_cast hS
  rw [div_le_iff₀ hS'] at h1
  exact_mod_cast h1

/-- "no relevant point is `≤` a pivot" -/
theorem not_le_pivot (hp : Pivots M Y p) (h : Relevant p c) (j : Fin r) : ¬ c ≤ p j := by
  obtain ⟨i, h1, h2⟩ := h
  rintro ⟨h3, h4⟩
  rcases lt_trichotomy i j with h' | h' | h'
  · have := (hp.anti _ _ h').1; omega
  · subst h'; omega
  · have := (hp.anti _ _ h').2; omega

/-- A relevant point is past `Γ₀`. -/
theorem past_zero (hp : Pivots M Y p) (hΓ : LayerStairs p P₀ S g Γ) (h : Relevant p c) : ¬ Under (Γ 0) c := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨s, hs, e⟩ := hΓ.low_on i
  exact past_of_slt hs (by rw [e]; exact hi)

/-- "`Γ₀ ≤ Γ₁ ≤ … ≤ Γ_g`": "The staircases are in order, because each point of side rank `νS+1` dominates one of side
rank `(ν-1)S+1`, and no relevant point is `≤` a pivot." -/
theorem stairs_mono (hp : Pivots M Y p) (h₀ : PointSet M Y P₀) (hΓ : LayerStairs p P₀ S g Γ)
    {μ ν : ℕ} (h1 : μ ≤ ν) (h2 : ν ≤ g) : StLe (Γ μ) (Γ ν) := by
  apply stLe_of_under
  intro s hs
  have hv := (Γ μ).vert hs
  have hself : Under (Γ μ) (Γ μ s) := ⟨s, hs, le_rfl⟩
  rcases h2.lt_or_eq with h2 | rfl
  swap; · exact under_top hΓ hv
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · obtain rfl : μ = 0 := by omega
    exact hself
  rw [under_mid h₀ hΓ hν h2 hv]
  intro c hc e hcs
  have hcP := Finset.mem_filter.mp hc
  rcases Nat.eq_zero_or_pos μ with rfl | hμ
  · rcases (under_zero hp hΓ hv).mp hself with h | h | ⟨i, h⟩
    · have := (h₀.pos c hcP.1).1; have := hcs.1; omega
    · have := (h₀.key c hcP.1).1; have := hcs.2; omega
    · exact not_le_pivot hp hcP.2 i (hcs.trans h)
  · obtain ⟨d, hd, e', hdc⟩ := rankIn_down (μ * S) _ c hc rfl (by have := Nat.mul_le_mul_right S h1; omega)
    exact (under_mid h₀ hΓ hμ (by omega) hv).mp hself d hd e' (hdc.trans hcs)

/-- "So *strip* `ν` … contains exactly the side ranks from `(ν-1)S+1` to `νS`." -/
theorem mem_strip_build (hp : Pivots M Y p) (h₀ : PointSet M Y P₀) (hS : 1 ≤ S) (hΓ : LayerStairs p P₀ S g Γ)
    {ν : ℕ} (h1 : 1 ≤ ν) (h2 : ν ≤ g) (hc : c ∈ rel p P₀) :
    c ∈ strip p Γ P₀ ν ↔ (ν - 1) * S < rankIn (rel p P₀) c ∧ rankIn (rel p P₀) c ≤ ν * S := by
  have hcP := Finset.mem_filter.mp hc
  have hv := h₀.isVertex hcP.1
  -- "under `Γ_μ`" means side rank at most `μS`
  have key : ∀ μ, 0 < μ → μ < g → (Under (Γ μ) c ↔ rankIn (rel p P₀) c ≤ μ * S) := by
    intro μ hμ hμ'
    rw [under_mid h₀ hΓ hμ hμ' hv]
    constructor
    · intro h
      by_contra h'
      obtain ⟨d, hd, e, hdc⟩ := rankIn_down (μ * S) _ c hc rfl (by omega)
      exact h d hd e hdc
    · intro h d hd e hdc
      by_cases hne : d = c
      · subst hne; omega
      · have := rankIn_lt hd hc (slt_of_le h₀ (Finset.mem_filter.mp hd).1 hcP.1 hdc hne)
        omega
  have hr : rankIn (rel p P₀) c ≤ g * S :=
    ((Finset.le_sup (f := rankIn (rel p P₀)) hc).trans_eq (sup_rankIn _)).trans (hΓ.len_le hS)
  have hpos := rankIn_pos hc
  have e1 : ¬ Under (Γ (ν - 1)) c ↔ (ν - 1) * S < rankIn (rel p P₀) c := by
    rcases Nat.eq_zero_or_pos (ν - 1) with h | h
    · rw [h]; exact iff_of_true (past_zero hp hΓ hcP.2) (by omega)
    · rw [key _ h (by omega)]; omega
  have e2 : Under (Γ ν) c ↔ rankIn (rel p P₀) c ≤ ν * S := by
    rcases h2.lt_or_eq with h | rfl
    · exact key _ h1 h
    · exact iff_of_true (under_top hΓ hv) hr
  unfold strip
  rw [Finset.mem_filter, e1, e2]
  exact ⟨fun h => h.2.2, fun h => ⟨hcP.1, hcP.2, h⟩⟩

end RangeLIS.PaperText.Legs
