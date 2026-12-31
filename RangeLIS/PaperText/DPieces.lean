import RangeLIS.PaperText.DStripCount
import RangeLIS.PaperText.DExist

/-!
# Section "The matrix of a strip": the description of `K` by marked steps, and the pieces of `r₀`, `r₁`
-/

namespace RangeLIS.PaperText

open Legs

variable {M Y : ℕ} {Γ Γ' : Staircase M Y} {A : Finset Pair} {c : Pair}

/-- "Let `π₀(ξ)` be the step of `Γ'` with the same position or the same key as `ξ`": this is the kernel without points. -/
theorem kernel_empty {π₀ : ℕ → ℕ} (h : IsKernel ∅ Γ Γ' π₀) {ξ : ℕ} :
    (∀ j, WestAt Γ ξ j → WestAt Γ' (π₀ ξ) j) ∧ ∀ k, NorthAt Γ ξ k → NorthAt Γ' (π₀ ξ) k :=
  ⟨fun _ hj => kernel_west h hj (by simp), fun _ hk => kernel_north h hk (by simp)⟩

/-- "we know `π(ξ)` for all steps `ξ` of `Γ` whose position or key belongs to no point": it is `π₀(ξ)`. -/
theorem kernel_unmarked {π π₀ : ℕ → ℕ} (h : IsKernel A Γ Γ' π) (h₀ : IsKernel ∅ Γ Γ' π₀) {ξ : ℕ} (h1 : 1 ≤ ξ)
    (h2 : ξ ≤ M + Y) (hm : ¬ Marked Γ A ξ) : π ξ = π₀ ξ := by
  unfold Marked at hm
  rw [not_or] at hm
  obtain ⟨hw, hn⟩ := hm
  have hst := Γ.step (ξ - 1) (by omega)
  rw [Nat.sub_add_cancel h1] at hst
  rcases hst with e | e
  · have w : WestAt Γ ξ (Γ (ξ - 1)).1 := ⟨h1, h2, rfl, by rw [e]⟩
    exact (kernel_west h w fun a ha e' => hw ⟨a, ha, by rw [e']; exact w⟩).unique (kernel_west h₀ w (by simp))
  · have w : NorthAt Γ ξ ((Γ (ξ - 1)).2 + 1) := ⟨h1, h2, by ring, by rw [e]⟩
    exact (kernel_north h w fun a ha e' => hn ⟨a, ha, by rw [e']; exact w⟩).unique (kernel_north h₀ w (by simp))

/-- "If `K₀` is the matrix without points, then
`K(s,t) = K₀(s,t)+#{ξ ≤ s marked : π(ξ) ≤ t}-#{ξ ≤ s marked : π₀(ξ) ≤ t}`." -/
theorem strip_formula {π π₀ : ℕ → ℕ} (h : IsKernel A Γ Γ' π) (h₀ : IsKernel ∅ Γ Γ' π₀) (Mk : ℕ → Prop)
    [DecidablePred Mk] (hMk : ∀ ξ, Mk ξ ↔ Marked Γ A ξ) {s t : ℕ} (hs : s ≤ M + Y) (ht : t ≤ M + Y) :
    KM A Γ Γ' s t = KM ∅ Γ Γ' s t +
      (((Finset.Icc 1 s).filter fun ξ => Mk ξ ∧ π ξ ≤ t).card : ℕ) -
      (((Finset.Icc 1 s).filter fun ξ => Mk ξ ∧ π₀ ξ ≤ t).card : ℕ) := by
  have split : ∀ f : ℕ → ℕ, ((Finset.Icc 1 s).filter fun ξ => f ξ ≤ t).card =
      ((Finset.Icc 1 s).filter fun ξ => Mk ξ ∧ f ξ ≤ t).card + ((Finset.Icc 1 s).filter fun ξ => ¬ Mk ξ ∧ f ξ ≤ t).card := by
    intro f
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    · rw [Finset.disjoint_filter]; tauto
  have same : ((Finset.Icc 1 s).filter fun ξ => ¬ Mk ξ ∧ π ξ ≤ t) = (Finset.Icc 1 s).filter fun ξ => ¬ Mk ξ ∧ π₀ ξ ≤ t := by
    apply Finset.filter_congr
    intro ξ hξ
    rw [Finset.mem_Icc] at hξ
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, by rwa [← kernel_unmarked h h₀ hξ.1 (by omega) fun h' => a ((hMk ξ).mpr h')]⟩
    · rintro ⟨a, b⟩; exact ⟨a, by rwa [kernel_unmarked h h₀ hξ.1 (by omega) fun h' => a ((hMk ξ).mpr h')]⟩
  have e := h.eq s hs t ht
  have e₀ := h₀.eq s hs t ht
  rw [split π, same] at e
  rw [split π₀] at e₀
  rw [e, e₀]
  push_cast
  ring

/-- "We call the other steps, at most two for each point, *marked*". -/
theorem marked_count (Mk : ℕ → Prop) [DecidablePred Mk] (hMk : ∀ ξ, Mk ξ → Marked Γ A ξ) :
    ((Finset.Icc 1 (M + Y)).filter Mk).card ≤ 2 * A.card := by
  classical
  let f : Pair × Bool → ℕ := fun x =>
    if h : ∃ ξ, (if x.2 then WestAt Γ ξ x.1.1 else NorthAt Γ ξ x.1.2) then h.choose else 0
  have hsub : (Finset.Icc 1 (M + Y)).filter Mk ⊆ (A ×ˢ Finset.univ).image f := by
    intro ξ hξ
    rw [Finset.mem_image]
    rcases hMk ξ (Finset.mem_filter.mp hξ).2 with ⟨a, ha, w⟩ | ⟨a, ha, w⟩
    · have hex : ∃ ξ, (if (true : Bool) then WestAt Γ ξ a.1 else NorthAt Γ ξ a.2) := ⟨ξ, by simpa using w⟩
      refine ⟨(a, true), Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩, ?_⟩
      have := hex.choose_spec
      simp only [f, dif_pos hex]
      exact WestAt.unique (by simpa using this) w
    · have hex : ∃ ξ, (if (false : Bool) then WestAt Γ ξ a.1 else NorthAt Γ ξ a.2) := ⟨ξ, by simpa using w⟩
      refine ⟨(a, false), Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩, ?_⟩
      have := hex.choose_spec
      simp only [f, dif_pos hex]
      exact NorthAt.unique (by simpa using this) w
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]; omega

/-- The pieces of `t ↦ [r₀(t),r₁(t)]`: if `t+1` is not `π↑(ξ)` or `π↓(ξ)` for a step `ξ` with `π↑(ξ) ≠ π↓(ξ)`, then
columns `t` and `t+1` are both full or both not full, and the interval is the same. -/
theorem strip_pieces (hA : IsStrip Γ Γ' (insert c A)) {r₀ r₁ : ℕ → ℕ} (hr : IsRows Γ Γ' A c r₀ r₁)
    {πu πd : ℕ → ℕ} (hu : IsKernel (insert c A) Γ Γ' πu) (hd : IsKernel A Γ Γ' πd) {t : ℕ} (ht : t + 1 ≤ M + Y)
    (hno : ∀ ξ, 1 ≤ ξ → ξ ≤ M + Y → πu ξ ≠ πd ξ → t + 1 ≠ πu ξ ∧ t + 1 ≠ πd ξ) :
    (Full Γ Γ' A c t ↔ Full Γ Γ' A c (t + 1)) ∧
      (Full Γ Γ' A c t → r₀ t = r₀ (t + 1) ∧ r₁ t = r₁ (t + 1)) := by
  have go : Full Γ Γ' A c t → Full Γ Γ' A c (t + 1) ∧ r₀ t = r₀ (t + 1) ∧ r₁ t = r₁ (t + 1) := by
    intro hf
    obtain ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ := lem_strip_all hA r₀ r₁ hr πu πd hu hd t (by omega) hf
    have n1 := hno (r₀ t) a1 a2 (by omega)
    have n2 := hno (r₁ t + 1) b1 b2 (by omega)
    obtain ⟨f1, e1⟩ := lem_strip_r0 r₀ r₁ hr πu πd hu hd (r₀ t) a1 a2 (t + 1) (by omega) (by omega)
    obtain ⟨_, e2⟩ := lem_strip_r1 r₀ r₁ hr πu πd hu hd (r₁ t + 1) b1 b2 (t + 1) (by omega) (by omega)
    exact ⟨f1, e1.symm, by omega⟩
  refine ⟨⟨fun h => (go h).1, fun hf => ?_⟩, fun h => (go h).2⟩
  obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := lem_strip_all hA r₀ r₁ hr πu πd hu hd (t + 1) ht hf
  have n1 := hno (r₀ (t + 1)) a1 a2 (by omega)
  exact (lem_strip_r0 r₀ r₁ hr πu πd hu hd (r₀ (t + 1)) a1 a2 t (by omega) (by omega)).1

/-- "The function … has `O(S)` pieces": the interval changes at most `4Λ+4` times. -/
theorem strip_pieces_count (hle : StLe Γ Γ') (hA : IsStrip Γ Γ' (insert c A)) {r₀ r₁ : ℕ → ℕ} (hr : IsRows Γ Γ' A c r₀ r₁)
    {πu πd : ℕ → ℕ} (hu : IsKernel (insert c A) Γ Γ' πu) (hd : IsKernel A Γ Γ' πd) {Λ : ℕ}
    (hΛ : len (insert c A) ≤ Λ) (Ch : ℕ → Prop) [DecidablePred Ch]
    (hCh : ∀ t, Ch t → ¬ ((Full Γ Γ' A c t ↔ Full Γ Γ' A c (t + 1)) ∧
      (Full Γ Γ' A c t → r₀ t = r₀ (t + 1) ∧ r₁ t = r₁ (t + 1)))) :
    ((Finset.range (M + Y)).filter Ch).card ≤ 4 * Λ + 4 := by
  classical
  let X := (Finset.Icc 1 (M + Y)).filter fun ξ => πu ξ ≠ πd ξ
  have hX : X.card ≤ 2 * Λ + 2 := lem_strip_count hle hA Λ hΛ πu πd hu hd
  have hsub : (Finset.range (M + Y)).filter Ch ⊆ X.image (fun ξ => πu ξ - 1) ∪ X.image fun ξ => πd ξ - 1 := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    by_contra hno
    rw [Finset.mem_union, not_or, Finset.mem_image, Finset.mem_image] at hno
    refine hCh t ht.2 (strip_pieces hA hr hu hd (by omega) fun ξ h1 h2 hne => ?_)
    have hmem : ξ ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hne⟩
    exact ⟨fun e => hno.1 ⟨ξ, hmem, by omega⟩, fun e => hno.2 ⟨ξ, hmem, by omega⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (X.image fun ξ => πu ξ - 1) (X.image fun ξ => πd ξ - 1)
  have h3 := Finset.card_image_le (s := X) (f := fun ξ => πu ξ - 1)
  have h4 := Finset.card_image_le (s := X) (f := fun ξ => πd ξ - 1)
  omega

end RangeLIS.PaperText
