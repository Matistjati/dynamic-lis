import RangeLIS.PaperText.EDrops

/-!
# `E*.lean`, part 11: `lem:eight` (a section of an earlier version of the text, "The new witness")

Proved directly, as in the text. In the library: `Meet.witness_eight`, `Meet.meets_once`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

/-- **One change**, from the old state `(ω,σ)` to the new one `(ω',σ')`, with "`τ = 1` for an increase and `τ = -1` for a decrease": the scores change by a patch, or `τ` is added to the weights of
the rows of an interval. `κ₀ s`, `κ₁ s` are the numbers `c₀(s)`, `c₁(s)` of the text; for a patch any ends with the properties of `lem:ends`, exact or clipped (`RaiseC.scores`). -/
inductive Change (F : Frame) (τ : ℤ) (ω : ℤ → ℤ) (σ : ℤ → ℤ → ℤ) (ω' : ℤ → ℤ) (σ' : ℤ → ℤ → ℤ) (κ₀ κ₁ : ℤ → ℤ) : Prop
  | up : τ = 1 → RaiseC F ω σ ω' σ' κ₀ κ₁ → Change F τ ω σ ω' σ' κ₀ κ₁
  | down : τ = -1 → RaiseC F ω' σ' ω σ κ₀ κ₁ → Change F τ ω σ ω' σ' κ₀ κ₁

/-- "a *witness* `u(s) ∈ I(s)` for each row, such that `u` does not decrease with `s`" -/
structure Wit (F : Frame) (ω : ℤ → ℤ) (σ : ℤ → ℤ → ℤ) (u : ℤ → ℤ) : Prop where
  mem : ∀ s, F.Row s → u s ∈ I F ω σ s
  mono : ∀ s s', F.Row s → F.Row s' → s ≤ s' → u s ≤ u s'

/-- "Let `u'(s)` be the element of `I'(s)` that is nearest to `u(s)`, so `u'(s) = min(max(u(s), i₀'(s)), i₁'(s))`." -/
noncomputable def near (F : Frame) (ω' : ℤ → ℤ) (σ' : ℤ → ℤ → ℤ) (u : ℤ → ℤ) (s : ℤ) : ℤ := min (max (u s) (i₀ F ω' σ' s)) (i₁ F ω' σ' s)

variable {F : Frame} {τ : ℤ} {ω ω' : ℤ → ℤ} {σ σ' : ℤ → ℤ → ℤ} {κ₀ κ₁ : ℤ → ℤ} {s s' z : ℤ} {u : ℤ → ℤ}

theorem J_symm (F : Frame) (ω ω' : ℤ → ℤ) (σ σ' : ℤ → ℤ → ℤ) : J F ω σ ω' σ' = J F ω' σ' ω σ := Set.ext fun _ => and_congr_right fun _ => ne_comm

theorem Change.crossOld (h : Change F τ ω σ ω' σ' κ₀ κ₁) : F.Crossing σ := by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h.crossDn; exact h.crossUp]
theorem Change.crossNew (h : Change F τ ω σ ω' σ' κ₀ κ₁) : F.Crossing σ' := by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h.crossUp; exact h.crossDn]
theorem Change.anti (h : Change F τ ω σ ω' σ' κ₀ κ₁) (r : F.Row s) (r' : F.Row s') (hs : s ≤ s') : κ₀ s' ≤ κ₀ s ∧ κ₁ s' ≤ κ₁ s := by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h.anti r r' hs

theorem Change.J_cases (h : Change F τ ω σ ω' σ' κ₀ κ₁) : J F ω σ ω' σ' = ∅ ∨ ∃ j₀ j₁, j₀ ≤ j₁ ∧ J F ω σ ω' σ' = Set.Icc j₀ j₁ := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · exact E.J_cases h
  · rw [J_symm]; exact E.J_cases h

open Classical in
/-- `eq:fchange` with the sign: `f'_s(z) - f_s(z) = τ (1_J(z) - [c₀(s) ≤ z ≤ c₁(s)])` -/
theorem Change.f_eq (h : Change F τ ω σ ω' σ' κ₀ κ₁) (hfull : F.Full) (hf : F.Feas s z) :
    f F ω' σ' s z - f F ω σ s z = τ * ((if z ∈ J F ω σ ω' σ' then 1 else 0) - if κ₀ s ≤ z ∧ z ≤ κ₁ s then 1 else 0) := by
  rcases h with ⟨e, h⟩ | ⟨e, h⟩
  · rw [e, one_mul]; exact eq_fchange h hfull hf
  · have := eq_fchange h hfull hf
    rw [e, J_symm]; omega

/-- the nearest element of an interval -/
theorem near_mem (hF : F.Mono) (hfull : F.Full) (hσ : F.Crossing σ') (hs : F.Row s) : near F ω' σ' u s ∈ I F ω' σ' s ∧ ∀ y ∈ I F ω' σ' s, |near F ω' σ' u s - u s| ≤ |y - u s| := by
  have k := (i₀_least (ω := ω') (σ := σ') hfull hs).2 (i₁_greatest hfull hs).1
  refine ⟨(mem_I hF hσ hfull hs).2 (by unfold near; omega), fun y hy => ?_⟩
  have := (mem_I hF hσ hfull hs).1 hy
  unfold near
  rcases le_total (u s) (i₀ F ω' σ' s) with c | c
  · rw [max_eq_right c, min_eq_left k, abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega
  rcases le_total (u s) (i₁ F ω' σ' s) with d | d
  · rw [max_eq_left c, min_eq_left d, sub_self, abs_zero]; exact abs_nonneg _
  · rw [max_eq_left c, min_eq_right d, abs_of_nonpos (by omega), abs_of_nonpos (by omega)]; omega

/-- "Since `u` and the ends of `I'` do not decrease with `s`, neither does `u'`." So `u'` is a witness for the new state. -/
theorem near_wit (h : Change F τ ω σ ω' σ' κ₀ κ₁) (hF : F.Mono) (hfull : F.Full) (hu : Wit F ω σ u) : Wit F ω' σ' (near F ω' σ' u) := by
  refine ⟨fun s hs => (near_mem hF hfull h.crossNew hs).1, fun s s' hs hs' l => ?_⟩
  have a := hu.mono s s' hs hs' l
  have b := lem_contact_c (ω := ω') hfull h.crossNew hs hs' l
  unfold near; omega

/-- **`lem:eight`**, first claim: "Let `J = [j₀,j₁]`; if `J = ∅`, leave out the first four of the following numbers. If `u'(s) ≠ u(s)`, then `u'(s)` is one of the eight numbers `j₀-1`, `j₀`, `j₁`,
`j₁+1`, `c₀(s)-1`, `c₀(s)`, `c₁(s)`, `c₁(s)+1`." For exact and for clipped ends (see `Change`). Difference: none. -/
theorem _root_.RangeLIS.PaperText.lem_eight_a (h : Change F τ ω σ ω' σ' κ₀ κ₁) (hF : F.Mono) (hfull : F.Full) (hu : Wit F ω σ u) (hs : F.Row s) (ne : near F ω' σ' u s ≠ u s) :
    (∀ j₀ j₁, j₀ ≤ j₁ → J F ω σ ω' σ' = Set.Icc j₀ j₁ → near F ω' σ' u s ∈ ({j₀ - 1, j₀, j₁, j₁ + 1, κ₀ s - 1, κ₀ s, κ₁ s, κ₁ s + 1} : Set ℤ)) ∧
    (J F ω σ ω' σ' = ∅ → near F ω' σ' u s ∈ ({κ₀ s - 1, κ₀ s, κ₁ s, κ₁ s + 1} : Set ℤ)) := by
  classical
  have L := i₀_least (ω := ω') (σ := σ') hfull hs
  have G := i₁_greatest (ω := ω') (σ := σ') hfull hs
  have k := L.2 G.1
  have mu := hu.mem s hs
  -- between `y` and `y + 1` the difference of `f'` and `f` changes; `n = y + 1` in the first case, `n = y` in the second
  have key : ∃ y, F.Feas s y ∧ F.Feas s (y + 1) ∧ f F ω' σ' s y - f F ω σ s y ≠ f F ω' σ' s (y + 1) - f F ω σ s (y + 1) ∧ (near F ω' σ' u s = y + 1 ∨ near F ω' σ' u s = y) := by
    rcases lt_or_ge (u s) (i₀ F ω' σ' s) with c | c
    · have e : near F ω' σ' u s = i₀ F ω' σ' s := by unfold near; omega
      have c1 : F.Col (i₀ F ω' σ' s) := L.1.1.2.1
      have fy : F.Feas s (i₀ F ω' σ' s - 1) := mu.1.later (by omega) ⟨by have := mu.1.2.1.1; omega, by have := c1.2; omega⟩
      have fy' : F.Feas s (i₀ F ω' σ' s - 1 + 1) := by rw [sub_add_cancel]; exact L.1.1
      refine ⟨i₀ F ω' σ' s - 1, fy, fy', ?_, Or.inl (by omega)⟩
      have r := f_rises hF h.crossOld hfull mu (show u s ≤ i₀ F ω' σ' s - 1 by omega) (show i₀ F ω' σ' s - 1 ≤ i₀ F ω' σ' s - 1 + 1 by omega) fy'.2.1
      have l := h_le (ω := ω') (σ := σ') hfull fy
      have n : f F ω' σ' s (i₀ F ω' σ' s - 1) ≠ E.h F ω' σ' s := fun q => by have := L.2 (show i₀ F ω' σ' s - 1 ∈ I F ω' σ' s from ⟨fy, q⟩); omega
      have q := L.1.2
      rw [← sub_add_cancel (i₀ F ω' σ' s) 1] at q
      rw [q]; omega
    · have c : i₁ F ω' σ' s < u s := by unfold near at ne; omega
      have e : near F ω' σ' u s = i₁ F ω' σ' s := by unfold near; omega
      have fy : F.Feas s (i₁ F ω' σ' s + 1) := G.1.1.later (by omega) ⟨by have := G.1.1.2.1.1; omega, by have := mu.1.2.1.2; omega⟩
      refine ⟨i₁ F ω' σ' s, G.1.1, fy, ?_, Or.inr e⟩
      have r := f_falls hF h.crossOld hfull mu G.1.1 (show i₁ F ω' σ' s ≤ i₁ F ω' σ' s + 1 by omega) (by omega)
      have l := h_le (ω := ω') (σ := σ') hfull fy
      have n : f F ω' σ' s (i₁ F ω' σ' s + 1) ≠ E.h F ω' σ' s := fun q => by have := G.2 (show i₁ F ω' σ' s + 1 ∈ I F ω' σ' s from ⟨fy, q⟩); omega
      have q := G.1.2
      rw [q]; omega
  obtain ⟨y, f1, f2, d, n⟩ := key
  rw [h.f_eq hfull f1, h.f_eq hfull f2] at d
  rw [← sub_ne_zero, ← mul_sub] at d
  have d := right_ne_zero_of_mul d
  constructor
  · intro j₀ j₁ hj e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [e] at d
    simp only [Set.mem_Icc] at d
    split_ifs at d <;> omega
  · intro e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [e] at d
    simp only [Set.mem_empty_iff_false, ite_false] at d
    split_ifs at d <;> omega

/-- **`lem:eight`**, second claim: "For each of these eight functions `φ` of `s`, the rows with `u'(s) = φ(s)` form an interval on which `φ` is constant." "None of the eight functions increases with
`s`, and `u'` does not decrease." Difference: `c` stands for the four constants `j₀-1, j₀, j₁, j₁+1`. -/
theorem _root_.RangeLIS.PaperText.lem_eight_b (h : Change F τ ω σ ω' σ' κ₀ κ₁) (hF : F.Mono) (hfull : F.Full) (hu : Wit F ω σ u) {φ : ℤ → ℤ}
    (hφ : (∃ c, φ = fun _ => c) ∨ φ = (fun s => κ₀ s - 1) ∨ φ = κ₀ ∨ φ = κ₁ ∨ φ = fun s => κ₁ s + 1) :
    {s | F.Row s ∧ near F ω' σ' u s = φ s}.OrdConnected ∧ ∀ s s', F.Row s → F.Row s' → near F ω' σ' u s = φ s → near F ω' σ' u s' = φ s' → φ s = φ s' := by
  have an : ∀ s s', F.Row s → F.Row s' → s ≤ s' → φ s' ≤ φ s := by
    intro s s' r r' l
    have := h.anti r r' l
    rcases hφ with ⟨c, rfl⟩ | rfl | rfl | rfl | rfl <;> beta_reduce <;> omega
  have w := near_wit h hF hfull hu
  have key : ∀ s s', F.Row s → F.Row s' → s ≤ s' → near F ω' σ' u s = φ s → near F ω' σ' u s' = φ s' → φ s = φ s' := by
    intro s s' hs hs' l e e'
    have := w.mono s s' hs hs' l
    have := an s s' hs hs' l
    omega
  refine ⟨⟨?_⟩, fun s s' hs hs' e e' => ?_⟩
  · rintro s₁ ⟨r1, e1⟩ s₂ ⟨r2, e2⟩ s ⟨l1, l2⟩
    have hs : F.Row s := ⟨r1.1.trans l1, l2.trans r2.2⟩
    have := key s₁ s₂ r1 r2 (l1.trans l2) e1 e2
    have := w.mono s₁ s r1 hs l1
    have := w.mono s s₂ hs r2 l2
    have := an s₁ s r1 hs l1
    have := an s s₂ hs r2 l2
    exact ⟨hs, by omega⟩
  · rcases le_total s s' with l | l
    · exact key s s' hs hs' l e e'
    · exact (key s' s hs' hs l e' e).symm

end E
end RangeLIS.PaperText
