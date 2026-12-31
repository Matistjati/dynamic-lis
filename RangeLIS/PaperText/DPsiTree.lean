import RangeLIS.PaperText.DPsi

/-!
# Appendix "The matrix of a strip under one change", *Update*: the numbers `δ_j` and the function `Ψ`
-/

namespace RangeLIS.PaperText.Legs

/-- What the text uses of `E_j(t) = D(k₀,t)-D(k_j,t)`, for the columns `t₀,…,t₁`. -/
structure Loss (E : ℕ → ℕ → ℤ) (q t₀ t₁ : ℕ) : Prop where
  zero : ∀ t, E 0 t = 0
  /-- `E_j ≥ E_{j-1}` -/
  incr : ∀ j < q, ∀ t, t₀ ≤ t → t ≤ t₁ → E j t ≤ E (j + 1) t
  /-- "`E_j-E_i` does not increase with `t` for `i < j`" -/
  anti : ∀ i j, i < j → j ≤ q → ∀ t t', t₀ ≤ t → t ≤ t' → t' ≤ t₁ → E j t' - E i t' ≤ E j t - E i t

variable {E : ℕ → ℕ → ℤ} {q t₀ t₁ : ℕ}

/-- "It is `1` if and only if `E_j(t) > E'_{j-1}(t)`", and this is no from some `t` on: if it holds at `t'`, then at every
`t ≤ t'`. -/
theorem Loss.down (h : Loss E q t₀ t₁) {j : ℕ} (hj : j < q) {t t' : ℕ} (h1 : t₀ ≤ t) (h2 : t ≤ t') (h3 : t' ≤ t₁)
    (hyes : cap (fun j => E j t') j < E (j + 1) t') : cap (fun j => E j t) j < E (j + 1) t := by
  obtain ⟨-, i, hi, e⟩ := cap_min (E := fun j => E j t') (h.zero t') j
  have h4 := (cap_min (E := fun j => E j t) (h.zero t) j).1 i hi
  have h5 := h.anti i (j + 1) (by omega) (by omega) t t' h1 h2 h3
  omega

/-- "So there is a `δ_j` with `E'_j(t)-E'_{j-1}(t) = [t < δ_j]`."  All `δ_j` at once, with values in `[t₀,t₁+1]`. -/
theorem Loss.exists_delta (h : Loss E q t₀ t₁) (ht : t₀ ≤ t₁) : ∃ δ : ℕ → ℕ, ∀ j < q,
    (t₀ ≤ δ (j + 1) ∧ δ (j + 1) ≤ t₁ + 1) ∧ ∀ t, t₀ ≤ t → t ≤ t₁ →
      cap (fun j => E j t) (j + 1) - cap (fun j => E j t) j = if t < δ (j + 1) then 1 else 0 := by
  classical
  have one : ∀ j, ∃ d, j < q → (t₀ ≤ d ∧ d ≤ t₁ + 1) ∧ ∀ t, t₀ ≤ t → t ≤ t₁ →
      (cap (fun j => E j t) j < E (j + 1) t ↔ t < d) := by
    intro j
    have hex : ∃ d, t₀ ≤ d ∧ (d = t₁ + 1 ∨ ¬ cap (fun j => E j d) j < E (j + 1) d) := ⟨t₁ + 1, by omega, Or.inl rfl⟩
    have hs := Nat.find_spec hex
    have hm : ∀ m < Nat.find hex, ¬ (t₀ ≤ m ∧ (m = t₁ + 1 ∨ ¬ cap (fun j => E j m) j < E (j + 1) m)) :=
      fun m hm => Nat.find_min hex hm
    have hle : Nat.find hex ≤ t₁ + 1 := Nat.find_min' hex ⟨by omega, Or.inl rfl⟩
    generalize Nat.find hex = d at hs hm hle
    refine ⟨d, fun hj => ⟨⟨hs.1, hle⟩, fun t h1 h2 => ⟨fun hy => ?_, fun hlt => ?_⟩⟩⟩
    · by_contra hge
      rcases hs.2 with e | e
      · omega
      · exact e (h.down hj hs.1 (by omega) h2 hy)
    · by_contra hn; exact hm t hlt ⟨h1, Or.inr hn⟩
  choose f hf using one
  refine ⟨fun j => f (j - 1), fun j hj => ?_⟩
  obtain ⟨a, b⟩ := hf j hj
  beta_reduce
  rw [Nat.add_sub_cancel]
  refine ⟨a, fun t h1 h2 => ?_⟩
  have := cap_diff (E := fun j => E j t) (h.zero t) (h.incr j hj t h1 h2)
  rw [this]
  have := b t h1 h2
  split_ifs <;> omega

/-- "`E'_{j-1}(t) = #{i < j : δ_i > t}`", for every index. -/
theorem cap_eq_count {δ : ℕ → ℕ} {t : ℕ} (h : ∀ j < q, cap (fun j => E j t) (j + 1) - cap (fun j => E j t) j =
    if t < δ (j + 1) then 1 else 0) : ∀ j ≤ q, cap (fun j => E j t) j = cntGt δ j t := by
  intro j
  induction j with
  | zero => intro _; rw [cntGt_zero]; rfl
  | succ j ih =>
    intro hj
    have := h j (by omega); have := ih (by omega)
    rw [cntGt_succ]; omega

/-- `Ψ(s,t) = max_j (#{i ≤ j : λ_i ≤ s} - #{i ≤ j : δ_i > t})`: the value of row `j`. -/
def psiRow (lam δ : ℕ → ℕ) (s t j : ℕ) : ℤ := cnt lam j s - cntGt δ j t

/-- *All columns at once*: "Condition (crossing) holds because a larger `j` gains at least as much when `s` increases." -/
theorem psi_crossing (lam δ : ℕ → ℕ) (t : ℕ) {j j' s s' : ℕ} (hj : j ≤ j') (hs : s ≤ s') :
    psiRow lam δ s' t j + psiRow lam δ s t j' ≤ psiRow lam δ s t j + psiRow lam δ s' t j' := by
  have key : cnt lam j' s - cnt lam j s ≤ cnt lam j' s' - cnt lam j s' := by
    induction j', hj using Nat.le_induction with
    | base => simp
    | succ j' hj ih =>
      rw [cnt_succ, cnt_succ]
      split_ifs <;> omega
  unfold psiRow
  omega

/-- "When `t` increases to `δ_i`, the difference between the rows `i-1` and `i` changes, and this is the only seam": from
column `t-1` to column `t`, the difference of the rows `i-1` and `i` changes if and only if `δ_i = t`. -/
theorem psi_seam (lam δ : ℕ → ℕ) (s : ℕ) {t i : ℕ} (ht : 1 ≤ t) (hi : 1 ≤ i) :
    psiRow lam δ s t i - psiRow lam δ s t (i - 1) ≠ psiRow lam δ s (t - 1) i - psiRow lam δ s (t - 1) (i - 1) ↔
      δ i = t := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  unfold psiRow
  rw [Nat.add_sub_cancel, cnt_succ, cntGt_succ, cntGt_succ]
  split_ifs <;> omega

variable {C D : ℕ → ℕ → ℤ} {s₀ sh k₀ Y : ℕ} {kk lam : ℕ → ℕ}

/-- *Update*, all steps together: for the rows `s₀,…,ŝ` and the columns `t₀,…,t₁` there are numbers `δ_j` such that
`max_{k₀≤k≤Y}(C(s,k)+D(k,t)) = C(s,k₀)+D(k₀,t)+Ψ(s,t)`. -/
theorem update_psi (h : Growth C s₀ sh k₀ Y q kk lam) (hE : Loss (fun j t => D k₀ t - D (kk j) t) q t₀ t₁)
    (htt : t₀ ≤ t₁) (hD : ∀ t, t₀ ≤ t → t ≤ t₁ → ∀ k k', k₀ ≤ k → k ≤ k' → k' ≤ Y → D k' t ≤ D k t) :
    ∃ δ : ℕ → ℕ, (∀ j, 1 ≤ j → j ≤ q → t₀ ≤ δ j ∧ δ j ≤ t₁ + 1) ∧
      ∀ s t, s₀ ≤ s → s ≤ sh → t₀ ≤ t → t ≤ t₁ → ∀ x : ℤ,
        IsMax (Finset.range (q + 1)) (psiRow lam δ s t) x →
          IsMax (Finset.Icc k₀ Y) (fun k => C s k + D k t) (C s k₀ + D k₀ t + x) := by
  obtain ⟨δ, hδ⟩ := hE.exists_delta htt
  refine ⟨δ, fun j h1 h2 => ?_, fun s t h1 h2 h3 h4 x hx => ?_⟩
  · have := (hδ (j - 1) (by omega)).1
    rwa [Nat.sub_add_cancel h1] at this
  · refine eq_psi h h1 h2 (hD t h3 h4) (cap_max (E := fun j => D k₀ t - D (kk j) t) (hE.zero t) (fun j _ => ?_) ?_)
    · rw [cnt_succ]; split_ifs <;> omega
    · have e := cap_eq_count (E := fun j t => D k₀ t - D (kk j) t) (δ := δ) (t := t) (q := q)
        fun j hj => (hδ j hj).2 t h3 h4
      obtain ⟨a, j, hj, b⟩ := hx
      refine ⟨fun i hi => ?_, j, hj, ?_⟩
      · have := a i hi
        rw [Finset.mem_range] at hi
        beta_reduce; rw [e i (by omega)]; exact this
      · rw [Finset.mem_range] at hj
        beta_reduce; rw [e j (by omega)]; exact b

end RangeLIS.PaperText.Legs
