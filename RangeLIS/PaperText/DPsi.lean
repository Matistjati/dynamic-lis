import RangeLIS.PaperText.DLayerStep

/-!
# Appendix "The matrix of a strip under one change", *Update*: the maximum over the keys `k ≥ k₀`

This file is about two matrices `C(s,k)` and `D(k,t)` with the four properties that the text uses; `DPsiNode` proves
them for the matrices of the children.  `cnt a j x` is `#{i ≤ j : aᵢ ≤ x}`, for `i` from `1` on.
-/

namespace RangeLIS.PaperText.Legs

/-- `#{1 ≤ i ≤ j : a_i ≤ x}`. -/
def cnt (a : ℕ → ℕ) (j x : ℕ) : ℤ := (((Finset.Icc 1 j).filter fun i => a i ≤ x).card : ℕ)
/-- `#{1 ≤ i ≤ j : δ_i > t}`. -/
def cntGt (δ : ℕ → ℕ) (j t : ℕ) : ℤ := (((Finset.Icc 1 j).filter fun i => t < δ i).card : ℕ)

theorem cnt_zero (a : ℕ → ℕ) (x : ℕ) : cnt a 0 x = 0 := by simp [cnt]
theorem cntGt_zero (a : ℕ → ℕ) (x : ℕ) : cntGt a 0 x = 0 := by simp [cntGt]

theorem card_filter_succ (p : ℕ → Prop) [DecidablePred p] (j : ℕ) :
    ((((Finset.Icc 1 (j + 1)).filter p).card : ℕ) : ℤ) = (((Finset.Icc 1 j).filter p).card : ℕ) + if p (j + 1) then 1 else 0 := by
  have hI : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hI, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]; push_cast; ring
  · simp

theorem cnt_succ (a : ℕ → ℕ) (j x : ℕ) : cnt a (j + 1) x = cnt a j x + if a (j + 1) ≤ x then 1 else 0 :=
  card_filter_succ (fun i => a i ≤ x) j
theorem cntGt_succ (a : ℕ → ℕ) (j x : ℕ) : cntGt a (j + 1) x = cntGt a j x + if x < a (j + 1) then 1 else 0 :=
  card_filter_succ (fun i => x < a i) j

/-! ### Few candidates -/

/-- What the text uses of the matrix `C`, for the rows `s₀,…,ŝ` and the keys `k₀,…,Y`, and the lists `k₁<…<k_q` and
`λ₁,…,λ_q` that are made from it.  (`kk 0 = k₀`.) -/
structure Growth (C : ℕ → ℕ → ℤ) (s₀ sh k₀ Y q : ℕ) (kk lam : ℕ → ℕ) : Prop where
  /-- "`C(s,k)-C(s,k-1) ∈ {0,1}`" -/
  unit : ∀ s, s₀ ≤ s → s ≤ sh → ∀ k, k₀ < k → k ≤ Y → 0 ≤ C s k - C s (k - 1) ∧ C s k - C s (k - 1) ≤ 1
  /-- "does not decrease with `s`" -/
  mono : ∀ s s', s₀ ≤ s → s ≤ s' → s' ≤ sh → ∀ k, k₀ < k → k ≤ Y → C s k - C s (k - 1) ≤ C s' k - C s' (k - 1)
  zero : kk 0 = k₀
  incr : ∀ j < q, kk j < kk (j + 1)
  top : ∀ j ≤ q, kk j ≤ Y
  /-- "Let `k₁ < … < k_q` be the `k > k₀` where `C(ŝ,·)` grows" -/
  list : ∀ k, k₀ < k → k ≤ Y → C sh k - C sh (k - 1) = 1 → ∃ j, 1 ≤ j ∧ j ≤ q ∧ kk j = k
  grows : ∀ j, 1 ≤ j → j ≤ q → C sh (kk j) - C sh (kk j - 1) = 1
  /-- "a first row `λ_j` from which on `C(s,·)` grows at `k_j`" -/
  first : ∀ j, 1 ≤ j → j ≤ q → ∀ s, s₀ ≤ s → s ≤ sh → (C s (kk j) - C s (kk j - 1) = 1 ↔ lam j ≤ s)

variable {C D : ℕ → ℕ → ℤ} {s₀ sh k₀ Y q : ℕ} {kk lam : ℕ → ℕ}

theorem Growth.lt (h : Growth C s₀ sh k₀ Y q kk lam) {i j : ℕ} (hij : i < j) (hj : j ≤ q) : kk i < kk j := by
  induction j, hij using Nat.le_induction with
  | base => exact h.incr i (by omega)
  | succ j hij ih => exact (ih (by omega)).trans (h.incr j (by omega))

theorem Growth.le (h : Growth C s₀ sh k₀ Y q kk lam) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ q) : kk i ≤ kk j := by
  rcases hij.eq_or_lt with rfl | h'
  · exact le_rfl
  · exact (h.lt h' hj).le

/-- "no row grows elsewhere": from `k_j` to before `k_{j+1}` the row `s` is constant. -/
theorem Growth.flat (h : Growth C s₀ sh k₀ Y q kk lam) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ sh) {j : ℕ} (hj : j ≤ q) :
    ∀ k, kk j ≤ k → k ≤ Y → (j < q → k < kk (j + 1)) → C s k = C s (kk j) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _ _; rfl
  | succ k hk ih =>
    intro hY hlt
    rw [← ih (by omega) fun hq => by have := hlt hq; omega]
    have hk0 : k₀ < k + 1 := by have := h.le (Nat.zero_le j) hj; rw [h.zero] at this; omega
    have u1 := h.unit s h1 h2 (k + 1) hk0 hY
    have u2 := h.unit sh (h1.trans h2) le_rfl (k + 1) hk0 hY
    have m := h.mono s sh h1 h2 le_rfl (k + 1) hk0 hY
    rw [Nat.add_sub_cancel] at u1 u2 m
    have hne : C sh (k + 1) - C sh k ≠ 1 := by
      intro e
      obtain ⟨i, i1, i2, e'⟩ := h.list (k + 1) hk0 hY (by rw [Nat.add_sub_cancel]; exact e)
      rcases Nat.lt_or_ge j i with hl | hl
      · have := h.le (show j + 1 ≤ i by omega) i2
        have := hlt (by omega); omega
      · have := h.le hl hj; omega
    omega

/-- `C(s,k_j) = C(s,k₀) + #{i ≤ j : λ_i ≤ s}`. -/
theorem Growth.count (h : Growth C s₀ sh k₀ Y q kk lam) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ sh) :
    ∀ j ≤ q, C s (kk j) = C s k₀ + cnt lam j s := by
  intro j
  induction j with
  | zero => intro _; rw [h.zero, cnt_zero, add_zero]
  | succ j ih =>
    intro hj
    have ih := ih (by omega)
    have hlt := h.incr j (by omega)
    have hk0 : k₀ < kk (j + 1) := by have := h.lt (Nat.succ_pos j) hj; rwa [h.zero] at this
    have hY := h.top (j + 1) hj
    have f := h.flat h1 h2 (j := j) (by omega) (kk (j + 1) - 1) (by omega) (by omega) (fun _ => by omega)
    have g := h.first (j + 1) (by omega) hj s h1 h2
    have u := h.unit s h1 h2 (kk (j + 1)) hk0 hY
    rw [cnt_succ]
    split_ifs with hl
    · have := g.mpr hl; omega
    · have : C s (kk (j + 1)) - C s (kk (j + 1) - 1) ≠ 1 := fun e => hl (g.mp e)
      omega

/-- "Then `q ≤ Λ`": the last row grows `q` times, from a value `≥ 0` to one `≤ Λ`. -/
theorem Growth.few (h : Growth C s₀ sh k₀ Y q kk lam) (hs : s₀ ≤ sh) {Λ : ℕ} (h0 : 0 ≤ C sh k₀)
    (hΛ : ∀ k ≤ Y, C sh k ≤ Λ) : q ≤ Λ := by
  have e := h.count hs le_rfl q le_rfl
  have h1 : cnt lam q sh = q := by
    unfold cnt
    rw [Finset.filter_true_of_mem, Nat.card_Icc]
    · simp
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact (h.first j hj.1 hj.2 sh hs le_rfl).mp (h.grows j hj.1 hj.2)
  have h2 := hΛ _ (h.top q le_rfl)
  omega

/-- "As `D(k,t)` does not increase with `k`, the maximum is attained at one of `k₀,…,k_q`.  With
`E_j(t) = D(k₀,t)-D(k_j,t)` it is `C(s,k₀)+D(k₀,t)+max_{0≤j≤q}(#{i ≤ j : λ_i ≤ s}-E_j(t))`": equation (psi). -/
theorem eq_psi (h : Growth C s₀ sh k₀ Y q kk lam) {s t : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ sh)
    (hD : ∀ k k', k₀ ≤ k → k ≤ k' → k' ≤ Y → D k' t ≤ D k t) {x : ℤ} :
    IsMax (Finset.range (q + 1)) (fun j => cnt lam j s - (D k₀ t - D (kk j) t)) x →
      IsMax (Finset.Icc k₀ Y) (fun k => C s k + D k t) (C s k₀ + D k₀ t + x) := by
  rintro ⟨hub, j, hj, e⟩
  rw [Finset.mem_range] at hj
  constructor
  · intro k hk
    rw [Finset.mem_Icc] at hk
    -- the last `k_j ≤ k`
    have hj' := Nat.findGreatest_spec (P := fun j => kk j ≤ k) (n := q) (Nat.zero_le q) (by rw [h.zero]; exact hk.1)
    have hle := Nat.findGreatest_le (P := fun j => kk j ≤ k) q
    have hgt : ∀ i, Nat.findGreatest (fun j => kk j ≤ k) q < i → i ≤ q → ¬ kk i ≤ k := fun i a b =>
      Nat.findGreatest_is_greatest (P := fun j => kk j ≤ k) a b
    generalize Nat.findGreatest (fun j => kk j ≤ k) q = i at hj' hle hgt
    have c1 := h.flat h1 h2 hle k hj' hk.2 (fun hq => not_le.mp (hgt (i + 1) (by omega) (by omega)))
    have c2 := h.count h1 h2 i hle
    have c3 := hD (kk i) k (by have := h.le (Nat.zero_le i) hle; rwa [h.zero] at this) hj' hk.2
    have c4 := hub i (Finset.mem_range.mpr (by omega))
    simp only at c4 ⊢
    omega
  · refine ⟨kk j, Finset.mem_Icc.mpr ⟨?_, h.top j (by omega)⟩, ?_⟩
    · have := h.le (Nat.zero_le j) (show j ≤ q by omega); rwa [h.zero] at this
    · have := h.count h1 h2 j (by omega)
      simp only at e ⊢
      omega

/-! ### Losses of at most one -/

/-- `E'₀ = 0` and `E'_j = min(E_j, E'_{j-1}+1)`. -/
def cap (E : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => min (E (j + 1)) (cap E j + 1)

theorem cap_le {E : ℕ → ℤ} (h0 : E 0 = 0) : ∀ j, cap E j ≤ E j
  | 0 => by rw [h0]; exact le_rfl
  | _ + 1 => min_le_left _ _

/-- "If we replace `E_j` by `E'_j` in (psi), the maximum stays the same: where `E'_j ≠ E_j`, we have
`E'_j = E'_{j-1}+1`, and then `j` is not better than `j-1`." -/
theorem cap_max {E N : ℕ → ℤ} (h0 : E 0 = 0) (hN : ∀ j < q, N (j + 1) ≤ N j + 1) {x : ℤ} :
    IsMax (Finset.range (q + 1)) (fun j => N j - cap E j) x → IsMax (Finset.range (q + 1)) (fun j => N j - E j) x := by
  rintro ⟨hub, j, hj, e⟩
  refine ⟨fun i hi => ?_, ?_⟩
  · have := hub i hi; have := cap_le h0 i; simp only at *; omega
  · have key : ∀ j ≤ q, ∃ i ≤ j, N j - cap E j ≤ N i - E i := by
      intro j
      induction j with
      | zero => intro _; exact ⟨0, le_rfl, by rw [h0]; exact le_rfl⟩
      | succ j ih =>
        intro hj
        by_cases he : cap E (j + 1) = E (j + 1)
        · exact ⟨j + 1, le_rfl, by rw [he]⟩
        · obtain ⟨i, hi, h'⟩ := ih (by omega)
          have e1 : cap E (j + 1) = cap E j + 1 := by
            rcases min_choice (E (j + 1)) (cap E j + 1) with h'' | h''
            · exact absurd h'' he
            · exact h''
          have := hN j (by omega)
          exact ⟨i, by omega, by omega⟩
    rw [Finset.mem_range] at hj
    obtain ⟨i, hi, h'⟩ := key j (by omega)
    have h3 := hub i (Finset.mem_range.mpr (by omega))
    have h4 := cap_le h0 i
    exact ⟨i, Finset.mem_range.mpr (by omega), by simp only at *; omega⟩

/-- "Since `E_j ≥ E_{j-1} ≥ E'_{j-1}`, the difference `E'_j-E'_{j-1}` is `0` or `1`.  It is `1` if and only if
`E_j > E'_{j-1}`". -/
theorem cap_diff {E : ℕ → ℤ} (h0 : E 0 = 0) {j : ℕ} (h : E j ≤ E (j + 1)) :
    cap E (j + 1) - cap E j = if cap E j < E (j + 1) then 1 else 0 := by
  have h1 := cap_le h0 j
  rw [cap]
  split_ifs <;> omega

/-- "`E'_{j-1} = min_{i<j}(E_i+j-1-i)`" (here with `j` for `j-1`). -/
theorem cap_min {E : ℕ → ℤ} (h0 : E 0 = 0) : ∀ j, (∀ i ≤ j, cap E j ≤ E i + (j - i)) ∧ ∃ i ≤ j, cap E j = E i + (j - i)
  | 0 => ⟨fun i hi => by obtain rfl : i = 0 := by omega
                         simp [cap, h0], 0, le_rfl, by simp [cap, h0]⟩
  | j + 1 => by
      obtain ⟨h1, i, hi, e⟩ := cap_min h0 j
      refine ⟨fun i' hi' => ?_, ?_⟩
      · rw [cap]
        rcases Nat.lt_or_ge j i' with hl | hl
        · obtain rfl : i' = j + 1 := by omega
          have := min_le_left (E (j + 1)) (cap E j + 1); omega
        · have := h1 i' hl; have := min_le_right (E (j + 1)) (cap E j + 1); push_cast; omega
      · rw [cap]
        rcases min_choice (E (j + 1)) (cap E j + 1) with h' | h'
        · exact ⟨j + 1, le_rfl, by rw [h']; ring⟩
        · exact ⟨i, by omega, by rw [h', e]; push_cast; ring⟩

end RangeLIS.PaperText.Legs
