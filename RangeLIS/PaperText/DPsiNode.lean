import RangeLIS.PaperText.DPsiTree
import RangeLIS.PaperText.DNodeKey
import RangeLIS.PaperText.DLayer
import RangeLIS.PaperText.DSelCorner

/-!
# Appendix "The matrix of a strip under one change", *Update*: the matrices of the children

`C(s,k) = ch_a(Γ(s),(M,k))` and `D(k,t) = ch_b((0,k),Γ'(t))` have the properties of `Growth` and `Loss`.  So
`update_node` holds for the points `P` of a node: this is the correctness of the procedure "Update of a node".
-/

namespace RangeLIS.PaperText

open Legs

variable {M Y : ℕ} {P A : Finset Pair} {Γ Γ' : Staircase M Y} {d : ℤ} {c : Pair}

namespace Legs

/-- One more key gains at most one: `ch(u,(x,k))-ch(u,(x,k-1)) ∈ {0,1}` for `k-1 ≥ u₂`. -/
theorem ch_key_unit (hA : ∀ a ∈ A, ∀ b ∈ A, a.2 = b.2 → a = b) {u : Pair} {x k : ℤ} (h1 : u.1 ≤ x) (h2 : u.2 ≤ k - 1) :
    0 ≤ ch A u (x, k) - ch A u (x, k - 1) ∧ ch A u (x, k) - ch A u (x, k - 1) ≤ 1 := by
  have l1 : u ≤ (x, k) := ⟨h1, by simp only; omega⟩
  have l2 : u ≤ (x, k - 1) := ⟨h1, h2⟩
  refine ⟨by have := ch_mono_end (P := A) l2 (show ((x, k - 1) : Pair) ≤ (x, k) from ⟨le_rfl, by simp⟩); omega, ?_⟩
  unfold ch
  rw [ite_eq_left l1, ite_eq_left l2]
  have : len (A.filter fun c => u ≺ c ∧ c ≤ (x, k)) ≤ len (A.filter fun c => u ≺ c ∧ c ≤ (x, k - 1)) + 1 := by
    by_cases hex : ∃ a ∈ A, a.2 = k
    · obtain ⟨a, ha, hak⟩ := hex
      refine le_trans (len_mono ?_) (len_insert_le _ a)
      intro c hc
      rw [Finset.mem_filter] at hc
      rw [Finset.mem_insert, Finset.mem_filter]
      by_cases hck : c.2 = k
      · exact Or.inl (hA c hc.1 a ha (hck.trans hak.symm))
      · refine Or.inr ⟨hc.1, hc.2.1, hc.2.2.1, ?_⟩
        have := hc.2.2.2; simp only at this ⊢; omega
    · refine le_trans (len_mono fun c hc => ?_) (Nat.le_succ _)
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨hc.1, hc.2.1, hc.2.2.1, ?_⟩
      have := hc.2.2.2
      have : c.2 ≠ k := fun e => hex ⟨c, hc.1, e⟩
      simp only at *; omega
  omega

/-- A later start does not score more. -/
theorem ch_anti_start {u u' v : Pair} (h : u ≤ u') : ch A u' v ≤ ch A u v := by
  by_cases h' : u' ≤ v
  · unfold ch
    rw [ite_eq_left h', ite_eq_left (h.trans h')]
    refine Nat.cast_le.mpr (len_mono fun c hc => ?_)
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, ⟨h.1.trans_lt hc.2.1.1, h.2.trans_lt hc.2.1.2⟩, hc.2.2⟩
  · by_cases h'' : u ≤ v
    · exact (ch_neg_iff.mpr h').le.trans (ch_nonneg h'')
    · rw [ch_of_not_le h', ch_of_not_le h'']
      have := h.1; have := h.2; omega

/-- `C(s,k) = ch_a(Γ(s),(M,k))`, the matrix of the first child. -/
def CC (P : Finset Pair) (Γ : Staircase M Y) (d : ℤ) (s k : ℕ) : ℤ := ch (left P d) (Γ s) ((M : ℤ), (k : ℤ))
/-- `D(k,t) = ch_b((0,k),Γ'(t))`, the matrix of the second child. -/
def DD (P : Finset Pair) (Γ' : Staircase M Y) (d : ℤ) (k t : ℕ) : ℤ := ch (right P d) ((0 : ℤ), (k : ℤ)) (Γ' t)

/-- The numbers `k₁<…<k_q` and `λ₁,…,λ_q` exist, and they have the properties that the text says. -/
theorem exists_growth (hP : PointSet M Y P) {s₀ sh k₀ : ℕ} (hs : s₀ ≤ sh) (hN : sh ≤ M + Y) (hk : k₀ ≤ Y)
    (hkey : (Γ sh).2 ≤ k₀) : ∃ q kk lam, Growth (CC P Γ d) s₀ sh k₀ Y q kk lam := by
  classical
  have hA : PointSet M Y (left P d) := hP.mono (Finset.filter_subset _ _)
  have unit : ∀ s, s₀ ≤ s → s ≤ sh → ∀ k, k₀ < k → k ≤ Y →
      0 ≤ CC P Γ d s k - CC P Γ d s (k - 1) ∧ CC P Γ d s k - CC P Γ d s (k - 1) ≤ 1 := by
    intro s _ h2 k h3 _
    unfold CC
    rw [show (((k - 1 : ℕ) : ℤ)) = (k : ℤ) - 1 by omega]
    have a := (Γ.nw h2 hN).2; have b := (Γ.vert (h2.trans hN)).2.1
    exact ch_key_unit hA.injKey b (by omega)
  have mono : ∀ s s', s₀ ≤ s → s ≤ s' → s' ≤ sh → ∀ k, k₀ < k → k ≤ Y →
      CC P Γ d s k - CC P Γ d s (k - 1) ≤ CC P Γ d s' k - CC P Γ d s' (k - 1) := by
    intro s s' _ h2 h3 k h4 _
    have := ch_monge hA.injPos (p := Γ s) (u := Γ s') (q := ((M : ℤ), ((k - 1 : ℕ) : ℤ))) (v := ((M : ℤ), (k : ℤ)))
      (Γ.nw h2 (h3.trans hN)) ⟨le_rfl, by simp only; omega⟩
    unfold CC; omega
  -- the keys where the last row grows, in order
  let K := (Finset.Icc (k₀ + 1) Y).filter fun k => CC P Γ d sh k - CC P Γ d sh (k - 1) = 1
  have hK : ∀ k, k ∈ K ↔ (k₀ < k ∧ k ≤ Y) ∧ CC P Γ d sh k - CC P Γ d sh (k - 1) = 1 := fun k => by
    simp only [K, Finset.mem_filter, Finset.mem_Icc]; omega
  let f := K.orderEmbOfFin rfl
  have hf : ∀ i, f i ∈ K := fun i => Finset.orderEmbOfFin_mem K rfl i
  have hfs : ∀ k ∈ K, ∃ i, f i = k := fun k hk => by
    have : k ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hk
    exact this
  let kk : ℕ → ℕ := fun j => if h : 1 ≤ j ∧ j ≤ K.card then f ⟨j - 1, by omega⟩ else k₀
  have hkk : ∀ j (h : 1 ≤ j ∧ j ≤ K.card), kk j = f ⟨j - 1, by omega⟩ := fun j h => by simp only [kk, dif_pos h]
  have hmem : ∀ j, 1 ≤ j → j ≤ K.card → kk j ∈ K := fun j h1 h2 => by rw [hkk j ⟨h1, h2⟩]; exact hf _
  -- the first row that grows at `kk j`
  have one : ∀ j, ∃ l, 1 ≤ j → j ≤ K.card → ∀ s, s₀ ≤ s → s ≤ sh →
      (CC P Γ d s (kk j) - CC P Γ d s (kk j - 1) = 1 ↔ l ≤ s) := by
    intro j
    have f1 := first_spec (fun s => CC P Γ d s (kk j) - CC P Γ d s (kk j - 1) = 1) (show s₀ ≤ sh + 1 by omega)
    refine ⟨first (fun s => CC P Γ d s (kk j) - CC P Γ d s (kk j - 1) = 1) s₀ sh, fun h1 h2 s h3 h4 => ?_⟩
    generalize first (fun s => CC P Γ d s (kk j) - CC P Γ d s (kk j - 1) = 1) s₀ sh = l at f1
    obtain ⟨a1, a2, a3, a4⟩ := f1
    have hm := (hK _).mp (hmem j h1 h2)
    constructor
    · intro e; by_contra hlt; exact a3 s h3 (by omega) e
    · intro hle
      have e := a4 (by omega)
      have m := mono l s a1 hle h4 (kk j) hm.1.1 hm.1.2
      have u := unit s h3 h4 (kk j) hm.1.1 hm.1.2
      omega
  choose lam hlam using one
  refine ⟨K.card, kk, lam, unit, mono, by simp [kk], fun j hj => ?_, fun j hj => ?_, fun k h1 h2 h3 => ?_,
    fun j h1 h2 => ((hK _).mp (hmem j h1 h2)).2, hlam⟩
  · rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [show kk 0 = k₀ by simp [kk]]; exact ((hK _).mp (hmem 1 le_rfl (by omega))).1.1
    · rw [hkk j ⟨h0, by omega⟩, hkk (j + 1) ⟨by omega, by omega⟩]
      exact f.strictMono (by simp only [Fin.lt_def]; omega)
  · rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [show kk 0 = k₀ by simp [kk]]; exact hk
    · exact ((hK _).mp (hmem j h0 hj)).1.2
  · obtain ⟨i, hi⟩ := hfs k ((hK k).mpr ⟨⟨h1, h2⟩, h3⟩)
    refine ⟨i + 1, by omega, i.isLt, ?_⟩
    rw [hkk (i + 1) ⟨by omega, i.isLt⟩, ← hi]
    congr 1

end Legs

end RangeLIS.PaperText
