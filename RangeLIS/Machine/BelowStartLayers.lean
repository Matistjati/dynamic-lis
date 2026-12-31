import RangeLIS.Machine.BelowStartStores
import RangeLIS.Machine.BelowStartTree

/-!
# Start of the n^(4/9) structure: the layers of a term

`layers_safe`: the condition of `layersS` (`CertDefs.lean`: the ranks of the points of a term, and for each random word the points of one rank) for any points, if the square of their number fits, the heights fit, and **every random word fits**.
The last is needed: the rank is `1 + w % ℓ` for the greatest rank `ℓ`, and `w % 0 = w` when the term has no points.
`layers_count`: how many lists there are, and how large `ℓ` is.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowStart

open RangeLIS.BelowHalf Steps SqrtAlg WaveLIS BlocksSafe
open DynLIS.CubeOuter DynLIS.CubeOuter.O2

variable {σ : Setting} {m : ℕ}

theorem ranks_safe {N : ℕ} (h : 4 * N + 4 ≤ 2 ^ (σ.L - 1)) {t : Ordnode ℤ} {ps : List Point} (ht : t.Valid) (hN : t.size + ps.length ≤ N) (hv : ∀ p ∈ ps, σ.fits (p.2 - 1) = true) :
    C.DynLIS.CubeOuter.O2.ranks.Safe σ t ps := by
  refine ⟨fun t ps => t.Valid ∧ t.size + ps.length ≤ N ∧ ∀ p ∈ ps, σ.fits (p.2 - 1) = true, ⟨ht, hN, hv⟩, ?_⟩
  rintro t ps ⟨ht, hN, hv⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals rintro p ps rfl
  all_goals rw [List.length_cons] at hN
  · exact hv p List.mem_cons_self
  · exact TreeSafe.rankS_safe h _ ht.sz (by omega)
  · exact push_safe h _ ht (by omega)
  · rintro _ rfl
    obtain ⟨h1, h2⟩ := push_low (z := p.2) ht
    exact ⟨h1, by omega, fun q hq => hv q (List.mem_cons_of_mem _ hq)⟩
  · rintro _ rfl
    have := TreeSafe.rankS_le (p.2 - 1) ht.sz
    exact TreeSafe.fit h _ (by omega)

theorem ranks_le : ∀ (ps : List Point) (t : Ordnode ℤ), t.Valid → ∀ q ∈ (ranks t ps).val, q.2 ≤ t.size + ps.length
  | [], _, _, q, hq => by simp [ranks] at hq
  | p :: ps, t, ht, q, hq => by
    simp only [ranks, val_bind, val_pure, List.mem_cons] at hq
    rcases hq with rfl | hq
    · have := TreeSafe.rankS_le (p.2 - 1) ht.sz
      simp only [List.length_cons]; omega
    · obtain ⟨h1, h2⟩ := push_low (z := p.2) ht
      have := ranks_le ps _ h1 q hq
      simp only [List.length_cons]; omega

/-- The greatest rank. -/
theorem maxS_low {ps : List Point} : (maxS (ranks .nil ps).val).val ≤ ps.length := by
  rcases (maxS_spec (ranks .nil ps).val).2.1 with h | ⟨q, hq, h⟩
  · omega
  · rw [← h]; simpa using ranks_le ps .nil Ordnode.valid_nil q hq

/-- How many lists there are, and the greatest rank. -/
theorem layers_count (B : ℕ) (ws : List ℕ) (Z : List Point) : (layersS B ws Z).val.2.length = ws.length ∧ (layersS B ws Z).val.1 ≤ Z.length := by
  simp only [layersS, val_bind, val_pure, val_traverseL, List.length_map]
  exact ⟨trivial, maxS_low⟩

/-- **The layers of a term.** -/
theorem layers_safe {B : ℕ} (hB : B ≤ 2 ^ 10) {ws : List ℕ} {Z : List Point} (hw : ∀ w ∈ ws, (w : ℤ) ≤ Far σ) (hl : Z.length ≤ m) (hm : (m : ℤ) ^ 2 ≤ Far σ) (hv : ∀ z ∈ Z, |z.2| ≤ 2 * Far σ) :
    C.RangeLIS.BelowHalf.layersS.Safe σ B ws Z := by
  have hp := far_pos (σ := σ)
  have m1 : (m : ℤ) ≤ Far σ := by nlinarith [Int.natCast_nonneg m]
  have nn : ∀ {a : ℕ}, a ≤ 2 ^ 10 * m + 4 * m + 4 → (a : ℤ) ≤ 2 ^ 60 * Far σ := fun h => by have : ((_ : ℕ) : ℤ) ≤ _ := Int.ofNat_le.2 h; push_cast at this; omega
  refine ⟨len_ok (nn (by omega)), ranks_safe (N := m) (nat_top (nn (by omega))) Ordnode.valid_nil (by simpa using hl) fun z hz => wd_fit (by have := hv z hz; rw [abs_le] at *; omega), ?_⟩
  rintro _ rfl _ rfl _ rfl _ rfl
  refine traverseL_safe σ fun w hw' => ⟨?_, ?_⟩
  · have := hw w hw'
    have := Nat.mod_le w (maxS (ranks .nil Z).val).val
    exact nat_fit (by push_cast; omega)
  · have p := msort_perm byKeyR (lenL Z).val (ranks .nil Z).val
    have lp : (Steps.ofPair (msort byKeyR (lenL Z).val (ranks .nil Z).val)).val.length = Z.length := by rw [val_ofPair, p.length_eq, Piece.ranks_length]
    have fl : ∀ x, ((filterL (fun p : Point × ℕ => decide (p.2 = x)) (Steps.ofPair (msort byKeyR (lenL Z).val (ranks .nil Z).val)).val).val.length) ≤ m := fun x => by
      rw [val_filterL]; exact (List.length_filter_le _ _).trans (by omega)
    refine ⟨filterL_safe σ fun _ _ => trivial, ?_, ?_, ?_, ?_⟩
    · rintro _ rfl; exact len_ok (nn ((fl _).trans (by omega)))
    · rintro _ rfl _ rfl
      rw [val_lenL]
      have a := Nat.mul_le_mul (fl (1 + w % (maxS (ranks .nil Z).val).val)) ((maxS_low (ps := Z)).trans hl)
      refine nat_fit ?_
      have : ((_ : ℕ) : ℤ) ≤ _ := Int.ofNat_le.2 a
      push_cast at this ⊢
      nlinarith
    · rw [val_lenL]
      exact nat_fit (nn ((Nat.mul_le_mul hB hl).trans (by omega)))
    · intros; exact mapL_safe σ fun _ _ => trivial

end RangeLIS.Machine.BelowStart
