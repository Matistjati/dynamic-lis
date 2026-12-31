import RangeLIS.Curve.CLogs
import RangeLIS.Curve.TMild
import RangeLIS.Curve.APlan

/-!
# Logarithms, and the points of a span as a list

**Paper:** `lem:regions`, `def:group`.

`Lg n = 2 bits n`: every constant is at most a power of it.  `score_list`: the scores of the file inside a span are those of the list of its points.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Logs

open WaveLIS (Point Sorted)
open RangeLIS.PaperText.Below (bits NN tr)
open DynLIS.CubeOuter (lg)

def Lg (n : ℕ) : ℕ := 2 * bits n

theorem seven_le_bits (n : ℕ) : 7 ≤ bits n := by
  have h : 2 ^ 6 < NN n := by unfold NN; omega
  exact (Nat.lt_clog_iff_pow_lt (by norm_num)).2 h

theorem eight_le (n : ℕ) : 8 ≤ Lg n := by have := seven_le_bits n; unfold Lg; omega

theorem const_le (n j : ℕ) : 8 ^ j ≤ Lg n ^ j := Nat.pow_le_pow_left (eight_le n) j

theorem lg_le (n : ℕ) : lg n ≤ Lg n := (lg_le_bits n).trans (by unfold Lg; omega)

theorem lg_two (n : ℕ) : lg (2 * n) + 1 ≤ Lg n := by
  have h1 : lg (2 * n) ≤ lg n + 1 := by
    unfold lg
    have : Nat.log 2 (2 * n + 2) ≤ Nat.log 2 ((n + 2) * 2) := Nat.log_mono_right (by omega)
    rw [Nat.log_mul_base (by norm_num) (by omega)] at this
    omega
  have h2 := lg_le_bits n
  have := seven_le_bits n
  unfold Lg; omega

theorem lt_two_pow (n : ℕ) : 64 * (n + 2) ≤ 2 ^ bits n := RangeLIS.PaperText.Below.two_pow_bits n

theorem bins_le (n : ℕ) : 256 * bits n ^ 6 ≤ Lg n ^ 7 := by
  have e : Lg n ^ 6 = 64 * bits n ^ 6 := by unfold Lg; ring
  have := Nat.mul_le_mul_left (Lg n ^ 6) (eight_le n)
  rw [show Lg n ^ 7 = Lg n ^ 6 * Lg n from pow_succ _ _]; omega

theorem Big.fit {B b : ℕ} {p : Par} {st : Stage} {κ₀ K K' : ℕ} (h : Big B b p st κ₀ K K') : Lg p.n ^ b ≤ K' ∧ Lg p.n ^ b ≤ K ∧ Lg p.n ^ b * K ^ b ≤ K' := by
  have h1 : Lg p.n ^ b ≤ K := h.read.1.trans h.read.2
  have h0 : 1 ≤ Lg p.n ^ b := Nat.one_le_pow _ _ (by have := eight_le p.n; omega)
  exact ⟨(Nat.le_mul_of_pos_right _ (Nat.pow_pos (h0.trans h1))).trans h.up, h1, h.up⟩

/-! ### The points of a span -/

theorem sorted_ext {Z Z' : List Point} (h : Sorted Z) (h' : Sorted Z') (e : ∀ c, c ∈ Z ↔ c ∈ Z') : Z = Z' := by
  have nd : ∀ {Z : List Point}, Sorted Z → Z.Nodup := fun {Z} h => h.imp fun {a b} (q : a.1 < b.1) e => by rw [e] at q; exact lt_irrefl _ q
  exact ((List.perm_ext_iff_of_nodup (nd h) (nd h')).2 e).eq_of_pairwise (fun a b _ _ (q : a.1 < b.1) (q' : b.1 < a.1) => absurd q (not_lt.2 q'.le)) h h'

variable {W : Truth} {I : Place} {B : ℕ}

theorem mem_pop {u : ℕ} {c : RangeLIS.PaperText.Below.Pt} : c ∈ I.pop W u ↔ c ∈ I.file W u ∧ (I.a < c.1 ∧ c.1 ≤ I.b) ∧ I.d < c.2 ∧ c.2 ≤ I.e := Finset.mem_filter

theorem mem_sub {b : Box} {u v : ℕ} (h : I.d ≤ b.r₁ ∧ b.c₂ ≤ I.e) {c : RangeLIS.PaperText.Below.Pt} : c ∈ (I.sub b u).pop W v ↔ c ∈ I.pop W v ∧ b.Sees c.2 := by
  rw [mem_pop, mem_pop]
  show _ ∈ I.file W v ∧ (I.a < c.1 ∧ c.1 ≤ I.b) ∧ b.r₁ < c.2 ∧ c.2 ≤ b.c₂ ↔ _
  unfold Box.Sees
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, b, by omega, by omega⟩, c, d⟩
  · rintro ⟨⟨a, b, _, _⟩, c, d⟩; exact ⟨a, b, c, d⟩

theorem file_one (hW : W.Ok B) (u : ℕ) : RangeLIS.PaperText.Below.OneEach (I.file W u) := by
  rcases le_total u W.es.length with h | h
  · exact (RangeLIS.PaperText.Below.ptsAt_run hW.run hW.one I.g (le_refl u)).1
  · exact (RangeLIS.PaperText.Below.ptsAt_run hW.run hW.one I.g (le_refl u)).1

/-- **The scores of a list of points** are those of the file in its span. -/
theorem score_list (hW : W.Ok B) {u : ℕ} {Z : List Point} {b : Box} (hZ : Sorted Z) (hm : ∀ c, c ∈ Z ↔ c ∈ (I.sub b u).pop W u) {x j : ℤ} (h1 : b.r₁ ≤ x) (h2 : j ≤ b.c₂) :
    WaveLIS.score Z (I.a, x) (I.b, j) = I.score W u x j := by
  open RangeLIS.PaperText.Below in
  have inj : SlotInj ((I.sub b u).pop W u) := by
    intro c hc d hd e
    exact file_one hW u c (Finset.mem_filter.1 hc).1 d (Finset.mem_filter.1 hd).1 (Or.inl e)
  have e : Z = pl ((I.sub b u).pop W u) := sorted_ext hZ (pl_sorted inj) fun c => (hm c).trans mem_pl.symm
  rw [e, ← ch_eq_score inj]
  show ((ch _ _ _ : ℕ) : ℤ) = ((ch _ _ _ : ℕ) : ℤ)
  congr 1
  unfold RangeLIS.PaperText.Below.ch RangeLIS.PaperText.Below.btw
  congr 1
  ext c
  rw [Finset.mem_filter, Finset.mem_filter, mem_pop]
  show (c ∈ I.file W u ∧ (I.a < c.1 ∧ c.1 ≤ I.b) ∧ b.r₁ < c.2 ∧ c.2 ≤ b.c₂) ∧ (I.a < c.1 ∧ x < c.2) ∧ (c.1 ≤ I.b ∧ c.2 ≤ j) ↔ c ∈ I.file W u ∧ (I.a < c.1 ∧ x < c.2) ∧ (c.1 ≤ I.b ∧ c.2 ≤ j)
  constructor
  · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
  · rintro ⟨a, ⟨b, c⟩, d, e⟩; exact ⟨⟨a, ⟨b, d⟩, by omega, by omega⟩, ⟨b, c⟩, d, e⟩

end RangeLIS.Curve.Ind.Logs
