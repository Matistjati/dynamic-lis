import RangeLIS.Machine.BelowPlace
import RangeLIS.Machine.BelowAskSpace
import RangeLIS.Machine.BelowStartStores

/-!
# A query of the n^(4/9) structure fits into words (2): the vectors at the cuts

`kit_rd`, `kit_fix`: a vector (`Route.Root`) is a snapshot of `CubeBlock` with a list of later changes of intervals by one. Reading and changing are safe after at most `4 E + highN n` changes, at every place and for every wave whose
ends are at most `2 Far σ`. An assignment uses the same two.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Below.Ask

open RangeLIS RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.BelowHalf.Route
open BlocksSafe (Far Top far_top far_pos fit_far)
open BelowSafe (Place Lam)
open BelowStart (vec_get vec_add)
open Odds (gridN)

variable {σ : Setting} {env : Env} {k : ℕ}

/-- What the stores need of a vector. -/
theorem root_room (H : Place σ env) (hk : k ≤ 4 * env.E + highN env.n) {r : Root} (h : VecK env.n k r) :
    (∀ x : ℤ, |x| ≤ 2 * Far σ → C.DynLIS.CubeBlock.K4.read.Safe σ r.snap r.i (r.x, x)) ∧ BelowStart.Wd σ r.v.lo ∧ BelowStart.Wd σ (r.v.hi + 1) ∧ 2 ^ 50 * ((highN env.n : ℤ) + k) ≤ Far σ := by
  have p := far_pos (σ := σ)
  obtain ⟨l, l1⟩ := H.lin
  have b := H.words.big
  have w := Words.root_of b hk h
  have c := b.cell
  have co := Words.coord_ge env.n
  have ro := readN_pos env.n
  unfold Piece.cap Sel.Seed.bound at c
  have e : ((4 * env.E + highN env.n : ℕ) : ℤ) = 4 * env.E + highN env.n := by push_cast; ring
  have k' : (k : ℤ) ≤ 4 * env.E + highN env.n := by exact_mod_cast hk
  have g : (gridN env.n : ℤ) ≤ Lam env.n := by omega
  have q := h.2.col
  have x := h.2.ends
  have a := abs_le.1 x.1; have b' := abs_le.1 x.2.1
  refine ⟨fun t ht => ?_, by unfold BelowStart.Wd; rw [abs_le]; omega, by unfold BelowStart.Wd; rw [abs_le]; omega, by omega⟩
  have la := BelowSafe.lam_le env.n
  exact (BlocksSafe.snap_read (H.room.mono l1 la (by omega) la) w.1 r.i (v := (r.x, t)) (by dsimp only; omega) (by dsimp only; omega)) trivial trivial

/-- **A vector is read**, at any place up to `2 Far σ`. -/
theorem kit_rd (H : Place σ env) (hk : k ≤ 4 * env.E + highN env.n) {r : Root} (h : VecK env.n k r) {t : ℤ} (ht : |t| ≤ 2 * Far σ) : Own.kitRd σ env r t := by
  obtain ⟨a, b, c, d⟩ := root_room H hk h
  have p := far_pos (σ := σ)
  exact fun _ => vec_get h.1.cold le_rfl (by omega) (fun _ _ => a t ht) b c h.1.2

/-- **A wave changes a vector.** -/
theorem kit_fix (H : Place σ env) (hk : k ≤ 4 * env.E + highN env.n) {r : Root} (h : VecK env.n k r) {e : Wave} (he : |e.hi| ≤ 2 * Far σ) : Own.kitFix σ env r e := by
  obtain ⟨a, b, c, d⟩ := root_room H hk h
  have p := far_pos (σ := σ)
  have s : |Piece.sign e.up| ≤ 1 := by unfold Piece.sign; split_ifs <;> simp
  exact fun _ => vec_add h.1.cold le_rfl (fun _ _ => trivial) (by omega) (by unfold BelowStart.Wd; omega) b c h.1.2

end RangeLIS.Machine.Below.Ask
