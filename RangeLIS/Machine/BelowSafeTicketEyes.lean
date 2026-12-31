import RangeLIS.Machine.BelowAskSpace
import RangeLIS.Machine.BelowStartStores

/-!
# Readings of the indices of a small piece, n^(4/9) structure

A small piece has one short index, or one leg index for each layer, for each of its terms. `Eyes` (`BelowAskSpace.lean`) says that all readings of them are safe, at any arguments, and at most `V`.

* `eyeV H n k`: the bound, for coordinates up to `H`, grid `n` and at most `k` events.
* **`inner_eyes`**: the indices of one term after at most `k` events (`IndexSize`) have `Eyes`. **`views_of`**: so have all indices of a piece (`Aged`), those of the installation and the present ones.
* `eyeV_le`: the bound, when `L` bounds the two numbers of `K9`.

For ANY spot, so for the leaves of the outer partition (`H = leafH n`) and for the pieces of the low and high terms (`H = gridN n`). It is not said that a reading is right.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowTicket

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.Steps BlocksSafe
open Piece (innerK span IndexSize Aged)
open DynLIS.CubeBlock.K9 (cap grown)
open Below.Ask (Doms Eyes Views)

/-- The domains of the operations of the indices, as they stand in the program. -/
abbrev innerD (σ : Setting) : Doms ShortI LegI := ⟨Own.geo0 σ, Own.geo1 σ, Own.geo2 σ, Own.geo3 σ, Own.geo4 σ, Own.geo5 σ, Own.geo6 σ, Own.geo7 σ, Own.geo8 σ⟩

/-- **The bound for one reading.** -/
def eyeV (H n k : ℕ) : ℤ := 40 * (cap (span H n) (2 * H + 1) + 1) ^ 2 * (grown (span H n) (2 * H + 1) k + 1)

variable {σ : Setting} {H n k : ℕ} {V : ℤ} {q : Piece.Spot}

theorem eyeV_le {L : ℤ} (h1 : cap (span H n) (2 * H + 1) ≤ L) (h2 : grown (span H n) (2 * H + 1) k ≤ L) (h3 : 1 ≤ L) : eyeV H n k ≤ 2 ^ 9 * L ^ 3 := by
  have c0 := DynLIS.CubeBlock.K9.cap_pos (P := span H n) (m := 2 * H + 1)
  have g0 := DynLIS.CubeBlock.K9.grown_pos (P := span H n) (m := 2 * H + 1) (k := k)
  unfold eyeV
  generalize cap (span H n) (2 * H + 1) = c at *
  generalize grown (span H n) (2 * H + 1) k = g at *
  calc 40 * (c + 1) ^ 2 * (g + 1) ≤ 40 * (2 * L) ^ 2 * (2 * L) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by omega) (by omega) 2) (by norm_num)) (by omega) (by omega) (by positivity)
    _ = 320 * L ^ 3 := by ring
    _ ≤ 2 ^ 9 * L ^ 3 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

section

variable (R : Room σ (cap (span H n) (2 * H + 1)) (grown (span H n) (2 * H + 1) k)) (hq : DynLIS.CubeBlock.K9.Room (span H n) q.n q.x₀ q.x₁) (hV : eyeV H n k ≤ V)
include R hq

/-- The frame of the indices. -/
theorem setup_ok : σ.fits (q.x₁ - q.x₀) = true ∧ σ.fits ((q.n : ℤ) + 1) = true := by
  have far := far_pos (σ := σ)
  have f := R.lin.1
  have p : 1 ≤ span H n := by unfold span; omega
  have c : span H n ≤ cap (span H n) (2 * H + 1) := by
    have : cap (span H n) (2 * H + 1) = 280 * (2 * (H : ℤ) + 2) * span H n ^ 2 := by unfold DynLIS.CubeBlock.K9.cap; push_cast; ring
    have s : span H n ≤ span H n ^ 2 := le_self_pow₀ p (by norm_num)
    rw [this]; nlinarith
  exact ⟨BelowStart.wd_fit (hq.wide.trans (by omega)), BelowStart.wd_fit (by have := hq.num; rw [abs_le]; omega)⟩

include hV

/-- **All readings of the indices of one term.** -/
theorem inner_eyes {G : Piece.TermGeo ShortI LegI} (hG : IndexSize H n k G) : Eyes σ innerK q (innerD σ) V G := by
  have V0 : 0 ≤ V := le_trans (by unfold eyeV; have := DynLIS.CubeBlock.K9.grown_pos (P := span H n) (m := 2 * H + 1) (k := k); positivity) hV
  have small : (cap (span H n) (2 * H + 1) + 1) ^ 2 * (grown (span H n) (2 * H + 1) k + 1) ≤ V := by
    refine le_trans ?_ hV
    unfold eyeV
    have := DynLIS.CubeBlock.K9.grown_pos (P := span H n) (m := 2 * H + 1) (k := k)
    have : 0 ≤ (cap (span H n) (2 * H + 1) + 1) ^ 2 * (grown (span H n) (2 * H + 1) k + 1) := by positivity
    linarith
  have st := setup_ok R hq
  cases G with
  | short s =>
    refine ⟨fun z x => ?_, fun j z p => ?_, fun j p x _ => ?_, fun z x => (short_near hq hG z x).trans hV, fun j z p => ?_, fun j p x => ?_⟩
    · refine ⟨fun x0 e => ?_, fun x0 e => ?_⟩ <;> cases e
      · exact st
      · exact short_read R hq hG z x
    · exact ⟨fun _ e => (nomatch e), fun _ e => (nomatch e)⟩
    · exact ⟨fun _ e => (nomatch e), fun _ e => (nomatch e)⟩
    · change |(0 : ℤ)| ≤ V; rwa [abs_zero]
    · change |(0 : ℤ)| ≤ V; rwa [abs_zero]
  | high Gs =>
    have leg : ∀ (j : ℕ) s, Gs[j]? = some (some s) → DynLIS.CubeBlock.K9.Leg (span H n) (2 * H + 1) k s := fun j s e => hG j s (by rw [Array.getD_eq_getD_getElem?, e]; rfl)
    refine ⟨fun z x => ?_, fun j z p => ?_, fun j p x hp => ?_, fun z x => ?_, fun j z p => ?_, fun j p x => ?_⟩
    · exact ⟨fun _ e => (nomatch e), fun _ e => (nomatch e)⟩
    · refine ⟨?_, ?_⟩ <;> rintro _ e1 _ e s rfl <;> cases e1
      · exact st
      · exact leg_front (T := q.T) R hq (leg j s e) p.toNat z
    · refine ⟨?_, ?_⟩ <;> rintro _ e1 _ e s rfl <;> cases e1
      · exact st
      · exact leg_back (T := q.T) R hq (leg j s e) (by have := le_abs_self p; have := abs_nonneg p; omega) x
    · change |(0 : ℤ)| ≤ V; rwa [abs_zero]
    · unfold Piece.TermGeo.eyeA
      split
      · rename_i s e; exact (leg_near (leg j s e) p.toNat z).1.trans small
      · rw [val_pure, abs_zero]; exact V0
    · unfold Piece.TermGeo.eyeB
      split
      · rename_i s e; exact (leg_near (leg j s e) p.toNat x).2.trans small
      · rw [val_pure, abs_zero]; exact V0

/-- **All readings of a piece**: of the indices of the installation, and of the present ones. -/
theorem views_of {s : Piece.Inst ShortI LegI} {g : Piece.Geo ShortI LegI} (h : Aged H n k s g) : Views σ innerK q (innerD σ) V s g :=
  ⟨fun i B e => inner_eyes R hq hV (h.birth i B e), fun i G e => inner_eyes R hq hV (h.geo i G e)⟩

end

end RangeLIS.Machine.BelowTicket
