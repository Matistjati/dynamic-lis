import RangeLIS.Short.ShortFrameRun
import RangeLIS.Curve.DoorSizeWhole

/-!
# Short proof, the frame, part 4: the size of the stored numbers, on every tape

**Paper:** `sec:limits`: "all numbers that we store are slots, heights, dates, scores, weights … polynomial in `n`."

**`frame_poly`**: `curve_frame_poly` of the finished proof for `frameService`: the first state has less credit, and the bounds only ask for `≤`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.BelowHalf (Policy arrayRun)
open RangeLIS.Curve
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Top

theorem frame_poly (A : Maker) (B : ℕ) (cap : Caps) {k : ℕ} (L : List ℤ) (hL : 0 < L.length) (hC : capsN ((L.length + 2) ^ k) cap) (w : List Bool) {π : Policy} (hπ : π.Valid L.length) (t : ℕ) :
    let r := (frameService A B cap).reach π t ((frameService A B cap).start w L).val []
    let M := (L.length + t + 2) ^ (k + 9); stateN (M : ℤ) M M M r.1 := by
  intro r M
  have sized : stateN (128 * ((L.length : ℤ) + 2)) ((L.length + 2) ^ k) (t * (4 * L.length)) (cap.V + t * cap.U) r.1 := by
    obtain ⟨sd, hs, h1, h2⟩ := start_whole A B cap w L hL
    have first : Whole cap sd L 0 cap.V ((frameService A B cap).start w L).val := ⟨h1, h2.seed, h2.caps, h2.mirror, h2.date, h2.age, h2.used, Nat.zero_le _⟩
    have := reach_whole (B := B) hπ t [] rfl first
    rw [Nat.zero_add] at this
    have e : r = _ := frame_reach (A := A) (B := B) (cap := cap) π t ((frameService A B cap).start w L).val []
    rw [e]
    have l := BelowHalf.length_arrayRun L ((curveService A B cap).reach π t ((frameService A B cap).start w L).val []).2
    have := list_of (by rw [l]; exact hL) hC (by rw [l]; exact hs) this
    rw [l] at this
    exact this
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := sized
  have m2 : (L.length + 2) ^ k ≤ (L.length + t + 2) ^ k := Nat.pow_le_pow_left (by omega) k
  have p1 : 1 ≤ (L.length + t + 2) ^ k := Nat.one_le_pow _ _ (by omega)
  have p8 : 2 ^ 8 ≤ (L.length + t + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  have e : M = (L.length + t + 2) ^ k * ((L.length + t + 2) ^ 8 * (L.length + t + 2)) := by show _ ^ (k + 9) = _; ring
  have big : ∀ x, x ≤ (L.length + t + 2) ^ k * (2 ^ 8 * (L.length + t + 2)) → x ≤ M := fun x hx => by
    rw [e]; exact hx.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p8))
  have bZ : 128 * (L.length + 2) ≤ M := big _ (by nlinarith)
  have bC : (L.length + 2) ^ k ≤ M := big _ (by nlinarith)
  have bD : t * (4 * L.length) ≤ M := by
    have q : t * (4 * L.length) ≤ (L.length + t + 2) ^ 2 := by
      zify; nlinarith [sq_nonneg ((L.length : ℤ) - t)]
    exact q.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have bP : cap.V + t * cap.U ≤ M := by
    have u := hC.2.1; have v := hC.2.2.1
    refine big _ ?_
    calc cap.V + t * cap.U ≤ (L.length + t + 2) ^ k + t * (L.length + t + 2) ^ k := Nat.add_le_add (v.trans m2) (Nat.mul_le_mul_left _ (u.trans m2))
      _ = (L.length + t + 2) ^ k * (1 + t) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have bZ' : 128 * ((L.length : ℤ) + 2) ≤ (M : ℤ) := by exact_mod_cast bZ
  generalize r.1 = σ at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  exact ⟨file_mono bZ' h1, ⟨h2.1.trans bZ', h2.2.1.trans bZ', fun x hx => (h2.2.2 x hx).trans bZ'⟩, ⟨h3.1.trans bC, h3.2.1.trans bC, h3.2.2.1.trans bC, h3.2.2.2.trans bC⟩,
    fun p hp => (h4 p hp).trans bZ', h5.trans bD, h6.trans bC, h7.trans bC, h8.trans bP⟩

end RangeLIS.Short
