import RangeLIS.PaperText.VHighGood
import RangeLIS.PaperText.PGood
import RangeLIS.PaperText.LFinal
import RangeLIS.PaperText.QParts

/-!
# The high rectangles with free sizes, all programs from the text

`highText`: the program `highV` with `smallT = pieceT innerT`, the small piece of `lem:piece`, and `pickT`, the selector for one rectangle and one layer (`PDefs.lean`).  **`highText_good`**: its contract in the form that the assembly needs (`KindGood`).  Nothing generic is left open: for every number of operations `n^a` and every error `n^(-c)` there are `K`, `e`,
and then the contract holds for every run, every `n` and every `S` with `n^(3/7) ≤ S ≤ n`.  The program depends on neither `a` nor `c`.
-/

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.PaperText.Below.All
open RangeLIS.BelowHalf (Kind)
open RangeLIS.BelowHalf.Frame (lg_gridN unit_grid)
open RangeLIS.BelowHalf.Piece (PieceOps PieceInv PieceGood)
open RangeLIS.BelowHalf.Frame (TermOps unit)
open RangeLIS.BelowHalf.Odds (gridN)
open DynLIS.CubeOuter (Price)

variable {ι γ τ ν ζ : Type} {O : PieceOps ι γ τ ν} {P : PickOps (Array (TPivot Twin)) ζ} {R : Price}

/-- One constant and one power for all prices of a high rectangle. -/
theorem roomV_unit (Pr R : Price) (a c : ℕ) : ∃ K e : ℕ, ∀ C : Run a c, RoomV Pr R C (unit K e C.n) := by
  obtain ⟨K, e, hK⟩ := kit_unit Pr a c
  refine ⟨100 * K + 3 * (R.c * 9 ^ R.e) * K + K, e + R.e + 2, fun C => ?_⟩
  obtain ⟨k1, k2⟩ := hK C.toCtx
  have L := BelowHalf.Account.two_le_lg C.n
  have g := lg_gridN C.n
  have u := unit_grid R C.n (readV Pr C)
  change kitPrice Pr (gridN C.n) C.ws.length ≤ _ at k1
  have hr : readV Pr C = kitPrice Pr (gridN C.n) C.ws.length + 1 := rfl
  have hp : pickV Pr R C = R.unit (gridN C.n) (readV Pr C) := rfl
  rw [← hp, hr] at u
  suffices h : kitPrice Pr (gridN C.n) C.ws.length * (DynLIS.CubeOuter.lg (gridN C.n) + 2) ^ 2 ≤ unit (100 * K + 3 * (R.c * 9 ^ R.e) * K + K) (e + R.e + 2) C.n ∧
      pickV Pr R C ≤ unit (100 * K + 3 * (R.c * 9 ^ R.e) * K + K) (e + R.e + 2) C.n ∧ C.ws.length + 1 ≤ unit (100 * K + 3 * (R.c * 9 ^ R.e) * K + K) (e + R.e + 2) C.n from ⟨h.1, h.2.1, h.2.2⟩
  clear hp hr hK
  generalize pickV Pr R C = U at *
  generalize R.c * 9 ^ R.e = r at *
  generalize DynLIS.CubeOuter.lg (gridN C.n) = l at *
  unfold unit at *
  generalize RangeLIS.PivotAlg.lg C.n = m at *
  have p0 : 1 ≤ m ^ R.e := Nat.one_le_pow _ _ (by omega)
  have p2 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ (by omega)
  have ex : m ^ (e + R.e + 2) = m ^ e * m ^ R.e * m ^ 2 := by ring
  have a1 : K * m ^ e * m ^ 2 ≤ K * m ^ (e + R.e + 2) := by
    rw [ex]
    calc K * m ^ e * m ^ 2 = K * (m ^ e * 1 * m ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p0))
  have a2 : K * m ^ e * m ^ R.e ≤ K * m ^ (e + R.e + 2) := by
    rw [ex]
    calc K * m ^ e * m ^ R.e = K * (m ^ e * m ^ R.e * 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ p2)
  have a3 : K * m ^ e ≤ K * m ^ (e + R.e + 2) := (Nat.le_mul_of_pos_right _ p2).trans a1
  have tot : (100 * K + 3 * r * K + K) * m ^ (e + R.e + 2) = 100 * (K * m ^ (e + R.e + 2)) + 3 * r * (K * m ^ (e + R.e + 2)) + K * m ^ (e + R.e + 2) := by ring
  rw [tot]
  refine ⟨?_, ?_, by omega⟩
  · have b1 : (l + 2) ^ 2 ≤ 100 * m ^ 2 := by
      calc (l + 2) ^ 2 ≤ (10 * m) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = _ := by ring
    have b2 := Nat.mul_le_mul k1 b1
    have b3 : K * m ^ e * (100 * m ^ 2) = 100 * (K * m ^ e * m ^ 2) := by ring
    omega
  · have b1 : kitPrice Pr (gridN C.n) C.ws.length + 1 + 1 ≤ 3 * (K * m ^ e) := by omega
    have b2 := u.trans (Nat.mul_le_mul_left _ b1)
    have b3 : r * m ^ R.e * (3 * (K * m ^ e)) = 3 * r * (K * m ^ e * m ^ R.e) := by ring
    have b4 := Nat.mul_le_mul_left (3 * r) a2
    omega

/-- **The high part for any good small piece and any selector.** -/
theorem high_part (hO : ∃ (V : PieceInv ι γ τ ν) (Pr : Price), PieceGood O V Pr) (hP : ∃ inv, LayerPick P inv R) : KindGood (highV O P) .high := fun a c => by
  obtain ⟨V, Pr, hV⟩ := hO
  obtain ⟨inv, hI⟩ := hP
  obtain ⟨K, e, hK⟩ := roomV_unit Pr R a c
  exact ⟨HighV O V Pr R inv, _, _, highV_good hV hI hK⟩

/-- **A high rectangle of the outer partition, all programs from the text.** -/
def highText : TermOps := highV smallT pickT

theorem highText_good : KindGood highText .high := high_part smallT_good (pickT_good.2 _)

end RangeLIS.PaperText.Below.Trade
