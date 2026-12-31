import RangeLIS.Curve.BSpec
import RangeLIS.PaperText.HOneBuild

/-!
# `Quick` for the programs of paper 2

**Paper:** `lem:pick`.

`Little.Quick K V PL PS` is the hypothesis of B4 and of E2 on the imported programs.  For `innerT` (short transfers and legs of `lem:general`) it holds: the contracts are `innerT_is`, the build of a short transfer in `≲ 1 + m` is `innerT_sharp`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open WaveLIS
open DynLIS.CubeOuter (Price ShortOps)
open DynLIS.CubeBlock (ShortGoodS)
open DynLIS.CubeBlock.K3 (Cheap)
open RangeLIS.BelowHalf (Term)
open RangeLIS.BelowHalf.Piece (Keep Imported winOf winOf_holds)
open RangeLIS.PaperText.Below (innerT innerT_is)
open RangeLIS.PaperText.Below.Trade (innerT_sharp)

/-- A larger price. -/
theorem short_mono {σ : Type} {O : ShortOps σ} {inv : σ → DynLIS.CubeOuter.Win → DirectLIS.Grid → ℕ → Prop} {P P' : Price} {T n : ℕ} {l r : ℤ} (hP : P.unit n 0 ≤ P'.unit n 0)
    (h : ShortGoodS O inv P T n l r) : ShortGoodS O inv P' T n l r := fun hT => by
  obtain ⟨h1, h2, h3⟩ := h hT
  refine ⟨fun s w X age hs i j hij hc => ⟨(h1 s w X age hs i j hij hc).1, (h1 s w X age hs i j hij hc).2.trans hP⟩,
    fun w Y k1 k2 k3 k4 k5 => ⟨(h2 w Y k1 k2 k3 k4 k5).1, (h2 w Y k1 k2 k3 k4 k5).2.trans (Nat.mul_le_mul_right _ hP)⟩, fun s w X age X' z add k1 k2 k3 k4 k5 => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h3 s w X age X' z add k1 k2 k3 k4 k5
  exact ⟨a1, a2, a3, a4.trans (Nat.mul_le_mul_right _ hP), a5.trans (Nat.mul_le_mul_right _ hP)⟩

/-- **The programs of paper 2 are quick.** -/
theorem quick_text : ∃ (V : Keep _ _) (PL PS : Price), Quick innerT V PL PS := by
  obtain ⟨PL, PS, V, H⟩ := innerT_is
  obtain ⟨PB, hB⟩ := innerT_sharp
  obtain ⟨P, hP⟩ : Cheap fun n _ => PS.unit n 0 + PB.unit n 0 := by cheap
  have hP' : ∀ n, PS.unit n 0 + PB.unit n 0 ≤ P.unit n 0 := fun n => hP n 0
  refine ⟨V, PL, P, ⟨H.legs, fun q => short_mono ((Nat.le_add_right _ _).trans (hP' _)) (H.shorts q)⟩, fun q t Y hq hY h1 h2 h3 hn hl => ?_⟩
  have in' : (winOf t 0).pts Y q.a q.b = Y := List.filter_eq_self.2 fun z hz => by
    have m := hY.inside z hz
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, winOf_holds]
    exact ⟨m.1, m.2⟩
  have small : DynLIS.CubeBlock.Small q.n q.a q.b Y := ⟨hq.slab.1, hq.slab.2, fun z hz _ _ => by
    have := (hY.inside z hz).2; have := hq.labels
    constructor <;> omega⟩
  have b := hB q.spot (winOf t 0) Y hY.sorted small rfl (by
    unfold DynLIS.CubeBlock.Low
    change DynLIS.lis (((winOf t 0).pts Y q.a q.b).map Prod.snd) ≤ 800 * (q.S * 2 ^ 0)
    rw [in', pow_zero, mul_one]; exact hl)
  change ((innerT.shorts q.spot).build (winOf t 0) ((winOf t 0).pts Y q.a q.b)).cost ≤ PB.unit q.n 0 * (((winOf t 0).pts Y q.a q.b).length + 1) at b
  rw [in'] at b
  exact b.trans (Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans (hP' _)))

end RangeLIS.Curve.Little
