import RangeLIS.Curve.DoorHigh
import RangeLIS.Curve.DoorTurn

/-!
# The small tool: the contract of one high cell

**Paper:** `lem:query`, `lem:assignments`.

* **`high_term`**: all fields of `HighTerm` (B2, B3, B5, D4, T2, T3) for one small high cell, from the fields in `DoorHigh.lean`, `DoorTurn.lean`; (23), "`r ≲ 1 + m / S`", is `High.Good.thin`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (band)
open RangeLIS.BelowHalf.Piece (Keep)
open RangeLIS.PaperText.Below (bits)
open Ind (Truth Meaning HighTerm)
open Ind.Comp (adoptAt depthOf)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS : Price} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ v : ℕ}
  {W : Truth} {I : Ind.Place} {M : Meaning} {g : Gen} {D k κ₁ K' : ℕ} {shut : Bool} {e : Item} {x : SmallHigh σs σl} {date : ℕ → ℕ} {ver : ℕ → List (LayVer σl)} {C : Curve.Term} {N : Ind.Num}

/-- The prices of one high cell. -/
structure HighCheap (K' : ℕ) (q : Site) (PL PS : Price) (κ₁ : ℕ) : Prop where
  stand : q.unit (standPrice PL (parts PL PS).hi).1 1 ≤ K'
  hi : (parts PL PS).hi.unit q.n 0 ≤ K'
  pen : q.pen ≤ K'
  grab : Log.price₂.1.unit q.n 0 + 2 * q.ws.length + 2 ≤ K'
  leg : PL.unit q.n 0 + 1 ≤ K'
  shut : κ₁ ≤ K'
  two : 2 ≤ K'

theorem high_term (hK : Quick K V PL PS) (H : Host W I M g D v shut q Z act s₀) (h : HighNow K V ((parts PL PS).hi.unit q.n 0) q Z act s₀ v W.es.length e x k date ver) (hC : C.dom = boxOf e.term)
    (hs : shut = true → Shuts q x.c (Z v) κ₁ x.last) (hS : q.S = N.S) (h0 : M.PC C = 0 ∧ M.AC C = 0) (P : HighCheap K' q PL PS κ₁) :
    HighTerm N K' W I M (depthOf (kitOf K x W) I W.es.length) (kitOf K x W) D g C where
  stand := ⟨1, by rw [h0.1]; exact high_stand hK H h hC P.stand P.two⟩
  few := by
    refine ⟨⟨?_, ?_⟩, fun γ L hL => ?_⟩
    · change (x.c.stands K x.q).length = _
      rw [High.stands, List.length_mapIdx, h.cell.count, H.site.2.2.1]
    · rw [← H.site.2.2.1]; exact (by omega : q.ws.length ≤ _).trans P.grab
    · obtain ⟨l, hγ, rfl⟩ := stand_mem h hL
      have := (h.cell.lays l (List.mem_of_getElem? hγ)).some
      refine ⟨?_, rfl⟩
      change (0 : ℤ) ≤ l.last
      unfold Lay.last; omega
  thin := fun L hL => by
    refine ⟨fun a => absurd H.small a, ?_⟩
    obtain ⟨γ, hy⟩ := List.getElem?_of_mem hL
    obtain ⟨l, hγ, rfl⟩ := stand_mem h hy
    have a := (high_good hK H.given h.mem h.kind h.term h.cell le_rfl).thin l (List.mem_of_getElem? hγ)
    have b := (h.cell.lays l (List.mem_of_getElem? hγ)).some
    have c : (((x.c.stand K q γ l).p₁ + 1 - (x.c.stand K q γ l).p₀).toNat) = l.ps.size := by
      change (l.last + 1 - 0).toNat = _
      unfold Lay.last; omega
    rw [c, ← hS]
    exact a.trans (Nat.mul_le_mul P.stand (H.recs.trans (Nat.le_add_left _ _)))
  apart := by
    rw [hC]
    exact ((term_in H.given h.mem).cross (by rw [h.kind]; decide)).le
  geo := high_geo H h hC P.pen (by have := P.two; omega)
  turned := high_turned H h hC P.two
  quiet := high_quiet H h hC
  stay := high_stay H h hC hs P.hi P.shut
  grab := by rw [h0.2]; exact high_grab hK H h hC P.grab P.leg

end RangeLIS.Curve.Little
