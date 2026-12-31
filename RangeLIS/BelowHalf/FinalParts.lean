module

public import RangeLIS.BelowHalf.FinalDefs
public import RangeLIS.BelowHalf.FrameMain
public import RangeLIS.BelowHalf.HighTerm
public import RangeLIS.BelowHalf.LeafTermGood
public import RangeLIS.BelowHalf.PieceKit

/-!
# Range LIS with both operations below `√n`: the explicit program satisfies `Parts`

From the contract of the small piece (`PieceGood`) and that of its geometry (`GeoGood`), for the programs `innerK`. `FinalDefs.lean` has the program without these two; here is shown that it is
the one of the parts.

* `exists_tools`: the contracts of the small pieces and the first vectors of the program, with one price.
* **`parts_of`**: the program satisfies `Parts`, all three kinds of terms with one constant and one power, and its service is `rangeLisS`. No structure that packs programs with proofs or prices
  is defined, so everything that `Checks/Charges.lean` reads is a program.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open DynLIS.CubeOuter (Price)
open Piece (innerK pieceOps PieceGood GeoGood)
open Odds (gridN)
open Scale (side)

section

variable {VP : Piece.PieceInv _ _ _ _} {P : Price} (hP : PieceGood (pieceOps innerK) VP P)

include hP in
/-- **What is known about the programs of the low and high terms**: one price for the small pieces and the first vectors. -/
theorem exists_tools (a c : ℕ) : Nonempty (Tools a c gearS) := by
  let p := Route.rootPrice.1
  let B := 32 * (2 * a + c + 12) + 1
  refine ⟨{
    inv := fun C => Route.OfPiece.inv VP Route.rootVecs (Route.Root.Is (gridN C.n)) (gridN C.n) (side C.n ^ 4) C.ws (p.unit (gridN C.n) 0)
    K := toolC p P B
    e := p.e + P.e + 2
    good := fun C => ?_
    begins := fun C => start_mono (Route.snapStart_good _).2 (tool_price p P (words_le C)).2.1
    room := fun C => (tool_price p P (words_le C)).2.2 }⟩
  have e : kitS C.env = Route.OfPiece.kit (pieceOps innerK) Route.rootVecs (gridN C.n) (side C.n ^ 4) C.ws := by unfold kitS; rw [Route.four_eq]; rfl
  have T1 : 1 ≤ side C.n ^ 4 := Nat.one_le_pow _ _ (by have := Scale.two_le_side C.n; omega)
  change (kitS C.env).Good _ _ _ _ _
  rw [e]
  exact (Route.pieceKit _ VP P _ _ hP (gridN C.n) (side C.n ^ 4) _ C.ws (Route.snapStart_good _).1 T1 (scale_le C.pos)).mono (tool_price p P (words_le C)).1

/-- The high terms are `highOps gearS`. First for arbitrary small pieces: `rfl` for `highTerms` itself makes two of the other kernels (`scripts/kernels.sh`) unfold the program. -/
theorem highOps_mk {ρ γ τ ν β : Type} (k : Env → Route.Kit ρ γ τ ν) (s : Env → Route.Start β ρ) : highOps ⟨k, s⟩ = ⟨Route.High ρ γ ν, fun env e => do
    let Ls ← layersS env.B env.ws e.pts
    Route.High.build (k env) (s env) env.R env.P env.X (2 * env.n) e.term.l e.term.w e.pts Ls.2, fun env H z up => H.push (k env) (Route.four env.R) z up, fun env H i j => H.ask (k env) i j⟩ := rfl
theorem highTerms_mk : highTerms = highOps ⟨kitS, startS⟩ := (highOps_mk kitS startS).symm
theorem highTerms_eq : highTerms = highOps gearS := highTerms_mk

theorem TermGood.of_eq {a c : ℕ} {O O' : TermOps} (h : O = O') {I : Ctx a c → ℕ → ℕ → Entry → O.State → ℕ → Prop} {I' : Ctx a c → ℕ → ℕ → Entry → O'.State → ℕ → Prop} (hI : HEq I I') {k : Kind}
    {K e : ℕ} (g : TermGood O I k K e) : TermGood O' I' k K e := by subst h; cases hI; exact g

variable {VG : _ → _ → _ → _ → _ → Prop} {PG : Price} (hG : GeoGood innerK VG PG)

include hP hG in
/-- **The explicit program is made of parts that keep their contracts**, with the sums of the three constants and of the three powers. -/
theorem parts_of (a c : ℕ) : ∃ P : Parts a c, P.epoch = epochS ∧ P.service = rangeLisS P.lim (P.e + 3) a c := by
  obtain ⟨M⟩ := exists_tools hP a c
  let Q : Parts a c := {
    leaf := leafTerms
    low := lowTerms
    high := highTerms
    leafInv := leafInv innerK VG PG
    lowInv := lowInv M
    highInv := highInv M
    K := 4 * leafK a c PG + 20000 * M.K ^ 2 + M.highK
    e := leafE PG + 2 * M.e + M.highE
    leafGood := (show TermGood leafTerms (leafInv innerK VG PG) .leaf _ _ from leafGood hG).mono (by omega) (by omega)
    lowGood := (show TermGood lowTerms (lowInv M) .low _ _ from lowGood M).mono (by omega) (by omega)
    highGood := (show TermGood highTerms (highInv M) .high _ _ from .of_eq highTerms_eq.symm HEq.rfl (highGood M)).mono (Nat.le_add_left _ _) (Nat.le_add_left _ _) }
  have h : Q.epoch = epochS := rfl
  exact ⟨Q, h, congrArg (fun O => BelowHalf.service (index O Q.lim (Q.e + 3) a c)) h⟩

end

end RangeLIS.BelowHalf.Frame
