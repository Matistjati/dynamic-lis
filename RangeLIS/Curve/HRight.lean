import RangeLIS.Curve.HTree

/-!
# Letter H: what a right answer is

**Paper:** `thm:ordered-maxima`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High
open RangeLIS.Steps

variable {ι σ : Type} [DecidableEq ι]

/-- **A right answer** `a` for the request `a.i`: the maximum, its least site, only true first contacts, and first contacts in all but at most `(D+1)·miss` layers of the cell of the winning pair. -/
structure Group.Right (G : Group ι) (D miss : ℕ) (a : Ans ι) : Prop where
  val : a.val = G.O a.i
  site : G.Win a.i a.x
  con : ∀ q ∈ a.con, q.1 ∈ G.vis ∧ G.In q.1 a.i a.x ∧ G.First q.1 a.i a.x q.2
  most : ∀ c ∈ G.vis, G.In c a.i a.x → (G.vis.filter fun c' => G.cell c' = G.cell c ∧ c' ∉ a.con.map Prod.fst).length ≤ (D + 1) * miss
  /-- no layer is reported twice -/
  names : (a.con.map Prod.fst).Nodup

end RangeLIS.Curve.High
