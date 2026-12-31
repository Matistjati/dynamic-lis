import RangeLIS.Machine.Auto
import RangeLIS.Corridor.AlgDefsOps

/-! # How the blocks of the corridor are stored: a type by recursion on the height -/

set_option autoImplicit false

encode RangeLIS.Corridor.Alg.LeafBody RangeLIS.Corridor.Alg.Block

namespace RangeLIS.Machine

open Corridor.Alg C.RangeLIS.Corridor.Alg

/-- The type of the bodies is defined by recursion on the height. -/
@[cert_ty] def Ty.body (σ : Setting) : (j : ℕ) → Ty (Body j)
  | 0 => LeafBody.ty σ
  | j + 1 => Ty.list (Block.ty σ (Ty.body σ j))

instance {σ : Setting} : (j : ℕ) → Free (Ty.body σ j)
  | 0 => inferInstanceAs (Free (LeafBody.ty σ))
  | j + 1 => inferInstanceAs (Free (Ty.list _))

instance flatBody {σ : Setting} : (j : ℕ) → Flat (Ty.body σ j)
  | 0 => inferInstanceAs (Flat (LeafBody.ty σ))
  | j + 1 => have := flatBody (σ := σ) j; inferInstanceAs (Flat (Ty.list (Block.ty σ (Ty.body σ j))))

end RangeLIS.Machine
