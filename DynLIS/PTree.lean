module

public import Mathlib

/-!
# The single-threshold segment tree

A part of a larger file of the development: only what the theorems and tests of this project use, `instReprPTree`,
`PTree`, `node`, `repr`, `leaf`, `umin`, `umax`.
-/

@[expose] public section

namespace DynLIS

/-- Single-threshold segment tree. `leaf u G`: candidate `u_t` with leaf value `G_t`.
`node thr tag l r`: children `l` (lower `t`) and `r` (higher `t`), threshold `thr`, and
a lazy tag added to every leaf below. -/
inductive PTree where
  | leaf (u G : ℤ)
  | node (thr : WithTop ℤ) (tag : ℤ) (l r : PTree)
  deriving Repr

namespace PTree

/-- Leftmost candidate (`umin` of the subtree when sorted). -/
def umin : PTree → ℤ
  | leaf u _ => u
  | node _ _ l _ => umin l

/-- Rightmost candidate: `umax(P)` when sorted. -/
def umax : PTree → ℤ
  | leaf u _ => u
  | node _ _ _ r => umax r

end PTree

end DynLIS
