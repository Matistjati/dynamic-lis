module

public import DynLIS.PTree
public import DynLIS.PathCopy

/-!
# Counted primitives for the cost model

A part of a larger file of the development: only what the theorems and tests of this project use, `rankC`, `evalC`,
`queryC`.
-/

@[expose] public section

namespace DynLIS

/-- `#{x ∈ t : x ≤ u}` by one descent, using the stored subtree sizes; and the nodes
visited. -/
def rankC (u : ℤ) : Ordnode ℤ → ℕ × ℕ
  | .nil => (0, 1)
  | .node _ l y r =>
    if y ≤ u then
      let q := rankC u r
      (Ordnode.size l + 1 + q.1, q.2 + 1)
    else
      let q := rankC u l
      (q.1, q.2 + 1)

namespace PTree

/-- `PTree.eval`, counting nodes visited and `cM` for the one `M` evaluation at the leaf. -/
def evalC (M : ℤ → ℤ → ℤ) (cM : ℕ) : PTree → ℤ → ℤ × ℕ
  | leaf u G, v => (G + M u v, cM + 1)
  | node thr tag l r, v =>
    if thr ≤ (v : WithTop ℤ) then
      let q := evalC M cM r v
      (tag + q.1, q.2 + 1)
    else
      let q := evalC M cM l v
      (tag + q.1, q.2 + 1)

/-- `PTree.query`, counted: canonical nodes are evaluated by `evalC`. -/
def queryC (M : ℤ → ℤ → ℤ) (cM : ℕ) : PTree → ℤ → ℤ → ℤ → WithBot ℤ × ℕ
  | leaf u G, l, r', v =>
    if l ≤ u ∧ u ≤ r' then (((G + M u v : ℤ) : WithBot ℤ), cM + 1) else (⊥, 1)
  | node thr tag lt rt, l, r', v =>
    if l ≤ umin lt ∧ umax rt ≤ r' then
      let e := evalC M cM (node thr tag lt rt) v
      (((e.1 : ℤ) : WithBot ℤ), e.2)
    else if r' < umin lt ∨ umax rt < l then (⊥, 1)
    else
      let a := queryC M cM lt l r' v
      let b := queryC M cM rt l r' v
      ((tag : WithBot ℤ) + max a.1 b.1, a.2 + b.2 + 1)

end PTree

end DynLIS
