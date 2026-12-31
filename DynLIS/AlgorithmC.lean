module

public import DynLIS.AlgorithmPC
public import DynLIS.CostPrims

/-!
# The cost model: the algorithm with every operation counted

A part of a larger file of the development: only what the theorems and tests of this project use, `probeC`, `ghatC`,
`predRC`, `changeTreeC`.
-/

@[expose] public section

namespace DynLIS

/-- `PROBE(k, l, r, v)` as `probeT`, counted: `queryC` on block `k`'s probe tree, one rank
query on the tails tree of `T_{k−1}` (for `φ(r', v)`), one `M` query. -/
def probeC (cM : ℕ) (s : State) (tt : List (Ordnode ℤ)) (trees : List (Option PTree))
    (k : ℕ) (l r v : ℤ) : WithBot ℤ × ℕ :=
  if l ≤ min r v then
    let a : WithBot ℤ × ℕ := match trees.getD k none with
      | none => (⊥, 1)
      | some t => PTree.queryC (winZ (blk s k)) cM t l (min r v) v
    let g := rankC (min r v) (tt.getD (k - 1) Ordnode.nil)
    (max a.1 (((g.1 : ℤ) + winZ (blk s k) (min r v) v : ℤ) : WithBot ℤ), a.2 + g.2 + cM)
  else (⊥, 1)

def ghatC (cM : ℕ) (s : State) (tt : List (Ordnode ℤ)) (trees : List (Option PTree))
    (lo : ℤ) (del : Bool) (k : ℕ) (α : ℤ) (β : WithTop ℤ) (v : ℤ) : WithBot ℤ × ℕ :=
  let g := rankC v (tt.getD k Ordnode.nil)
  if del then (((g.1 : ℤ) : WithBot ℤ), g.2)
  else
    let p := probeC cM s tt trees k (max lo α) (rOf β v) v
    (max ((g.1 : ℤ) : WithBot ℤ) (1 + p.1), g.2 + p.2)

def predRC (cM : ℕ) (s : State) (tt : List (Ordnode ℤ)) (trees : List (Option PTree))
    (lo : ℤ) (del : Bool) (k : ℕ) (α : ℤ) (β : WithTop ℤ) (v : ℤ) : Bool × ℕ :=
  let a : WithBot ℤ × ℕ := match β with
    | ⊤ => (⊥, 0)
    | (t : ℤ) => probeC cM s tt trees k (max lo t) v v
  let g := ghatC cM s tt trees lo del k α β v
  (decide (a.1 < g.1), a.2 + g.2)

/-- `changeTree`, counted (`eraseC`/`insertC`). -/
def changeTreeC (del : Bool) (α : ℤ) (β : WithTop ℤ) (t : Ordnode ℤ) : Ordnode ℤ × ℕ :=
  if del then
    match β with
    | ⊤ => eraseC α t
    | (u : ℤ) =>
      let e := eraseC α t
      let i := insertC u e.1
      (i.1, e.2 + i.2)
  else
    match β with
    | ⊤ => insertC α t
    | (u : ℤ) =>
      let e := eraseC u t
      let i := insertC α e.1
      (i.1, e.2 + i.2)

end DynLIS
