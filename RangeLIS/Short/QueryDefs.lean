import RangeLIS.Short.ClaimsTop
import RangeLIS.Short.SweepItems
import RangeLIS.Curve.OLifeDefs

/-!
# lem:query, the program

**Paper:** `lem:query`, `sec:queries` ("Selectors on level 0"), `lem:pick`, `lem:history`.

| words of the text | here |
|---|---|
| "`ℓ_* = ⌈√(n/S)⌉`" | `rootT`: the least `ℓ ≥ 1` with `n ≤ ℓ² S`, by binary search |
| "for each layer with `W > ℓ_*` pivots … we build the two selectors in the proof of lem:pick for the legs of this date" | `recT`: `buildT ℓ` of the finished proof, with readers of the old legs (`legsOf`); for `W ≤ ℓ` it does nothing |
| "at each save when at least `ℓ_*` events have concerned the rectangle since the last time" | **changed**: at a save when at least `ℓ_*` events have happened *in the grid* since the last time, for **all** high terms (`scanT … true`).  Then nothing is counted for single rectangles.  The points of all spans together are `≤ K n`, so all lengths `Λ` with `W > ℓ_*` add up to `≤ K n/ℓ_* ≤ K ℓ_* S`: the `ℓ_*` events pay this |
| "At its birth" | at `finish` and `renew` for each high term that was not there before (`scanT … false`) |
| "We keep the finished helpers … for the periods since then" | `hist`: the states of the group after each `finish`; `born`: how many of them are older than the selectors of a term |
| "lem:history screens all these periods together" | `sumScreen` of the exact tests `flat` |
| "We halve the list of the pivots … until both screens return constants" | `linesT` with the sum of both screens |
| "We cut the list at the ends of all runs … the selector finds the best pivot of the part" | `joinT`, `partT` |
| "`W ≤ ℓ_*` … the helpers return the present legs, and we take the largest sum" | `smallT` |

The answers in a leaf unit are asked in the same way: its high terms are terms of the view.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Query

open Steps
open Pass (Term)
open RangeLIS.Curve (Screen Line linesT sumScreen)
open RangeLIS.Curve.Low (addScreen)
open RangeLIS.Curve.Rates (Geo Legs Selector buildT partT maxO)
open RangeLIS.Curve.Text (L)
open DynLIS.CubeBlock.K3 (first)

/-! ### Selectors -/

/-- The numbers of a layer with `W` pivots on the term `t`. -/
def geoOf (t : Term) (W : ℤ) : Geo := ⟨t.X₀, t.X₁, t.C₀, t.C₁, t.C₀, W⟩

/-- The legs at the last save. -/
def legsOf (l : LayerView) : Legs := ⟨fun p => do tick; return (l.mk' p).2, l.fst.old, l.snd.old⟩

/-- The selectors of all layers. -/
def laysT (ℓ : ℕ) (t : Term) : List LayerView → Steps (List (LayerView × Selector))
  | [] => do tick; return []
  | l :: ls => do
    tick
    let s ← buildT ℓ (legsOf l) (geoOf t l.W)
    let r ← laysT ℓ t ls
    return (l, s) :: r

/-- What is kept for a high term: its layers as they were when the selectors were built, and the number of finished periods before. -/
structure Rec where
  lays : List (LayerView × Selector)
  born : ℕ

/-- For each term of the list that is high, and new or `every`: its record, at the corner of its rectangle.  `V`: the view before, `V'`: the view now. -/
def scanT (n ℓ born : ℕ) (every : Bool) (V V' : GView) : List ℕ → Dic Rec → Steps (Dic Rec)
  | [], T => do tick; return T
  | j :: js, T => do
    tick
    let o ← V'.term j
    let p ← V.term j
    match o with
    | some ⟨t, _, .high ls, _, _, _⟩ =>
      if every || p.isNone then do
        let r ← laysT ℓ t ls
        let T ← T.putT ⟨r, born⟩ (2 * L n) (corner n t)
        scanT n ℓ born every V V' js T
      else scanT n ℓ born every V V' js T
    | _ => scanT n ℓ born every V V' js T

/-- **The state**: `ℓ_*`; the records; the states of the group after each `finish` since all selectors were built, the latest first, and how many; the events since then. -/
structure St (σ : Type) where
  n : ℕ
  ℓ : ℕ
  tab : Dic Rec
  hist : List σ
  count : ℕ
  cnt : ℕ

/-- `ℓ_* = ⌈√(n/S)⌉`. -/
def rootT (n S : ℕ) : Steps ℕ := do
  let r ← first 1 n fun k => do tick; return decide ((n : ℤ) ≤ k * k * S)
  return r.toNat

/-! ### One layer -/

/-- `p, p + 1, …`: `k` numbers. -/
def numsT : ℕ → ℤ → Steps (List ℤ)
  | 0, _ => do tick; return []
  | k + 1, p => do
    tick
    let r ← numsT k (p + 1)
    return p :: r

/-- The largest sum over the pivots `ps` that are eligible, with the changes `as`, `cs` of their legs. -/
def bestT (l : LayerView) (x z : ℤ) : List ℤ → List ℤ → List ℤ → Steps (Option ℤ)
  | p :: ps, a :: as, c :: cs => do
    tick
    let o ← if x ≤ (l.mk' p).2 ∧ (l.mk' p).2 ≤ z then do
        let u ← l.fst.old x p
        let v ← l.snd.old p z
        pure (some (u + a + (v + c)))
      else pure none
    let r ← bestT l x z ps as cs
    return maxO o r
  | _, _, _ => do tick; return none

/-- "`W ≤ ℓ_*`": all pivots. -/
def smallT (l : LayerView) (x z : ℤ) : Steps (Option ℤ) := do
  let ps ← numsT l.ps.size 1
  let xs ← mapL (fun p => (x, p)) ps
  let zs ← mapL (fun p => (p, z)) ps
  let as ← l.fst.diff.points xs
  let cs ← l.snd.diff.points zs
  bestT l x z ps as cs

/-- The parts on which both changes are constant, from `a` on: the best of each part, with the changes. -/
def joinT (f : ℤ → ℤ → Steps (Option ℤ)) : ℤ → List (ℤ × ℤ × ℤ) → List (ℤ × ℤ × ℤ) → Steps (Option ℤ)
  | a, r :: P, q :: Q => do
    tick
    let o ← f a (min r.2.1 q.2.1)
    let o' ← if r.2.1 < q.2.1 then joinT f (r.2.1 + 1) P (q :: Q) else if q.2.1 < r.2.1 then joinT f (q.2.1 + 1) (r :: P) Q else joinT f (r.2.1 + 1) P Q
    return maxO (o.map fun v => v + (r.2.2 + q.2.2)) o'
  | _, _, _ => do tick; return none
termination_by _ P Q => P.length + Q.length

/-- "`W > ℓ_*`": `b` is the layer with its selector, `H` the layer in the finished periods since then. -/
def largeT (d : ℕ) (t : Term) (l : LayerView) (b : LayerView × Selector) (H : List LayerView) (x z : ℤ) : Steps (Option ℤ) := do
  let F ← mapL (fun h => h.fst.flat) H
  let G ← mapL (fun h => h.snd.flat) H
  let P ← linesT (addScreen (sumScreen F) l.fst.diff).turn d [⟨1, l.W, x⟩]
  let Q ← linesT (addScreen (sumScreen G) l.snd.diff) d [⟨1, l.W, z⟩]
  joinT (partT (legsOf b.1) (geoOf t b.1.W) b.2 x z) 1 (P.headD []) (Q.headD [])

/-! ### A question -/

/-- The layers of the term `j`. -/
def layersOf : Option TermView → List LayerView
  | some ⟨_, _, .high ls, _, _, _⟩ => ls
  | _ => []

/-- The layers of the term `j` in the latest `k` finished periods. -/
def gatherT {σ : Type} (view : σ → GView) (j : ℕ) : ℕ → List σ → Steps (List (List LayerView))
  | k + 1, s :: hs => do
    tick
    let o ← (view s).term j
    let r ← gatherT view j k hs
    return layersOf o :: r
  | _, _ => do tick; return []

/-- The largest offer of all layers. -/
def bestLayerT (ℓ d : ℕ) (t : Term) (x z : ℤ) : List LayerView → List (LayerView × Selector) → List (List LayerView) → Steps (Option ℤ)
  | l :: ls, b :: bs, H => do
    tick
    let H₀ ← mapL (fun h => h.headD l) H
    let H₁ ← mapL List.tail H
    let o ← if l.ps.size ≤ ℓ then smallT l x z else largeT d t l b H₀ x z
    let r ← bestLayerT ℓ d t x z ls bs H₁
    return maxO o r
  | _, _, _ => do tick; return none

/-- The term with the site `x` among the names of a list. -/
def findT (V : GView) (x : ℤ) : List ℕ → Steps (Option (ℕ × TermView))
  | [] => do tick; return none
  | j :: js => do
    tick
    let o ← V.term j
    match o with
    | some τ => if τ.box.X₀ ≤ x ∧ x ≤ τ.box.X₁ then return some (j, τ) else findT V x js
    | none => findT V x js

def askT {σ : Type} (view : σ → GView) (s : St σ) (V : GView) (x z : ℤ) : Steps ℤ := do
  tick
  let js ← V.ends z
  let o ← findT V x js
  match o with
  | none => return 0
  | some (j, τ) => match τ.body with
    | .ord sd => do
      let a ← sd.old x z
      let c ← sd.diff.points [(x, z)]
      return a + c.headD 0
    | .high ls => do
      let r ← s.tab.getT (2 * L s.n) (corner s.n τ.box)
      match r with
      | none => return 0
      | some r => do
        let H ← gatherT view j (s.count - r.born) s.hist
        let o ← bestLayerT s.ℓ (2 * L s.n) τ.box x z ls r.lays H
        return o.getD 0

/-- **The program of lem:query**, for every group. -/
def theAsker (A : GMaker) : Asker A where
  State := St A.State
  birth G s := do
    tick
    let ℓ ← rootT G.sd.n G.N.S
    let js ← (A.view s).all
    let T ← scanT G.sd.n ℓ 0 true (A.view s) (A.view s) js .nil
    return ⟨G.sd.n, ℓ, T, [], 0, 0⟩
  act q s s' _ c := match c with
    | .event _ => do tick; return { q with cnt := q.cnt + 1 }
    | .finish => do
      tick
      let js ← (A.view s').all
      let T ← scanT q.n q.ℓ q.count false (A.view s) (A.view s') js q.tab
      return { q with tab := T, hist := s' :: q.hist, count := q.count + 1 }
    | .renew => do
      tick
      let js ← (A.view s').all
      if q.ℓ ≤ q.cnt then do
        let T ← scanT q.n q.ℓ 0 true (A.view s) (A.view s') js .nil
        return { q with tab := T, hist := [], count := 0, cnt := 0 }
      else do
        let T ← scanT q.n q.ℓ q.count false (A.view s) (A.view s') js q.tab
        return { q with tab := T }
  ask q s x z := askT A.view q (A.view s) x z

end RangeLIS.Short.Query
