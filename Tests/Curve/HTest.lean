import RangeLIS.Curve.HMain

/-!
 Finite test of `solve` with dense reads: random matrices, layers that omit pivots, up to four cells and other terms.

**Paper:** `thm:ordered-maxima`.
-/

namespace RangeLIS.Curve.High.Test
open RangeLIS RangeLIS.Curve RangeLIS.Curve.High

/-- a random generator -/
structure Rng where s : UInt64
def Rng.next (r : Rng) (k : ℕ) : ℕ × Rng :=
  let s := r.s * 6364136223846793005 + 1442695040888963407
  (((s >>> 33).toNat) % (max k 1), ⟨s⟩)

abbrev M := StateM Rng
instance : Inhabited LayerBox := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
def rnd (k : ℕ) : M ℕ := fun r => let (x, r) := r.next k; (x, r)

/-- a random matrix with increasing differences, `a × b` -/
def monge (a b dens wt bias : ℕ) : M (Array (Array ℤ)) := do
  let mut col : Array ℤ := #[0]
  for _ in [1:b] do col := col.push (col.back! + (← rnd (2 * bias + 1)) - bias)
  let mut rows := #[col]
  for _ in [1:a] do
    let base := ((← rnd (2 * bias + 1)) : ℤ) - bias
    let mut acc : ℤ := 0
    let mut row := #[]
    for y in [0:b] do
      if (← rnd 100) < dens then acc := acc + (← rnd wt) + 1
      row := row.push (rows.back![y]! + base + acc)
    rows := rows.push row
  return rows

def cl (n : ℕ) (x : ℤ) : ℕ := min x.toNat (n - 1)
def rd (m : Array (Array ℤ)) (x y : ℤ) : ℤ := let r := m[cl m.size x]!; r[cl r.size y]!

def mxl (lo hi : ℤ) (f : ℤ → ℤ) : ℤ := if lo ≤ hi then (List.range (hi - lo).toNat).foldl (fun m k => max m (f (lo + 1 + k))) (f lo) else 0
def fst' (lo hi : ℤ) (f : ℤ → ℤ) : ℤ := let m := mxl lo hi f; (((List.range (hi - lo + 1).toNat).find? fun k => f (lo + k) = m).map fun k => lo + (k : ℤ)).getD lo
def lst' (lo hi : ℤ) (f : ℤ → ℤ) : ℤ := let m := mxl lo hi f; (((List.range (hi - lo + 1).toNat).find? fun k => f (hi - k) = m).map fun k => hi - (k : ℤ)).getD hi

structure Price where
  (start add ask W site R : ℕ)

/-- the runs of a function, not merged at random places -/
def runsOf (f : ℤ → ℤ) (lo hi : ℤ) : List Piece :=
  let e := (List.range (hi - lo + 1).toNat).filterMap fun (k : ℕ) => let p := lo + (k : ℤ); if p = hi ∨ f p ≠ f (p + 1) ∨ (p * 7 + lo) % 11 = 0 then some p else none
  (e.zip (lo :: e.map (· + 1))).map fun q => (q.2, q.1, f q.1)

def mk (G : Group ℕ) (oth : ℤ → ℤ → Bool) (P : Price) : Reads ℕ (Array ℤ) where
  old c := {
    shift := fun s up lo hi => ⟨s.mapIdx fun k w => if lo ≤ (k : ℤ) ∧ (k : ℤ) ≤ hi then w + BelowHalf.Dual.sign up else w, P.add⟩
    ask := fun s j => let f := fun (p : ℤ) => s[p.toNat]! + (G.leg c).C0 p j; let q := fst' (G.box c).p0 (G.box c).p1 f; ⟨(f q, q, lst' (G.box c).p0 (G.box c).p1 f), P.ask⟩ }
  start c i := ⟨(Array.range ((G.box c).p1 + 1).toNat).map fun (p : ℕ) => G.W c i p, P.start⟩
  W c i p := ⟨G.W c i p, P.W⟩
  site c i p := ⟨fst' (G.box c).x0 (G.box c).x1 fun x => G.fh i x + (G.leg c).A0 x p, P.site⟩
  R c i s0 s1 p := ⟨G.R c i s0 s1 p, P.R⟩
  runs qs := ⟨qs.map fun q => runsOf (G.Y q.c q.i q.s0 q.s1) q.lo q.hi, 0⟩
  sites qs := ⟨qs.map fun q => fst' q.s0 q.s1 fun x => G.f q.i x + (G.leg q.c).A x q.lo, 0⟩
  other qs := ⟨qs.map fun q =>
    let l := ((List.range (q.2.2 - q.2.1 + 1).toNat).map fun k => q.2.1 + (k : ℤ)).filter fun x => oth x (G.j q.1)
    match l with
    | [] => none
    | a :: r => let m := r.foldl (fun m x => max m (G.goal q.1 x)) (G.goal q.1 a); (l.find? fun x => G.goal q.1 x = m).map fun x => (m, x), 0⟩

structure Inst where
  G : Group ℕ
  oth : ℤ → ℤ → Bool
  Q : ℕ
  D : ℕ

def tab (n m : ℕ) (f : ℤ → ℤ → ℤ) : Array (Array ℤ) := (Array.range n).map fun (a : ℕ) => (Array.range m).map fun (b : ℕ) => f a b

/-- One instance: sites `0 … m-1`, terminals `0 … z-1`, `r` pivots, `b` requests, `Q` layers in each cell; each layer omits every pivot `≡ k` modulo `Q`. -/
def inst (m z r b Q D pert : ℕ) (cells : Bool) : M Inst := do
  let A ← monge m r 30 2 2
  let C ← monge r z 30 2 2
  let f ← monge b m 30 2 2
  let dA ← monge m r (pert * 3) 1 (pert / 4)
  let dC ← monge r z (pert * 3) 1 (pert / 4)
  let df ← monge b m (pert * 3) 1 (pert / 4)
  let sg ← rnd 2
  let mut js : List ℤ := []
  for _ in [0:b] do js := ((← rnd z) : ℤ) :: js
  let j := (js.mergeSort (· ≤ ·)).toArray
  let T := tab m z fun x y => mxl 0 (r - 1) fun p => rd A x p + rd C p y
  -- the old data: requested data plus a perturbation with increasing differences; for `sg = 1` the roles are exchanged
  let add := fun (n k : ℕ) (a b : Array (Array ℤ)) => tab n k fun x y => rd a x y + rd b x y
  let A1 := add m r A dA; let C1 := add r z C dC; let f1 := add b m f df
  let (An, Ao) := if sg = 0 then (A, A1) else (A1, A)
  let (Cn, Co) := if sg = 0 then (C, C1) else (C1, C)
  let (fn, fo) := if sg = 0 then (f, f1) else (f1, f)
  let T := if sg = 0 then T else tab m z fun x y => mxl 0 (r - 1) fun p => rd An x p + rd Cn p y
  let xm := (← rnd (m - 1)) + 1
  let zm := (← rnd (z - 1)) + 1
  let ncell := if cells then 4 else 1
  let om ← rnd 3
  let oth := fun (x y : ℤ) => cells && om = 0 && decide (x < xm) && decide (y ≥ zm)
  let box0 := fun (k : ℕ) => if cells then (if k % 2 = 0 then (0, (xm : ℤ) - 1) else ((xm : ℤ), (m : ℤ) - 1), if k / 2 = 0 then (0, (zm : ℤ) - 1) else ((zm : ℤ), (z : ℤ) - 1)) else ((0, (m : ℤ) - 1), (0, (z : ℤ) - 1))
  let ids := (List.range (ncell * Q)).filter fun c => ¬(cells ∧ om = 0 ∧ c / Q = 2)
  let ks := (Array.range Q).map fun k => ((List.range r).filter fun p => Q = 1 ∨ p % Q ≠ k).toArray
  let bs := (Array.range (ncell * Q)).map fun c =>
    let ((x0, x1), (z0, z1)) := box0 (c / Q)
    let a := (j.toList.filter (· < z0)).length
    let e := (j.toList.filter (· ≤ z1)).length
    (⟨x0, x1, z0, z1, 0, (ks[c % Q]!.size : ℤ) - 1, a, e⟩ : LayerBox)
  let ls := (Array.range (ncell * Q)).map fun c =>
    let ps := ks[c % Q]!
    let n := ps.size
    (tab m n fun x p => rd An x ps[p.toNat]!, tab n z fun p y => rd Cn ps[p.toNat]! y, tab m n fun x p => rd Ao x ps[p.toNat]!, tab n z fun p y => rd Co ps[p.toNat]! y)
  let vis := ids.filter fun c => bs[c]!.a < bs[c]!.e
  let goal := fun (i x : ℤ) => rd fn i x + rd T x j[cl b i]!
  let xs := (Array.range b).map fun (i : ℕ) => fst' 0 (m - 1) (goal i)
  let mut dl := #[]; let mut dh := #[]
  for i in [0:b] do
    dl := dl.push (max 0 (xs[i]! - (← rnd 6))); dh := dh.push (min (m - 1 : ℤ) (xs[i]! + (← rnd 6)))
  let dl' := dl; let dh' := dh
  let bxs := bs; let lss := ls
  return ⟨{ d := 0, e := m - 1, b := b, j := fun i => j[cl b i]!, dl := fun i => dl'[cl b i]!, dh := fun i => dh'[cl b i]!, f := rd fn, fh := rd fo, T := rd T, box := fun c => bxs[c]!, leg := fun c => let t := lss[c]!; ⟨rd t.1, rd t.2.1, rd t.2.2.1, rd t.2.2.2⟩, cell := fun c => c / Q, vis := vis, oth := fun x y => oth x y = true }, oth, Q, D⟩

/-- number of wrong things in the result -/
def check (I : Inst) (r : List (Ans ℕ)) : ℕ := Id.run do
  let G := I.G
  let mut bad := if (r.length : ℤ) = G.b then 0 else 1000
  for a in r do
    let x := fst' G.d G.e (G.goal a.i)
    if a.x ≠ x ∨ a.val ≠ G.goal a.i x then bad := bad + 1
    -- first contacts
    let mut got := 0; let mut all := 0
    for c in G.vis do
      let B := G.box c
      if B.x0 ≤ x ∧ x ≤ B.x1 ∧ B.z0 ≤ G.j a.i ∧ G.j a.i ≤ B.z1 then
        all := all + 1
        let g := fun p => (G.leg c).A x p + (G.leg c).C p (G.j a.i)
        let p := fst' B.p0 B.p1 g
        match a.con.find? (fun q => q.1 = c) with
        | some q => got := got + 1; if q.2 ≠ p ∨ g p ≠ G.T x (G.j a.i) then bad := bad + 1
        | none => pure ()
      else if (a.con.find? (fun q => q.1 = c)).isSome then bad := bad + 1
    if all > 0 ∧ got + (I.D + 1) < all then bad := bad + 1
  return bad

def runI (I : Inst) (P : Price) : Steps (List (Ans ℕ)) := let G := I.G; solve (mk G I.oth P) G.box G.j 12 G.dl G.dh G.d G.e G.b G.vis I.D 200

def main (n seed : ℕ) (m z r b Q D pert : ℕ) (cells : Bool) (full : Bool := false) : IO Unit := do
  let mut g : Rng := ⟨seed.toUInt64 * 7919 + 13⟩
  let mut bad := 0
  let mut tot : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0]
  let mut mx' := 0
  for _ in [0:n] do
    let (I, g') := (inst m z r b Q D pert cells).run g
    g := g'
    let res := runI I ⟨0, 0, 0, 0, 0, 0⟩
    bad := bad + check I res.val
    let ps : List Price := if !full then [] else [⟨1, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0⟩]
    let mut k := 0
    for p in ps do
      tot := tot.modify k (· + ((runI I p).cost - res.cost)); k := k + 1
    tot := tot.modify 4 (· + res.cost)
    mx' := max mx' res.cost
  IO.println s!"m={m} z={z} r={r} b={b} Q={Q} pert={pert} cells={cells}: {n} instances, wrong {bad}; start, shift, ask, W, own steps: {tot.toList.take 5}; largest {mx'}"

end RangeLIS.Curve.High.Test
