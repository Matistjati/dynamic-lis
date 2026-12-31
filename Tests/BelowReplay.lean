module

public import Tests.Lib.BelowRouteToy
public meta import Tests.Lib.BelowRouteToy

/-!
# Part 9: the replay of a log, against brute force

A span `(l, w]` with the divider `c`, pieces of a given width, random edits. The programs `sweep`, `replay` of `RouteKit.lean` run with the pieces of `BelowRouteToy.lean`. After every
phase of a log, for **every** start `i` in `l … c`: the vector at every cut, the weights of every name and the last vector are compared with brute force for
the present grid, and the last vector with `H(i, j)`. The variants are wrong and must be noticed; the one with
the edit first is right too. Fails also if a case of the change of the weights did not occur.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route.Tests

open Steps WaveLIS
open Toy (Tab Ver Tkt Name kit)

abbrev St := Strand Tab Ver Name

/-! ### The situation -/

structure Sit where
  X : ℤ
  l : ℤ
  c : ℤ
  w : ℤ
  width : ℕ
deriving Repr

def Sit.cuts (s : Sit) : List ℤ := (List.range (s.X.toNat / s.width + 1)).map (fun k : ℕ => (k * s.width : ℤ)) ++ if s.X.toNat % s.width = 0 then [] else [s.X]

def Sit.frames (s : Sit) : List Frame := (s.cuts.zip s.cuts.tail).map fun p => ⟨p.1, p.2, s.l, s.w⟩

/-- `q(t) = H(min(t, c), c)` as a table. -/
def Sit.q (s : Sit) (Z : List Point) : Tab := .of s.l s.w fun t => strip Z 0 s.X (min t s.c) s.c

/-- The strand of all pieces for the present points and given weights at the first cut, by brute force. -/
def strandOf (l : ℤ) : List Ver → Tab → List (Cell Tab Ver Name) × Tab
  | [], w => ([], w)
  | g :: gs, w => let r := strandOf l gs (Toy.out g l w); (⟨g.F.x₁, g, w, ⟨l, w⟩⟩ :: r.1, r.2)

/-- All vectors, weights and the last vector agree. -/
def same (s : St) (r : List (Cell Tab Ver Name) × Tab) : Bool :=
  s.cells.length == r.1.length && s.out == r.2 && (s.cells.zip r.1).all fun p => p.1.b == p.2.b && p.1.inp == p.2.inp && p.1.name.w == p.2.name.w && p.1.ver.Z == p.2.ver.Z

/-! ### Variants -/

/-- `Entry.play` with a defect: 1 no input wave, 2 no downstream wave, 3 the ticket at the next piece, 4 the ticket at the piece before, 5 the change of `q` as if `i` were after it. -/
def play' (k : ℕ) (width : ℤ) (l i : ℤ) (E : Entry Ver Tkt) (s : St) : Steps St := do
  let e := if k = 1 then .none else if k = 5 then ⟨!E.dq.up, E.dq.lo, E.dq.hi⟩ else turned l i E.dq
  let r ← wave kit e s.cells s.out
  if k = 2 then
    let cs := r.1.cells.map fun c => if c.b < E.x ∨ E.x + width ≤ c.b then c else { c with ver := E.ver, name := (kit.apply E.tkt c.name).val.1 }
    return ⟨cs, r.1.out⟩
  let r' ← editAt kit (if k = 3 then E.x + width else if k = 4 then E.x - width else E.x) E.ver E.tkt r.1.cells r.1.out
  return r'.1

/-- 6 the edit before the input wave (this one is right); 7 the log in the wrong order. -/
def replay' (k : ℕ) (width : ℤ) (l i : ℤ) (Es : List (Entry Ver Tkt)) (s : St) : Steps St :=
  if k = 0 then replay kit l i Es s
  else if k = 6 then Es.foldr (fun E m => do
    let s ← m
    let r ← editAt kit E.x E.ver E.tkt s.cells s.out
    let r' ← wave kit (turned l i E.dq) r.1.cells r.1.out
    return r'.1) (pure s)
  else if k = 7 then replay kit l i Es.reverse s
  else Es.foldr (fun E m => do let s ← m; play' k width l i E s) (pure s)

def names : List String := ["none", "no input wave", "no downstream wave", "the ticket at the next piece", "the ticket at the piece before",
  "one case for the change of the weights", "the edit first (right too)", "the log backwards", "the next capture", "the capture before"]

/-! ### Random runs -/

def rnd (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648

/-- A random toggle in the span: in an occupied column the point goes; in a free one a point comes at a free height. -/
def toggle (s : Sit) (Z : List Point) (r : ℕ) : Option (Point × Bool) :=
  let x : ℤ := (r / 64 % s.X.toNat : ℕ) + 1
  match Z.find? (·.1 = x) with
  | some z => some (z, false)
  | none => let y : ℤ := s.l + 1 + (r / 4096 % (s.w - s.l).toNat : ℕ); if Z.any (·.2 = y) then none else some ((x, y), true)

def act (Z : List Point) (z : Point) (up : Bool) : List Point :=
  if up then (Z.filter fun p => decide (p.1 < z.1)) ++ z :: Z.filter fun p => decide (z.1 < p.1) else Z.erase z

structure Count where
  runs : ℕ := 0
  tuples : ℕ := 0
  checks : ℕ := 0
  answers : ℕ := 0
  waves : ℕ := 0
  gains : ℕ := 0
  before : ℕ := 0
  inside : ℕ := 0
  beyond : ℕ := 0
  bad : ℕ := 0
deriving Repr

def edits (s : Sit) : ℕ → ℕ → List Point → List Point
  | 0, _, Z => Z
  | k + 1, r, Z => edits s k (rnd r) (match toggle s Z r with | some (z, up) => act Z z up | none => Z)

/-- One capture and a log of `D` phases with the defect `k`. -/
def run (k : ℕ) (s : Sit) (D seed : ℕ) (C : Count) : Count := Id.run do
  let mut C := { C with runs := C.runs + 1 }
  let mut Z := edits s (2 * s.X.toNat) seed []
  let mut r := (List.range (2 * s.X.toNat)).foldl (fun r _ => rnd r) seed
  let mut gs := s.frames.map fun F => Ver.of F (F.box Z) (F.box Z) 0
  let q₀ := s.q Z
  let z₀ := strandOf s.l gs (.of s.l s.w fun _ => 0)
  let sv := (sweep kit (fun t => return q₀.get t) s.l s.c (q₀.get s.l).toNat ⟨z₀.1, z₀.2⟩).val
  C := { C with tuples := C.tuples + sv.length }
  if sv.length ≠ (q₀.get s.l).toNat + 1 then C := { C with bad := C.bad + 1 }
  for v in List.range sv.length do
    match sv[v]? with
    | none => C := { C with bad := C.bad + 1 }
    | some a => if !same a (strandOf s.l gs (.of s.l s.w fun t => level q₀.get (q₀.get s.l - v) t)) then C := { C with bad := C.bad + 1 }
  let mut log : List (Entry Ver Tkt) := []
  for _ in List.range D do
    r := rnd r
    match toggle s Z r with
    | none => pure ()
    | some (z, up) =>
      let Z' := act Z z up
      let q := s.q Z
      let q' := s.q Z'
      let dq := Toy.diff (q.a ≤ s.l && (List.range (s.w - s.l + 1).toNat).any fun t => q.get (s.l + t) < q'.get (s.l + t)) s.l s.w q.get q'.get
      let mut gs' : List Ver := []
      for g in gs do
        if g.F.x₀ < z.1 ∧ z.1 ≤ g.F.x₁ then
          let e := (kit.edit g z up).val
          gs' := e.1 :: gs'
          log := ⟨dq, z.1, e.1, e.2⟩ :: log
        else gs' := g :: gs'
      gs := gs'.reverse
      Z := Z'
      for i' in List.range (s.c - s.l + 1).toNat do
        let i := s.l + i'
        let v := (q₀.get s.l - q₀.get i).toNat
        let v := if k = 8 then min (v + 1) (sv.length - 1) else if k = 9 then v - 1 else v
        match sv[v]? with
        | none => C := { C with bad := C.bad + 1 }
        | some a =>
          let b := (replay' k s.width s.l i log a).val
          let e := turned s.l i dq
          C := { C with checks := C.checks + 1, waves := C.waves + (if e.lo ≤ e.hi then 1 else 0), gains := C.gains + (if dq.lo ≤ dq.hi then 1 else 0),
                        before := C.before + (if dq.lo ≤ dq.hi ∧ i < dq.lo then 1 else 0), inside := C.inside + (if dq.lo ≤ i ∧ i ≤ dq.hi then 1 else 0),
                        beyond := C.beyond + (if dq.lo ≤ dq.hi ∧ dq.hi < i then 1 else 0) }
          if k = 0 ∨ k = 6 then
            if !same b (strandOf s.l gs (.of s.l s.w fun t => level q'.get (q'.get i) t)) then C := { C with bad := C.bad + 1 }
          for j' in List.range (s.w - s.c + 1).toNat do
            C := { C with answers := C.answers + 1 }
            if b.out.get (s.c + j') ≠ strip Z 0 s.X i (s.c + j') then C := { C with bad := C.bad + 1 }
  return C

def sits : List Sit := [⟨6, 0, 3, 6, 2⟩, ⟨7, 1, 4, 7, 3⟩, ⟨8, 0, 5, 8, 2⟩, ⟨8, 2, 4, 9, 4⟩, ⟨5, 0, 2, 5, 1⟩, ⟨9, 0, 4, 9, 2⟩]

def many (k N D : ℕ) : Count := (List.range N).foldl (fun C n => sits.foldl (fun C s => run k s D (rnd (7919 * n + 13)) C) C) {}

def need (b : Bool) (msg : String) : IO Unit := unless b do throw <| IO.userError s!"FAILED: {msg}"

#eval show IO Unit from do
  for (k, N) in [(0, 12), (6, 6)] do
    let c := many k N 6
    IO.println s!"{names.getD k ""}: {repr c}"
    need (c.bad = 0) "replay"
    need (1000 ≤ c.answers ∧ 50 ≤ c.waves ∧ 5 ≤ c.before ∧ 50 ≤ c.inside ∧ 50 ≤ c.beyond ∧ c.runs < c.tuples) "not exercised"
  for k in [1, 2, 3, 4, 5, 7, 8, 9] do
    let c := many k 4 6
    IO.println s!"planted: {names.getD k ""}, {c.bad} wrong"
    need (0 < c.bad) s!"NOT NOTICED: {names.getD k ""}"

#eval IO.println "BELOW Replay OK"

end RangeLIS.BelowHalf.Route.Tests
