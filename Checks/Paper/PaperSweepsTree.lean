import RangeLIS.PaperText.SweepDefs

/-!
# The program of the sweeps, run against a list and against the python model (tests only)

`run p n seed mode steps` plays insertions and deletions on `Sweep.ins`, `Sweep.sub`, `Sweep.build` and compares after every few operations: the records with a plain list, the array (changed only by the assignments that the program returns) with `cellsS`, `pos` of a record with its place in the array.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep.Test
open Steps Gap

def recsB : (i : ℕ) → T i → List ℤ
  | 0, l => l
  | i + 1, x => (Nd.sl x).flatMap (recsB i)

def pagesB : (i : ℕ) → T i → List (List ℤ)
  | 0, l => [l]
  | i + 1, x => (Nd.sl x).flatMap (pagesB i)

/-- Counts are right, pages are not too long, targets have two free slots behind them, and slots between target and sources are empty. -/
def good (p : Par) : (i : ℕ) → T i → Bool
  | 0, l => decide (List.length l ≤ p.P)
  | i + 1, x => decide (Nd.c x = (recsB (i + 1) x).length ∧ (Nd.sl x).length = p.K ∧ Nd.m x + 3 ≤ p.K ∧ Nd.g x ≤ p.F i) && (Nd.sl x).all (good p i)

def lcg (x : ℕ) : ℕ := (x * 1103515245 + 12345) % 2147483648
def hash (l : List (List ℤ)) : ℕ :=
  l.foldl (fun h q => (q.foldl (fun h z => (h * 1000003 + z.toNat + 1) % 2305843009213693951) h * 31 + 7) % 2305843009213693951) 1

structure St (p : Par) where
  t : T p.h
  ref : List ℤ
  arr : List (Option ℤ)
  z : ℕ
  q : ℕ
  sd : ℕ
  bad : ℕ
  insN : ℕ
  delN : ℕ
  maxW : ℕ
  maxC : ℕ

/-- mode 0: always behind the same record; 1: behind two places alternately; 2: anywhere, with deletions; 3: behind the last inserted record. -/
def step (p : Par) (n mode every : ℕ) (s : St p) (u : ℕ) : St p := Id.run do
  let s1 := lcg s.sd
  let s2 := lcg s1
  let len := s.ref.length
  let v := s1 / 65536
  let w := s2 / 65536
  let del := len > n || (len > 1 && mode = 2 && v % 100 < 45)
  let mut r := s
  if del then
    let j := if mode = 2 then 1 + w % (len - 1) else if s.q + 1 < len / 2 then len - 1 else 1
    let o := (sub p none p.h s.t j 0)
    r := { s with t := o.val.1, ref := s.ref.eraseIdx j, arr := o.val.2.2.foldl (fun a m => a.set m.1 m.2) s.arr, delN := s.delN + 1, maxW := max s.maxW o.val.2.2.length,
                  bad := s.bad + (if o.val.2.1 = s.ref.getD j 0 then 0 else 1), q := if j ≤ s.q ∧ 0 < s.q then s.q - 1 else s.q }
  else
    let j := if mode = 0 ∨ mode = 3 then s.q else if mode = 1 then (if u % 2 = 0 then s.q else len - 1) else w % len
    let o := ins p s.z p.h false s.t j 0
    r := { s with t := o.val.1, ref := s.ref.take (j + 1) ++ (s.z : ℤ) :: s.ref.drop (j + 1), arr := o.val.2.foldl (fun a m => a.set m.1 m.2) s.arr, z := s.z + 1,
                  insN := s.insN + 1, maxW := max s.maxW o.val.2.length, maxC := max s.maxC o.cost, q := if mode = 3 then j + 1 else s.q }
  if u % every = 0 then
    let j := w % r.ref.length
    let ok := recsB p.h r.t = r.ref ∧ r.arr = (cellsS p p.h r.t []).val ∧ good p p.h r.t = true ∧ r.arr.getD (pos p p.h r.t j 0).val none = r.ref[j]?
    unless ok do r := { r with bad := r.bad + 1 }
  return { r with sd := s2 }

def run (p : Par) (n n0 seed mode steps every : ℕ) : IO Unit := do
  let ref := (List.range n0).map (fun x => (x : ℤ))
  let t := (build p ref).val
  let s : St p := ⟨t, ref, (cellsS p p.h t []).val, n0, n0 / 2, seed, if recsB p.h t = ref ∧ good p p.h t then 0 else 1000000, 0, 0, 0, 0⟩
  let s := (List.range steps).foldl (step p n mode every) s
  IO.println s!"k={p.k} h={p.h} r={p.r} n={n} n0={n0} mode={mode} steps={steps}: bad={s.bad} ins={s.insN} del={s.delN} maxwrites={s.maxW} maxcost={s.maxC} HASH {hash (pagesB p.h s.t)}"

def P2 : Par := ⟨6, 2, 193, 6⟩
def P3 : Par := ⟨6, 3, 289, 8⟩
#eval run P2 72 40 1 0 300 5
#eval run P2 72 40 2 1 300 5
#eval run P2 72 70 3 2 300 5
#eval run P2 72 1 4 3 300 5
#eval run P2 72 72 5 0 300 5
#eval run P3 648 600 6 0 120 40
#eval run P3 648 300 7 2 120 40
-- planted: too few moves
#eval run ⟨6, 2, 1, 6⟩ 72 40 1 0 300 5
-- planted: r = 6
#eval run ⟨6, 2, 6, 6⟩ 72 40 1 3 300 5

end RangeLIS.PaperText.Sweep.Test
