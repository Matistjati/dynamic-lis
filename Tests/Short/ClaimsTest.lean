import RangeLIS.Short.ClaimsLeg

/-!
# Short proof, contracts: small tests of the programs that are written down

`cutT`, `seatGivenT` against the definitions `CalcData.CutsOk`, `CalcData.Sorts`, `Calc.Ok.suffix`, and "the groups divide the points and the sources", on random inputs, with sources on cuts and on the western border.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Test

open RangeLIS.Curve.Ind (Place Seed)

def rnd (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648

/-- Slots `a+1 … b`, some of them with a point; sources with decreasing slots. -/
def one (seed g : ℕ) : Bool × ℕ × ℕ × ℕ := Id.run do
  let mut s := rnd seed
  let mut Z : List (ℤ × ℤ) := []
  let a : ℤ := 3
  let m := s / 65536 % 14
  for i in List.range 14 do
    s := rnd s
    if s / 65536 % 14 < m then Z := Z ++ [(a + 1 + i, ((i * 5 % 17 : ℕ) : ℤ))]
  let b : ℤ := a + 14
  let mut src : List (ℤ × ℤ) := []
  let mut h : ℤ := 0
  for i in List.range 15 do
    s := rnd s
    if s / 65536 % 3 = 0 then src := src ++ [(b - i, h)]; h := h + 1
  if src = [] then src := [(a, 0)]
  let i₀ : ℤ := 5
  let I : Place := ⟨false, a, b, 0, 20, 0⟩
  let i₁ := i₀ + src.length - 1
  let r := (cutT g I Z true src i₀ i₁).val
  let C := r.1
  let G : Given := ⟨⟨100, g, 1⟩, ⟨20, 20, #[]⟩, I, Z, src, i₀, 1, 0⟩
  let mut ok := decide (1 ≤ C.t ∧ C.t ≤ g ∧ C.cuts.size = C.t + 1 ∧ C.firsts.size = C.t + 1 ∧ C.cut 0 = a ∧ C.cut C.t = b ∧ C.fst 0 = i₁ + 1 ∧ C.fst C.t = i₀ ∧ r.2.length = C.t ∧ r.2.flatten = Z)
  let mut names : List (ℤ × ℤ) := []
  let mut onCut := 0
  for f in List.range C.t do
    ok := ok && decide (C.cut f ≤ C.cut (f + 1) ∧ C.fst (f + 1) ≤ C.fst f)
    let Zf := r.2.getD f []
    ok := ok && decide (Zf = Z.filter fun c => decide (C.cut f < c.1 ∧ c.1 ≤ C.cut (f + 1)))
    for i in List.range src.length do
      let v := src.getD i (0, 0)
      ok := ok && (decide (C.fst (f + 1) ≤ i₀ + i) == decide (v.1 ≤ C.cut (f + 1)))
      if v.1 = C.cut (f + 1) then onCut := onCut + 1
    let g' := (seatGivenT G C f Zf true).val
    ok := ok && g'.src.all fun v => decide (C.cut f ≤ v.1 ∧ v.1 ≤ C.cut (f + 1))
    names := g'.src ++ names
  ok := ok && decide (names = src)
  return (ok, C.t, onCut, if src.any (fun v => decide (v.1 = a)) then 1 else 0)

/-- Wrong ones; the number of groups, sources on cuts, runs with a source on the western border. -/
def all (N g : ℕ) : ℕ × ℕ × ℕ × ℕ := Id.run do
  let mut r := (0, 0, 0, 0)
  for i in List.range N do
    let o := one (i * 7919 + g) g
    r := (r.1 + (if o.1 then 0 else 1), r.2.1 + o.2.1, r.2.2.1 + o.2.2.1, r.2.2.2 + o.2.2.2)
  return r

#eval all 1000 2
#eval all 1000 4
#eval all 1000 16

end RangeLIS.Short.Test
