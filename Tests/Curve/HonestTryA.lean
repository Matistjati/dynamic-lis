import Tests.Curve.HonestTry

open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Comp RangeLIS.Curve.Ind.Comp.Try RangeLIS.Curve.Top

def pts (n : ℕ) : List (ℤ × ℤ) := (List.range n).map fun i => ((i + 1 : ℤ), (i + 1 : ℤ))
def go (n S : ℕ) : IO Unit := do
  let t₀ ← IO.monoMsNow
  let fx : Fix := ⟨num S, ⟨n, n, #[5, 77, 1234]⟩, 11, ⟨false, 0, n, 0, n, 0⟩⟩
  let r := (tools 2 2 1).log.birth fx (pts n)
  IO.println s!"logs {r.cost} {r.val.2.map fun p => (p.dom.r₁, p.dom.r₂, p.dom.c₁, p.dom.c₂, p.p, p.pts.length)}"
  for P in r.val.2 do
    let q : Plot := ⟨fx, P.dom, P.p, 0, P.pts⟩
    if P.dom.Small then IO.println "small"
    else
      let t ← IO.monoMsNow
      let c := (tools 2 2 1).cut q
      IO.println s!"cut: cost {c.cost}, terms {c.val.length}"
      for x in c.val do
        let q' : Plot := ⟨fx, x.1, P.p, 0, x.2.2⟩
        if x.2.1 then IO.println s!"  high {((Tall.highTool noMaker).birth q').cost}" else IO.println s!"  low {(((tools 2 2 1).low noMaker).birth q').cost}"
        IO.println s!"  {(← IO.monoMsNow) - t} ms"
  IO.println s!"{(← IO.monoMsNow) - t₀} ms"
#eval go 12 2
#eval go 24 2
