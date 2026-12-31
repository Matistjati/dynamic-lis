import Tests.Short.AdvanceTestRun

/-! `C*.lean`: one situation, printed step by step. -/

set_option autoImplicit false

namespace RangeLIS.Short.AdvanceTest

open RangeLIS.Curve

/-- Term `2 … 3 × 2 … 3` of the group 2; the source is `(0, h)`; the point `(2, 3)` of the first slab dies. -/
def bug (h : ℤ) : IO Unit := do
  let say := fun (s : String) => do IO.println s; (← IO.getStdout).flush
  let I : Ind.Place := ⟨false, 0, 4, 0, 3, 0⟩
  let C : CalcData := ⟨2, #[0, 3, 4], #[6, 5, 5], 5⟩
  let Z : List Pt := [(1, 2), (2, 3)]
  let Z' : List Pt := [(1, 2)]
  let src : List Pt := [(0, h)]
  let v := fun _ : ℤ => ((0, h) : Pt)
  let ss : Array (List Shp) := #[[], [], [.ord true ⟨2, 3, 2, 3⟩]]
  let G := views C ss Z Z []
  let st := (aBirth 12 false C I Z src 5).val
  say s!"d {st.d} p {st.p}"
  let st := coldAll 2 (G 2) 1 st
  let X := parts C I ss v Z Z' [(2, 3)]
  let show_ := fun (s : ASt) (V : ℕ → GView) (t : String) => do
    let K := s.desk V
    let E := K.live 2 3
    let r := (E.start 5).val
    say s!"{t}: F {(irange 0 3).map fun x => (K.prof 1 5 x).val} ask {(irange 2 3).map fun z => ((E.live 5).ask r z).val} const {r.2}"
  show_ st G "cold"
  let P := (rowRunsT (X.enter 1).flat 5 st.d 0 3 []).val
  say s!"runs {P}"
  let T := (st.marksT (X.group 2) 2 5 st.terms).val
  show_ { st with terms := T } G "marks (old profiles)"
  let τ := ((X.group 2).term 3).val
  say s!"sites 2: {((X.group 2).sites 2).val}"
  match τ with
  | some τ => match (T.getT (3 * st.d) (st.termKey 2 τ.box)).val, τ.body with
    | some (.ord K), .ord a =>
      let ws := [(false, (3 : ℤ), (3 : ℤ))]
      let r := K.renewT 5 (a.mode true).1 (a.mode true).2 ws
      say s!"renew: runs {r.val.2}, new scores {(irange 2 3).map fun p => (irange 2 3).map fun z => (a.new p z).val} old {(irange 2 3).map fun p => (irange 2 3).map fun z => (a.old p z).val}"
    | _, _ => say "no record"
  | none => say "no term"
  let T' := (st.jumpsT (X.group 2) 2 5 P T).val
  show_ { st with terms := T' } G "jumps (old profiles)"
  let o := (st.advance (brute (oneGroup C Z')) 12 X 1).val
  show_ o (views C ss Z' Z' []) "advance"

end RangeLIS.Short.AdvanceTest
