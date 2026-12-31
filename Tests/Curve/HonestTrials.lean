import Tests.Curve.HonestHigh

/-!
# One composed group with small triangles, called directly, against brute force (a test, not a part of the library)

**Paper:** `lem:setup`.

`groupRun`: the group `lower B` (`planted 2 bad`) on `n` points in increasing blocks of `w` decreasing ones, so that small triangles have high layers with several pivots; the outer family is that of `m + 1` outer names over a chain of its own with slots before the group, new after every `ex` events; between two families the highest outer points disappear, so that offers with the old inputs are too high and the trials must go on.
Compared for the names `0` and `m` and the last two exits at every date in the last period: `desk.frozen` for lists of requests, `desk.points` for lists with narrow sites (only the least winner) and with full sites.
Planted error 7: the trials stop one round too early.  With `bad = 9` the numbers of rounds are printed to the error output.
-/

set_option autoImplicit false

set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Comp.Try

open Steps
open WaveLIS (Point)
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind.Tall.Test (ints)

def groupRun (n w evs m ex bad seed : ℕ) : IO Unit := do
  let A := planted 2 bad
  let mut st := mkStdGen seed
  let mut Z : List Point := (List.range n).map fun (k : ℕ) => ((k + 1 : ℤ), (((k / w) * w + min w (n - (k / w) * w) - k % w : ℕ) : ℤ))
  let (r, a) := randNat st 0 (n - 1); st := a
  Z := Z.eraseIdx r
  let mut O : List Point := []
  -- the outer points: one chain; after the family is sent its highest points are deleted, so the old inputs are too high there
  O := (List.range n).map fun i => ((i : ℤ) - n + 1, (i + 1 : ℤ))
  let H := (Tall.Test.lens n Z 0 n 0)[n]!.toNat + 2
  let mut s := (A.birth ⟨n, n, (List.range H).toArray⟩ ⟨false, 0, n, 0, n, 0⟩ Z).val
  let mut fams : List (ℕ × Array (Array ℤ) × Array (Array ℤ)) := []
  let mut froz : Score := {}
  let t₀ ← IO.monoMsNow
  let mut thin : Score := {}
  let mut full : Score := {}
  -- names `i` start at the height `i`
  let F (O : List Point) : Array (Array ℤ) := ((List.range (m + 1)).map fun (i : ℕ) => Tall.Test.lens n O (-n) 0 i).toArray
  let mut q : Lent := ⟨0, m, fun i => return i, fun _ _ _ => return 0, fun _ _ _ => return 0⟩
  let get (T : Array (Array ℤ)) (i x : ℤ) : ℤ := (T.getD i.toNat #[]).getD x.toNat 0
  let mut E : List Ev := []
  for D in [0 : evs + 1] do
    if D > 0 then
      let (v, a) := drawNear n (D % 3 ≠ 0) Z st; st := a
      Z := app v Z; E := E ++ [v]
      s := (A.act q s D (.event v)).val
      if D % ex = 0 then
        let (w, a) := draw n n (-n) O [] st; st := a; O := app w O
      else
        let (c, a) := randNat st 1 (n / 2); st := a
        O := O.take (min c (O.length - 1))
    let f := F O
    let M : Array (Array ℤ) := ((List.range (n + 1)).map fun (x : ℕ) => Tall.Test.lens n Z 0 n x).toArray
    let best (f : Array (Array ℤ)) (i j : ℤ) : ℤ × ℤ := (ints i j).foldl (fun a x => let v := get f i x + get M x j; if a.1 < v then (v, x) else a) (-1, -1)
    if D % ex = 0 then
      let L : List Shift := match fams.head? with
        | none => []
        | some y => (ints 0 m).flatMap fun i => (ints 1 n).filterMap fun x =>
            let d := get f i x - get y.2.1 i x; let d' := get f i (x - 1) - get y.2.1 i (x - 1)
            if d ≠ d' then some (i, x, (n : ℤ), d - d') else none
      let G := (List.range (m + 1)).map fun (i : ℕ) => ((List.range (n + 1)).map fun (j : ℕ) => if i ≤ j then (best f i j).1 else 0).toArray
      fams := (D, f, G.toArray) :: fams
      let Fs := fams
      let look (b : Bool) (π : ℕ) (i x : ℤ) : ℤ := match Fs.find? fun y => decide (y.1 = π) with
        | none => 0
        | some y => get (if b then y.2.2 else y.2.1) i x
      q := ⟨0, m, fun i => return i, fun π i x => return look false π i x, fun π i x => return look true π i x⟩
      s := (A.act q s D (.expose L)).val
    let some (π, g, _) := fams.head? | continue
    if D = π then continue
    let K := A.desk q s π D
    let show_ (w : String) (x : ℤ × ℤ) (h w' : ℤ × ℤ) : String := s!"{w}: seed {seed}, period {π}, date {D}, name {x.1}, exit {x.2}: {h}, true {w'}, first events {E.map fun v => (v.c, v.ins)}, points now {Z}"
    for i in [0, (m : ℤ)] do
      let L := (ints (n - 1) n).map fun j => (i, j)
      let hs := if i = 0 then [] else (K.frozen L).val
      for (x, h) in L.zip hs do
        froz := froz.add (decide ((h.val, h.site) = best g i x.2 ∧ hs.length = L.length)) fun _ => show_ "frozen" x (h.val, h.site) (best g i x.2)
      let W := L.map fun x => best f i x.2
      let hs := (K.points ((L.zip W).map fun x => ⟨i, x.1.2, x.2.2, x.2.2, [(x.2.2, x.2.2, get f i x.2.2 - get g i x.2.2)]⟩)).val
      for ((x, w), h) in (L.zip W).zip hs do
        thin := thin.add (decide ((h.val, h.site) = w ∧ hs.length = L.length)) fun _ => show_ "narrow" x (h.val, h.site) w
      IO.eprintln s!"@ {D} {i} {(← IO.monoMsNow) - t₀} ms"
      for (x, w) in if i = 0 && D = evs then (L.zip W).drop 1 else [] do
        let hs := (K.points [⟨i, x.2, i, x.2, runsOf (fun y => get f i y - get g i y) i x.2⟩]).val
        for h in hs do
          full := full.add (decide (h.val = w.1 ∧ get f i h.site + get M h.site x.2 = w.1)) fun _ => show_ "full" x (h.val, h.site) w
  IO.println s!"seed {seed}, n {n}, events {evs}, bad {bad}, families {fams.length}"
  IO.println (froz.show "frozen, lists")
  IO.println (thin.show "true, narrow sites")
  IO.println (full.show "true, full sites")
  (← IO.getStdout).flush

end RangeLIS.Curve.Ind.Comp.Try

/-- `n w evs m ex bad from to` -/
def main (a : List String) : IO Unit := do
  match a.map String.toNat! with
  | [n, w, evs, m, ex, bad, lo, hi] => for s in [lo : hi] do RangeLIS.Curve.Ind.Comp.Try.groupRun n w evs m ex bad s
  | _ => IO.println "n w evs m ex bad from to"
