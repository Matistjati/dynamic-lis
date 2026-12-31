module

public import Tests.Lib.BelowLiveCases
public import Tests.Lib.BelowMeetCases
public meta import Tests.Lib.BelowLiveCases
public meta import Tests.Lib.BelowMeetCases

/-!
# Part 5: `edit` with planted errors, and all small cases (used by `Tests/BelowLive.lean`, `Tests/BelowLiveLong.lean`)

* Random sequences on strips of a grid (`runMany`), with a count of how often each case occurs.
* `short`: for **every** matrix, mask and interval of the weights of `BelowMeetCases.lean`, a sequence of four events: mask, weights, mask back, weights back, and the
  same beginning with the weights. These masks need not come from a grid.
* `wrong k`: the same program with one defect. Each must be noticed; printed is the first sequence that notices it.
* All runs fail if a sequence is wrong (`checkShort`, `runMany`) or if the defect is not noticed (`notice`).
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Dual.Cases

open Steps Store

/-! ### Wrong variants -/

/-- `edit` with the defect `k`; with `k = 0` it is `edit`. -/
def wrong (k : ℕ) : Prog := fun B M M' R E₀ => do
  let E : Event := if k = 13 then { E₀ with cols := fun x => do let a ← E₀.cols x; return if a.1 < a.2 then a else (B.lo, B.lo) } else E₀
  let c : ℤ := if E.up then 1 else -1
  let J ← if k = 8 ∧ E.up then (do
      -- only the first old winner decides
      let r ← gains B.x0 B.x1 (fun x => do let r ← ask B M R x; return (r.2.1, r.2.1)) E.cols
      pure r) else changed B M R E
  let G ← R.G.add B.G J.1 J.2 c
  let old := ends B M R
  let E' : Event := if k = 4 then { E with hull := fun l h => return (l, h) } else E
  let new := if k = 7 then fresh B M' (R.G.get B.G) (R.u.get B.u) E J else fresh B M' (G.get B.G) (R.u.get B.u) E J
  let low := if E.up then old else new
  let high := if E.up then new else old
  let low' := if k = 1 then high else low
  let high' := if k = 12 then low else high
  let d₁ ← if k = 9 then pure (B.lo + 1, B.lo) else meets B low' E' B.x0 (J.1 - 1)
  let d₂ ← if k = 10 then pure (B.lo + 1, B.lo) else meets B low' E' (J.2 + 1) B.x1
  let two := if k = 3 then (fun C (v : Vec) (r s : ℤ × ℤ) c => do let v' ← v.add C r.1 r.2 c; v'.add C s.1 s.2 c) else addTwo
  let z ← two B.z R.z d₁ d₂ (-c)
  let e₁ ← if J.1 ≤ J.2 then below B high' E J.1 J.2 else pure (B.lo + 1, B.lo)
  let e₂ ← if J.1 ≤ J.2 ∧ k ≠ 11 then above B high' E J.1 J.2 else pure (B.lo + 1, B.lo)
  let z ← two B.z z e₁ e₂ c
  let es : List ℕ := [0, 3, 4, 7, 1, 2, 5, 6]
  let es := if k = 5 then es.take 4 else if k = 6 then es.drop 4 else es
  let u ← if k = 2 then pure R.u else place B (moved new (R.u.get B.u)) (candidate E J) R.u es
  match E.wt with
  | none => return (⟨R.b, G, u, z⟩, J)
  | some w =>
    let b ← R.b.add B.b w.1 w.2 c
    let z ← z.add B.z w.1 w.2 (-c)
    return (⟨b, G, u, z⟩, J)

def names : List String := ["none", "meets with the higher state", "witness not moved", "overlap added twice", "no trim to nonempty mask rows",
  "only the ends of J and of the mask row as witness values", "only the arguments next to them as witness values", "new ends from the old maxima", "only the first old winner decides a gain",
  "no rows before J", "no rows after J", "no test above the mask", "below, above with the lower state", "empty slices of the mask with ends at the first row"]

/-! ### Short sequences for every small case -/

/-- For every case and every interval of the weights, thinned out to one in `thin`. Returns the counters, the number of sequences and the wrong ones. -/
def short (P : Prog) (m n thin : ℕ) (stop : Bool) (c₀ : Count := []) : IO (Count × ℕ × ℕ) := do
  let st ← IO.mkRef (c₀, 0, 0, 0)
  Meet.Tests.forCases m n true fun c => do
    let w : World := ⟨m, n, c.adm⟩
    let hi : Tab := (w.rows.flatMap fun z => w.cols.map fun x => c.highM z x).toArray
    let b : Tab := (w.rows.map fun _ => (0 : ℤ)).toArray
    for a in w.rows do for e in rng a (m - 1) do for up in [true, false] do
      let (cs, k, t, bad) ← st.get
      if stop ∧ bad > 0 then return
      if k % thin ≠ 0 then st.set (cs, k + 1, t, bad) else
        let E := Ed.weight up a e
        let E' := Ed.weight (!up) a e
        let es := if k / thin % 2 = 0 then [.matrix true hi, E, .matrix false c.M, E'] else [E, .matrix true hi, E', .matrix false c.M]
        let (cs, _, ok) := play P w b c.M es cs
        st.set (cs, k + 1, t + 1, if ok then bad else bad + 1)
  let (cs, _, t, bad) ← st.get
  return (cs, t, bad)

def checkShort (m n thin : ℕ) (c₀ : Count) : IO Count := do
  let (cs, t, bad) ← short edit m n thin false c₀
  IO.println s!"{m} rows, {n} arguments, one in {thin}: {t} sequences of four events, {bad} wrong"
  unless bad == 0 && 0 < t do throw <| IO.userError s!"{bad} sequences wrong"
  return cs

/-- How many sequences until the defect is noticed; fails if it is not. -/
def notice (k : ℕ) : IO Unit := do
  let mut r := ""
  for (m, n, thin) in [(2, 3, 7), (3, 2, 29), (3, 3, 401)] do
    if r == "" then
      let (_, t, bad) ← short (wrong k) m n thin true
      if bad > 0 then r := s!"noticed by sequence {t} of {m} x {n}"
  if r == "" then throw <| IO.userError s!"NOT NOTICED: {k} ({names.getD k ""})"
  IO.println s!"{k} ({names.getD k ""}): {r}"

end RangeLIS.BelowHalf.Dual.Cases
