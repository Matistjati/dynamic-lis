import RangeLIS.Short.QueryDefs
import Tests.Short.LegRunToys

/-!
# lem:query, tests: a toy group with high terms

`highToy`: the grid is cut as in `toyGroup`; a crossing is a high term with two layers of random pivots, with extended legs by brute force; `old` belongs to the last save, `diff` is exact, `flat` is right only after `finish` (as in the contract).  New names: at an event an ordinary term instead of a high one (a suspension), at `finish` and at `renew` high terms with new pivots.
The layers need not be dense: **the answer is compared with the largest offer of the layers at the present date**, by brute force; and with the score itself if a layer hits.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Query.Test

open Steps Toy
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve (Screen Box)
open RangeLIS.Curve.Ind (Place Seed)
open Pass (Term)

def next (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2 ^ 31
def draw (s k : ℕ) : ℕ := (s / 2 ^ 12) % k

structure HTerm where
  j : ℕ
  t : Term
  leaf : Bool
  /-- no layers: ordinary -/
  lays : List (Array PaperText.Below.Pt)

structure HSt where
  G : Given
  (old now : List PaperText.Below.Pt)
  terms : List HTerm
  next' : ℕ
  s : ℕ
  fin : Bool

/-- A chain of pivots: heights `X₀ + 1 … C₁`, some left out, slots that do not increase. -/
def chain (s : ℕ) (I : Place) (t : Term) : Array PaperText.Below.Pt := Id.run do
  let mut s := s
  let mut r : Array PaperText.Below.Pt := #[]
  let mut slot := I.b
  for h in ints (t.X₀ + 1) t.C₁ do
    s := next s
    if draw s 5 ≠ 0 then
      s := next s
      r := r.push (slot, h)
      if draw s 2 = 0 then slot := max I.a (slot - (draw (next s) 5 : ℕ))
  return r

def fleg (n : ℕ) (Z : List PaperText.Below.Pt) (a : ℤ) (ps : Array PaperText.Below.Pt) (x p : ℤ) : ℤ :=
  let v := ps.getD (p - 1).toNat (0, 0)
  if x ≤ v.2 then Toy.lis Z a x v.1 v.2 else -Om n * (x - v.2)
def sleg (n : ℕ) (Z : List PaperText.Below.Pt) (b : ℤ) (ps : Array PaperText.Below.Pt) (p z : ℤ) : ℤ := leg n Z b (ps.getD (p - 1).toNat (0, 0)) z

def toTerm (s : HSt) (h : HTerm) : TermView :=
  let I := s.G.I
  let n := s.G.sd.n
  ⟨h.t, h.leaf, if h.lays.isEmpty then .ord (sideOf (tr n s.old I.a I.b) (tr n s.now I.a I.b) s.fin)
    else .high (h.lays.map fun ps => ⟨ps, sideOf (fleg n s.old I.a ps) (fleg n s.now I.a ps) s.fin, sideOf (sleg n s.old I.b ps) (sleg n s.now I.b ps) s.fin⟩), [], 1, 0⟩

def hView (s : HSt) : GView :=
  let some? := fun (p : HTerm → Bool) => (s.terms.filter p).map HTerm.j
  ⟨return some? fun _ => true, fun j => return (s.terms.find? fun t => t.j = j).map (toTerm s),
   fun z => return some? fun t => decide (t.t.C₀ ≤ z ∧ z ≤ t.t.C₁), fun x => return some? fun t => decide (t.t.X₀ ≤ x ∧ x ≤ t.t.X₁),
   return some? fun _ => true, sideOf (fun _ _ => 0) (fun _ _ => 0) s.fin⟩

def dress (I : Place) (s j : ℕ) (l : List (ℕ × Term × Bool)) : List HTerm :=
  l.zipIdx.map fun x => ⟨j + x.2, x.1.2.1, x.1.2.2, if x.1.2.2 then [] else [chain (next (s + 31 * x.2)) I x.1.2.1, chain (next (s + 57 * x.2 + 7)) I x.1.2.1]⟩

/-- One high term gets a new name and new pivots (`some seed`), or is made ordinary (`none`). -/
def swap (st : HSt) (i : ℕ) (seed : Option ℕ) : HSt × List ℕ := match st.terms[i]? with
  | some h => if h.lays.isEmpty then (st, []) else
    let h' : HTerm := { h with j := st.next', lays := match seed with | some s => [chain s st.G.I h.t, chain (next (s + 5)) st.G.I h.t] | none => [] }
    ({ st with terms := st.terms.set i h', next' := st.next' + 1 }, [st.next'])
  | none => (st, [])

def highToy (depth : ℕ) : GMaker where
  State := HSt
  birth G := do
    let l := cutTerms 0 G.I.d G.I.e depth
    return ⟨G, G.Z, G.Z, dress G.I (G.Z.length + 77 * G.I.D₀) 0 l, l.length, 5 + G.Z.length + 77 * G.I.D₀, false⟩
  act st _ c :=
    let s := next st.s
    let st := { st with s := s }
    match c with
    | .event v =>
      let st := { st with now := put st.now v, fin := false }
      return if draw s 9 = 0 then swap st (draw (next s) 5) none else (st, [])
    | .finish => return (if draw s 4 = 0 then swap { st with fin := true } (draw (next s) 4) (some s) else ({ st with fin := true }, []))
    | .renew =>
      let st := { st with old := st.now, fin := false }
      return if draw s 4 = 0 then swap st (draw (next s) 4) (some (next (s + 1))) else (st, [])
  view := hView

/-! ### Counters -/

structure Count where
  runs : ℕ := 0
  wrong : ℕ := 0
  asks : ℕ := 0
  same : ℕ := 0
  one : ℕ := 0
  whole : ℕ := 0
  cut : ℕ := 0
  ord : ℕ := 0
  small : ℕ := 0
  large : ℕ := 0
  hit : ℕ := 0
  hist : ℕ := 0
  fresh : ℕ := 0
  rebuilt : ℕ := 0
  born : ℕ := 0
  empty : ℕ := 0
deriving Repr

def offers (n : ℕ) (I : Place) (Z : List PaperText.Below.Pt) (h : HTerm) (x z : ℤ) : List ℤ := h.lays.flatMap fun ps =>
  (ints 1 ps.size).filterMap fun p => let v := (ps.getD (p - 1).toNat (0, 0)).2
    if x ≤ v ∧ v ≤ z then some (fleg n Z I.a ps x p + sleg n Z I.b ps p z) else none

end RangeLIS.Short.Query.Test
