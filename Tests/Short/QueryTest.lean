import Tests.Short.QueryToys

/-!
# lem:query, tests: the runs

`run A bad n X S D m seed`: an epoch of `m` events with a save after each `D`-th one, as in `rootOf`; after each event all pairs `0 ≤ x ≤ z ≤ n`.  `bad`: the error that is planted.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Query.Test

open Steps Toy
open RangeLIS.PaperText.Below (Ev)

/-- `lost`: the finished periods are forgotten; `late`: no record for new terms; `stay`: a save without `finish` in the history. -/
inductive Bad
  | none | lost | late | stay
deriving DecidableEq

def spoil (b : Bad) (A : GMaker) : Asker A :=
  let Q := theAsker A
  { Q with act := fun q s s' D c => match b, c with
      | .lost, .finish => do let q : St A.State ← Q.act q s s' D c; return { q with hist := q.hist.map fun _ => s }
      | .late, .finish => do let q' : St A.State ← Q.act q s s' D c; return { q' with tab := q.tab }
      | .late, .renew => do let q' : St A.State ← Q.act q s s' D c; return if q'.cnt = 0 then q' else { q' with tab := q.tab }
      | .stay, .finish => return q
      | _, _ => Q.act q s s' D c }

def run (depth : ℕ) (b : Bad) (n X S D m seed : ℕ) : Count := Id.run do
  let A := highToy depth
  let Q := spoil b A
  let mut c : Count := { runs := 1 }
  let mut s := next (next (seed * 7919 + 1))
  let mut now : List PaperText.Below.Pt := []
  for i in List.range X do
    s := next s
    let h : ℤ := 1 + (draw s n : ℕ)
    s := next s
    if draw s 5 ≠ 0 ∧ now.all (fun c => c.2 ≠ h) then now := now ++ [(((1 + i : ℕ) : ℤ), h)]
  let G : Given := ⟨⟨S, 2, 3⟩, ⟨X, n, #[]⟩, ⟨false, 0, X, 0, n, seed % 5⟩, now, [], 0, 0, 0⟩
  let mut g : A.State := (A.birth G).val
  let mut q : Q.State := (Q.birth G g).val
  let mut D' := seed % 5
  for i in List.range (m + 1) do
    if 0 < i then
      s := next s
      let slot : ℤ := 1 + (draw s X : ℕ)
      s := next s
      let h : ℤ := 1 + (draw s n : ℕ)
      let v : Ev := match now.find? fun c => c.1 = slot with
        | some c => ⟨c, false⟩
        | none => match now.find? fun c => c.2 = h with
          | some c => ⟨c, false⟩
          | none => ⟨(slot, h), true⟩
      now := put now v
      D' := D' + 1
      for cmd in (Cmd.event v) :: (if i % D = 0 then [Cmd.finish, Cmd.renew] else []) do
        let r := (A.act g D' cmd).val
        let q' : St A.State := (Q.act q g r.1 D' cmd).val
        if cmd.isRenew = true ∧ q'.cnt = 0 then c := { c with rebuilt := c.rebuilt + 1 }
        c := { c with born := c.born + if cmd.event?.isSome then 0 else r.2.length }
        g := r.1
        q := q'
    let st : HSt := g
    let q' : St A.State := q
    if now.isEmpty then c := { c with empty := c.empty + 1 }
    for z in ints 0 n do
      for x in ints 0 z do
        let r := (Q.ask q g x z).val
        let t := Toy.lis now 0 x X z
        c := { c with asks := c.asks + 1, same := c.same + if x = z then 1 else 0, one := c.one + if i = 1 then 1 else 0, fresh := c.fresh + if 0 < i ∧ i % D = 0 then 1 else 0,
                      whole := c.whole + if x = 0 ∧ z = n then 1 else 0, hist := c.hist + if q'.hist.isEmpty then 0 else 1 }
        match st.terms.find? fun h => h.t.X₀ ≤ x ∧ x ≤ h.t.X₁ ∧ h.t.C₀ ≤ z ∧ z ≤ h.t.C₁ with
        | none => c := { c with wrong := c.wrong + 1 }
        | some h =>
          if x = h.t.X₀ ∨ x = h.t.X₁ ∨ z = h.t.C₀ ∨ z = h.t.C₁ then c := { c with cut := c.cut + 1 }
          if h.lays.isEmpty then c := { c with ord := c.ord + 1, wrong := c.wrong + if r = t then 0 else 1 }
          else
            let o := (offers n G.I now h x z).foldl max (-1)
            let big := h.lays.any fun ps => q'.ℓ < ps.size
            c := { c with large := c.large + if big then 1 else 0, small := c.small + if big then 0 else 1, hit := c.hit + if o = t then 1 else 0,
                          wrong := c.wrong + if r = (if o < 0 then 0 else o) ∧ o ≤ t then 0 else 1 }
  return c

def add (a b : Count) : Count := ⟨a.runs + b.runs, a.wrong + b.wrong, a.asks + b.asks, a.same + b.same, a.one + b.one, a.whole + b.whole, a.cut + b.cut, a.ord + b.ord, a.small + b.small, a.large + b.large,
  a.hit + b.hit, a.hist + b.hist, a.fresh + b.fresh, a.rebuilt + b.rebuilt, a.born + b.born, a.empty + b.empty⟩

/-- Different sizes: `n = 1 … 8`, `ℓ_* = 1 … 3`, periods of 1 to 3 events, depths 1 to 3 of the cuts. -/
def some' (b : Bad) (s c : ℕ) : Count := (List.range c).foldl (fun a i =>
  let k := s + i
  let n := 1 + k % 8
  add a (run (1 + k % 3) b n (n + 1 + k % 3) (max 1 (n / (1 + 3 * (k / 8 % 3)))) (1 + k / 3 % 3) 9 k)) {}

end RangeLIS.Short.Query.Test
