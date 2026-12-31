import Tests.Short.QueryCostTest

/-!
# Mutants of the program of lem:query that do polynomially more work

They give right answers.  Each must be refused by the bounds of `QueryCostTest.lean` at two sizes, with an excess that grows; else this file does not compile.

| mutant | extra work |
|---|---|
| `eager` | all selectors are built anew at every event, and not after `ℓ_*` of them |
| `layers` | a question walks over the layers of all terms, and not over those of the one term of the pair |
| `views` | a question reads the term in the views of all saves of the life, and not in those since the selectors were built |
-/

set_option autoImplicit false

namespace RangeLIS.Short.Query.CostTest

open Steps Test
open RangeLIS.Curve.Text (L)

def eager : More where
  act ℓ _ view q s c := match c with
    | .event _ => do
      let js ← (view s).all
      let _ ← scanT q.n ℓ 0 true (view s) (view s) js .nil
      return ()
    | _ => return ()

/-- The question to the term `j` with the pair moved into its rectangle. -/
def otherT {σ : Type} (ℓ : ℕ) (view : σ → GView) (q : St σ) (V : GView) (x z : ℤ) : List ℕ → Steps Unit
  | [] => do tick; return ()
  | j :: js => do
    tick
    let o ← V.term j
    match o with
    | some ⟨t, _, .high ls, _, _, _⟩ => do
      let r ← q.tab.getT (2 * L q.n) (corner q.n t)
      match r with
      | some r => do
        let H ← gatherT view j (q.count - r.born) q.hist
        let _ ← bestLayerT ℓ (2 * L q.n) t (max t.X₀ (min x t.X₁)) (max t.C₀ (min z t.C₁)) ls r.lays H
        otherT ℓ view q V x z js
      | none => otherT ℓ view q V x z js
    | _ => otherT ℓ view q V x z js

def layers : More where
  ask ℓ _ view q _ s x z := do
    let js ← (view s).all
    otherT ℓ view q (view s) x z js

def views : More where
  ask _ _ view _ all s x z := do
    let js ← (view s).ends z
    let o ← findT (view s) x js
    match o with
    | some (j, _) => do
      let _ ← gatherT view j all.length all
      return ()
    | none => return ()

def refuse (name : String) (q q' : Bill) (f : Bill → ℕ) : IO Unit := do
  IO.println s!"{name}: {q.show}\n  {q'.show}"
  if q.refused = 0 ∨ q'.refused = 0 then throw (IO.userError s!"MUTANT {name} IS ACCEPTED")
  if 2 * f q' < 3 * f q ∨ f q = 0 then throw (IO.userError s!"MUTANT {name}: the excess does not grow")

#eval refuse "eager" (bill eager 2 16 2 1 6 1) (bill eager 3 32 2 1 6 2) (·.event)
#eval refuse "layers" (bill layers 2 16 2 1 6 1) (bill layers 4 32 2 1 6 2) (·.ask)
#eval refuse "views" (bill views 2 16 2 1 24 1) (bill views 2 16 2 1 60 1) (·.ask)

end RangeLIS.Short.Query.CostTest
