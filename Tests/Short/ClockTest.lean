import RangeLIS.Short.ClockDefs

/-! # Tests of the clock on small numbers, with the paper's rule and with mutants -/
set_option autoImplicit false
namespace RangeLIS.Short.Clock.Test
open RangeLIS.PaperText.Below (Ev)

def rnd (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2147483648

/-- Random toggles: the column `c` appears with a free height near a wish, or disappears. -/
def events (n X : ℕ) (mode : ℕ) : ℕ → ℕ → List PaperText.Below.Pt → List Ev
  | 0, _, _ => []
  | m + 1, s, P =>
    let s₁ := rnd s; let s₂ := rnd s₁
    let c : ℤ := (if mode = 0 then s₁ / 64 % X else if mode = 1 then 3 + s₁ / 64 % 4 else s₁ / 64 % (X / 2 ^ (s₂ / 64 % 5) + 1) % X : ℕ) + 1
    match P.find? (fun p => p.1 = c) with
    | some p => ⟨p, false⟩ :: events n X mode m s₂ (P.erase p)
    | none =>
      let w := s₂ / 64 % n
      match (List.range n).find? (fun i => ¬ P.any fun p => p.2 = ((w + i) % n + 1 : ℕ)) with
      | some i => let p : PaperText.Below.Pt := (c, ((w + i) % n + 1 : ℕ)); ⟨p, true⟩ :: events n X mode m s₂ (p :: P)
      | none => events n X mode m s₂ P

def cmds (D : ℕ) (es : List Ev) : List (ℕ × Cmd) := (es.zipIdx 1).flatMap fun x => (x.2, Cmd.event x.1) :: if x.2 % D = 0 then [(x.2, .finish), (x.2, .renew)] else []

def points (n : ℕ) (s : ℕ) : List PaperText.Below.Pt := (List.range n).map fun (i : ℕ) => ((i + 1 : ℕ), (((i * (2 * (s % 7) + 3) + s) % n + 1 : ℕ) : ℤ))

def world (n S g D m mode s : ℕ) (src : List PaperText.Below.Pt) : Life :=
  let Z := (points n s).filter fun c => c.1 % 4 ≠ 0
  ⟨⟨⟨S, g, 3⟩, ⟨n, n, #[]⟩, ⟨false, 0, n, 0, n, 0⟩, Z, src, 0, 0, 0⟩, cmds D (events n n mode m s Z), m⟩

def crossSizes (s : State) : ℕ := (s.parts.map fun U => if U.kind = .cross then U.G.x else 0).sum

/-- (over age, unpaid suspensions, `100 · money / (S · events)`, sweeps, sizes of crossings, structures of lem:fixed, jobs) -/
def report (R : Rule) (u : ℕ) (r : Life) : List ℕ :=
  let s := clock R r r.cs.length
  let J := s.jobs r.now
  let b₀ := (((State.birth r.G).jobs 0).map Job.money).sum
  let fx := J.filter fun j => j.kind = .fixTrans ∨ j.kind = .fixLeg
  [(J.filter fun j => j.kind ≠ .fixTrans ∧ j.kind ≠ .fixLeg ∧ u * j.life.G.x < j.life.events j.len).length, (fx.filter fun j => j.life.events j.len = 0).length,
   100 * ((J.map Job.money).sum - b₀) / (r.G.N.S * r.events r.cs.length), (J.map Job.sweep).sum, crossSizes s, fx.length, J.length]

def u := 4
def never : Rule := ⟨fun _ _ => false, fun _ _ => false⟩
def always : Rule := ⟨(paper u).expire, fun _ _ => true⟩
#eval (List.range 6).map fun i => report (paper u) u (world 128 4 2 32 200 (i % 3) (i + 5) (if i < 3 then [] else [(9, 3), (4, 60)]))
#eval (List.range 3).map fun i => report never u (world 128 4 2 32 200 (i % 3) (i + 5) [])
#eval (List.range 3).map fun i => report always u (world 128 4 2 4 200 (i % 3) (i + 5) [])
#eval (List.range 3).map fun i => report (paper u) u (world 128 4 2 4 200 (i % 3) (i + 5) [])
#eval (List.range 3).map fun i => report (paper u) u (world 128 4 2 1 200 (i % 3) (i + 5) [])

def compare (S g R m mode s : ℕ) : List ℕ :=
  let n := S * S * R
  let r := world n S g (g * g * R) m mode s []
  let ℓ := Nat.log 2 n + 1
  let ρ := 4 * (ℓ + 1)
  let fee := (ℓ + 2) * (S + (20 + 6 * ρ) * S + ρ)
  let money := fun k => (((clock (paper S) r k).jobs 0).map Job.money).sum
  let b₀ := money 0
  let K := r.cs.length
  let sw := (((clock (paper S) r K).jobs 0).map Job.sweep).sum
  [(money K - b₀) / (r.events K * S), 1000 * (money K - b₀) / (r.events K * fee),
   ((List.range 5).map fun i => let k := K * (i + 1) / 5; 1000 * (money k - b₀) / (r.events k * fee)).foldl max 0, r.renews K, sw, (2 * ℓ + 3) * (r.renews K * mass r K)]
#eval [(0, 1), (1, 2), (2, 3)].map fun x => compare 8 2 4 128 x.1 x.2
#eval [(0, 1), (1, 2), (2, 3)].map fun x => compare 4 2 8 128 x.1 x.2

end RangeLIS.Short.Clock.Test
