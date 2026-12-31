import RangeLIS.PaperText.FWholeHist

/-!
# The rectangles of the text as structures for the whole algorithm: the programs

`highW`: a high rectangle: the layers from the points of the rectangle, and for each layer the two routes (`twoT`); an event goes to both routes of each layer (`twoEv`); a query is the best offer of all pivots (`askTwo`).
`lowW`: a low rectangle: the division into main pieces, both routes, `Save` (`lowT`), the events (`eventL`), `LowQuery` (`queryT`).
Both get the points of the rectangle from the program for the partition.
`AllAt`: a list of structures with one account.  `kit_unit`: the price of an operation is polylogarithmic.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf (layersS Entry)
open RangeLIS.BelowHalf.Route (Kit four four_eq)
open RangeLIS.BelowHalf.Piece (pieceOps innerK)
open RangeLIS.BelowHalf.Frame (Env TermOps Ctx unit tool_price toolC words_le scale_le)
open RangeLIS.BelowHalf.Odds (gridN)
open RangeLIS.BelowHalf.Scale (side)
open RangeLIS.PivotAlg (lg)
open DynLIS.CubeOuter (Price)

/-- The small pieces of the text, of size `S = R⁴`. -/
def kitW (env : Env) := kitL (gridN env.n) (four env.R) env.ws

/-- "a query is the best offer of all pivots" of all layers. -/
def askRows {ρ γ τ ν : Type} (K : Kit ρ γ τ ν) (Y x z : ℤ) : List (TPair ρ γ ν) → ℤ → Steps ℤ
  | [], m => do tick; return m
  | p :: ps, m => do
    tick
    let r ← askTwo K Y x z p m
    askRows K Y x z ps r

/-- **A high rectangle.**  The state is its span and the two routes of each layer. -/
def highW : TermOps where
  State := (ℤ × ℤ) × List (TPair Twin VerT NmT)
  build env e := do
    let L ← layersS env.B env.ws e.pts
    let rows ← traverseL (fun vs => twoT (kitW env) (staticT (gridN env.n)) (2 * env.R) (four env.R) ((2 * env.n : ℕ) : ℤ) e.term.l e.term.w ((env.X : ℕ) : ℤ) vs e.pts) L.2
    return ((e.term.l, e.term.w), rows)
  edit env s z up := do
    let rows ← traverseL (fun p => twoEv (kitW env) (four env.R) ((2 * env.n : ℕ) : ℤ) s.1.1 s.1.2 ((env.X : ℕ) : ℤ) p z up) s.2
    return (s.1, rows)
  ask env s x z := askRows (kitW env) ((2 * env.n : ℕ) : ℤ) x z s.2 0

/-- **A low rectangle.**  `G = R³` events between two dates of `Save`; `μ` is the first end. -/
def lowW : TermOps where
  State := LowData × TLow Twin VerT TktT NmT
  build env e := lowT (kitW env) (staticT (gridN env.n)) (2 * env.R) (four env.R) (env.R * env.R * env.R) ((env.X : ℕ) : ℤ) ((2 * env.n : ℕ) : ℤ) e.term.l e.term.v e.term.w e.pts
  edit env s z up := do
    let L ← eventL (kitW env) s.1 s.2 ⟨z, up⟩
    return (s.1, L)
  ask env s x z := queryT (kitW env) s.1.x₁ s.2 x z

/-! ### The programs belong to the run -/

variable {a c : ℕ}

theorem kitW_eq (C : Ctx a c) : kitW C.env = kitT (gridN C.n) (side C.n ^ 4) (chiOf C.ws) := by
  unfold kitW
  rw [ofFn_chi, four_eq]; rfl

/-- **The price of an operation is a power of `log n`**, and so is the number of layers. -/
theorem kit_unit (Pr : Price) (a c : ℕ) : ∃ K e : ℕ, ∀ C : Ctx a c, kitPrice Pr (gridN C.n) C.ws.length ≤ unit K e C.n ∧ C.ws.length + 1 ≤ unit K e C.n := by
  refine ⟨2 * toolC rootPrice.1 Pr (32 * (2 * a + c + 12) + 1), rootPrice.1.e + Pr.e + 2, fun C => ?_⟩
  obtain ⟨h1, -, h3, h4⟩ := tool_price rootPrice.1 Pr (words_le C)
  have e : unit (2 * toolC rootPrice.1 Pr (32 * (2 * a + c + 12) + 1)) (rootPrice.1.e + Pr.e + 2) C.n = 2 * unit (toolC rootPrice.1 Pr (32 * (2 * a + c + 12) + 1)) (rootPrice.1.e + Pr.e + 2) C.n := by unfold unit; ring
  rw [e]
  exact ⟨by unfold kitPrice; omega, by omega⟩

/-! ### A list of structures with one account -/

/-- The structures `bs` belong to `as`, and `φ` is the sum of their accounts. -/
inductive AllAt {α β : Type} (A : α → β → ℕ → Prop) : List α → List β → ℕ → Prop
  | nil : AllAt A [] [] 0
  | cons {x : α} {y : β} {xs : List α} {ys : List β} {φ ψ : ℕ} : A x y φ → AllAt A xs ys ψ → AllAt A (x :: xs) (y :: ys) (φ + ψ)

namespace AllAt
variable {α β : Type} {A A' : α → β → ℕ → Prop}

theorem build {f : α → β} : ∀ {l : List α}, (∀ x ∈ l, A x (f x) 0) → AllAt A l (l.map f) 0
  | [], _ => .nil
  | x :: _, h => .cons (φ := 0) (ψ := 0) (h x List.mem_cons_self) (build fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem keep : ∀ {l : List α} {bs : List β} {φ : ℕ}, (∀ x ∈ l, ∀ y ψ, A x y ψ → ∃ ψ' ≤ ψ, A' x y ψ') → AllAt A l bs φ → ∃ φ' ≤ φ, AllAt A' l bs φ'
  | [], _, _, _, .nil => ⟨0, le_rfl, .nil⟩
  | _ :: _, _ :: _, _, h, .cons h1 h2 => by
    obtain ⟨ψ₁, a1, a2⟩ := h _ List.mem_cons_self _ _ h1
    obtain ⟨ψ₂, b1, b2⟩ := keep (fun x hx => h x (List.mem_cons_of_mem _ hx)) h2
    exact ⟨ψ₁ + ψ₂, by omega, .cons a2 b2⟩

theorem edit {g : β → Steps β} {k : ℕ} : ∀ {l : List α} {bs : List β} {φ : ℕ}, (∀ x ∈ l, ∀ y ψ, A x y ψ → ∃ ψ', A' x (g y).val ψ' ∧ (g y).cost + ψ' ≤ ψ + k) → AllAt A l bs φ →
    ∃ φ', AllAt A' l (traverseL g bs).val φ' ∧ (traverseL g bs).cost + φ' ≤ φ + (k + 1) * l.length + 1
  | _, _, _, _, .nil => ⟨0, by simp only [val_traverseL]; exact .nil, by simp [traverseL]⟩
  | _ :: xs, y :: _, _, h, .cons h1 h2 => by
    obtain ⟨ψ₁, a1, a2⟩ := h _ List.mem_cons_self _ _ h1
    obtain ⟨ψ₂, b1, b2⟩ := edit (g := g) (k := k) (fun x hx => h x (List.mem_cons_of_mem _ hx)) h2
    refine ⟨ψ₁ + ψ₂, ?_, ?_⟩
    · simp only [val_traverseL, List.map_cons] at b1 ⊢; exact .cons a1 b1
    · simp only [traverseL, cost_bind, cost_tick, cost_pure, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

end AllAt

end RangeLIS.PaperText.Below
