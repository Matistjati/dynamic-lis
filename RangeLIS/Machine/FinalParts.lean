import RangeLIS.Machine.FinalProg
import RangeLIS.Corridor.SizeClosed

/-!
# What the assembly of the final theorem needs

Four statements as definitions of propositions: `BuildSafeStmt`, `AssignSafeStmt`, `QuerySafeStmt` (the numbers fit) and `SpaceStmt` (memory between two operations). `FinalTime.lean` and `FinalSpace.lean` take
them as hypotheses. All four are proved: `buildSafe`, `assignSafe` in `SafeTop.lean`, `querySafe` in `SafeAskTop.lean`, `Space.spacePart` in `SpaceMain.lean`.

`Big σ n B E s`: the hypothesis about the numbers, for all four. It is generous: `σ.lim = 2 ^ (L / 2)`, and `2 ^ 20` times a product of powers is below `lim`; so `lim ^ 2 ≤ 2 ^ L`, and there is
room for all numbers that the programs make, which must be at most `2 ^ (L - 1)`. `s` is a bound for the number of all assignments (the numbers of the periods grow with it).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Top

open V RangeLIS.Corridor
open Final (Op Event Heap cell listOf)

/-- `n` cells, values of size at most `B`, the period `E`, at most `s` assignments; and the setting has room for them. -/
structure Big (σ : Setting) (n B E s : ℕ) : Prop where
  whole : σ.W = σ.L
  slow : σ.Slow 4
  lim : σ.lim = 2 ^ (σ.L / 2)
  one : 1 ≤ n
  pos : 1 ≤ E
  le : E ≤ n + 1
  room : 2 ^ 20 * ((n + 2) ^ 4 * Phi 153 n ^ 2 * (B + 2) * (s + 2)) ≤ σ.lim

/-- The assignments are in range: cells of the array, values of size at most `B`. -/
def OpsOk (n B : ℕ) (ops : List (ℕ × Option ℤ)) : Prop := ∀ o ∈ ops, o.1 < n ∧ ∀ y, o.2 = some y → |y| ≤ B

/-- The state after the assignments `ops`. -/
def stateOf (E : ℕ) (a₀ : _root_.RangeLIS.Arr) (ops : List (ℕ × Option ℤ)) : Worst.State corridor := Worst.run corridor (Wrap.fixed E) (Worst.phiS 149) a₀ ops

/-! ### The numbers fit -/

/-- **Part 1**: preprocessing. -/
def BuildSafeStmt : Prop := ∀ (σ : Setting) (n B E s : ℕ) (a₀ : _root_.RangeLIS.Arr), Big σ n B E s → a₀.length = n → (∀ y, some y ∈ a₀ → |y| ≤ B) → BuildSafe σ (some E) a₀

/-- **Part 2**: an assignment. `ops`: the assignments before. The conditions of the job (`renewT`) are inside `AssignSafe`. -/
def AssignSafeStmt : Prop := ∀ (σ : Setting) (n B E s : ℕ) (a₀ : _root_.RangeLIS.Arr) (ops : List (ℕ × Option ℤ)) (x : ℕ) (v : Option ℤ), Big σ n B E s → a₀.length = n →
  (∀ y, some y ∈ a₀ → |y| ≤ B) → OpsOk n B ops → ops.length < s → x < n → (∀ y, v = some y → |y| ≤ B) → AssignSafe σ (stateOf E a₀ ops) x v

/-- **Part 3**: a query. `l ≤ n` and `r < n` as in `Op.Ok`; `l > r` can occur. -/
def QuerySafeStmt : Prop := ∀ (σ : Setting) (n B E s : ℕ) (a₀ : _root_.RangeLIS.Arr) (ops : List (ℕ × Option ℤ)) (l r : ℕ), Big σ n B E s → a₀.length = n →
  (∀ y, some y ∈ a₀ → |y| ≤ B) → OpsOk n B ops → ops.length ≤ s → l ≤ n → r < n → QuerySafe σ (stateOf E a₀ ops) l r

/-! ### Space -/

/-- The bound for the pairs in use between two operations. -/
def between (L n E : ℕ) : ℕ := L * ((n + E + 1) * Phi 153 n)

/-- **Part 4**: memory between two operations. There is one constant `c` such that on every machine that matches a setting with room, for every array and policy in range: if `h`, `p`, `x` are the heap, the
program `prog` and the input after loading, `init` returns `d` with the heap `h'` (after some number `t₀` of steps, perhaps more than needed), and `es` are the next `s` operations on the heap,
each with at most `T` steps, then before every operation at most `c · between L n E` pairs can be reached from `prog` and the state (`Sim.RunB`; the bound `T` is only passed on).
`c` is a number below `10 ^ 36`, so that a machine with addresses knows how long they are. `Q` is a constant for `Room`; words of a thousand bits have room for `10 ^ 36`. -/
def SpaceStmt : Prop := ∃ c Q : ℕ, c ≤ 10 ^ 36 ∧ Q ≤ 10 ^ 36 ∧ ∀ (σ : Setting) (L : ℕ), Sim.Matches σ ⟨L, []⟩ → σ.Room Q → ∀ (n B E s : ℕ), Big σ n B E s →
  ∀ (a₀ : _root_.RangeLIS.Arr) (policy : List ℤ → Op), a₀.length = n → (∀ y, some y ∈ a₀ → |y| ≤ B) → (∀ seen, (policy seen).Ok n B) → init.Fits L → prog.Fits L →
    let (h, i) := init.load #[]
    let (h, p) := prog.load h
    let (h, x) := (Final.Tree.pair (listOf (a₀.map cell)) (.pair (.num B) (.num E))).load h
    ∀ (h' : Heap) (d : Final.Word) (t₀ T : ℕ) (es : List Event), Sim.RunsT ⟨L, []⟩ t₀ h i x h' d → Sim.RunT ⟨L, []⟩ p policy s h' d [] es → (∀ e ∈ es, e.time ≤ T) →
      Sim.RunB ⟨L, []⟩ p policy (c * between L n E) T s h' d [] es

end RangeLIS.Machine.Top
