import RangeLIS.Machine.BelowPlace
import RangeLIS.Machine.BelowAskKit

/-!
# The conditions of an assignment, 2: what a kit of small pieces must keep

`Ready σ K P N G T H b r₀ m M rd fix build edit apply shift`: the conditions of the six operations of a kit hold at all arguments that a route gives them. `P k r`, `N k v`: a vector, a name after at most `k` changes, here with
`k ≤ M`; `G k g`, `T k t`: a version, a ticket after at most `k` edits (`Meter`, `Waves` in `BelowHalf/SizeRoute.lean`, `SizeHighLine.lean`). Heights are at most `H`, the ends of a wave at most `b`.
Reading and changing (`kit`) is `KitSafe` of `BelowAskKit.lean`, the same as for a query. New here are `build` and `edit`. `M` is larger than `m`: a sweep and the private copy of a query change a strand more often than there are phases.

With this the conditions of the routes hold for ANY kit: `BelowRoute.lean`. That the kit of the program is `Ready` is `kit_ready` (`BelowEvent.lean`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowSafe

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Route WaveLIS

variable {ρ γ τ ν : Type}

/-- **The conditions of a kit.** -/
structure Ready (σ : Setting) (K : Kit ρ γ τ ν) (P : ℕ → ρ → Prop) (N : ℕ → ν → Prop) (G : ℕ → γ → Prop) (T : ℕ → τ → Prop) (H b : ℤ) (r₀ m M : ℕ) (rd : ρ → ℤ → Prop) (fix : ρ → Wave → Prop)
    (build : Route.Frame → List (ℤ × ρ) → List Point → Prop) (edit : γ → Point → Bool → Prop) (apply : τ → ν → Prop) (shift : γ → ν → Wave → Prop) : Prop where
  meter : Meter K P N G T H r₀ m
  le : m ≤ M
  kit : ∃ V, Below.Ask.KitSafe σ K P N G T b V M rd fix apply shift
  build : ∀ {F ins Z}, Fits H F Z → ins.length ≤ r₀ → (∀ p ∈ ins, |p.1| ≤ H ∧ P m p.2) → build F ins Z
  edit : ∀ {k g} {z : Point} (up : Bool), k < m → G k g → |z.1| ≤ H → |z.2| ≤ H → edit g z up

section
variable {σ : Setting} {K : Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : ℕ → γ → Prop} {T : ℕ → τ → Prop} {H b : ℤ} {r₀ m M k : ℕ}
  {rd : ρ → ℤ → Prop} {fix : ρ → Wave → Prop} {build : Route.Frame → List (ℤ × ρ) → List Point → Prop} {edit : γ → Point → Bool → Prop} {apply : τ → ν → Prop} {shift : γ → ν → Wave → Prop}

theorem Ready.waves (R : Ready σ K P N G T H b r₀ m M rd fix build edit apply shift) (hk : k ≤ M) : Waves K N G T b k := by
  obtain ⟨_, A⟩ := R.kit; exact A.waves hk

theorem Ready.read (R : Ready σ K P N G T H b r₀ m M rd fix build edit apply shift) (hk : k ≤ M) {r : ρ} (h : P k r) {t : ℤ} (ht : |t| ≤ BlocksSafe.Far σ) : rd r t := by
  obtain ⟨_, A⟩ := R.kit; exact A.rd hk h ht

end

end RangeLIS.Machine.BelowSafe
