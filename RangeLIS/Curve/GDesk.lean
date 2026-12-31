import RangeLIS.Curve.GStatements
import RangeLIS.Curve.SProgGood
import RangeLIS.Curve.OPhys

/-!
# One group: the desk (programs and statement; the proof is `deskGood` in `GDeskGood.lean`)

**Paper:** `lem:group-points`.

Source: P2 and the first half of P3; S5.

| field of `Pass.Desk` | program |
|---|---|
| `points` | `pointsT` on the terms at the date `t` |
| `frozen` | `frozenT` on the same terms |
| `before` | the parent's direct read of `G^u` |
| `screen` | S2 and S5 for the product of **two** factors: the frozen inputs, which do not change, and the raw group at the dates `u` and `t`.  Its paths are `frozenT` at the two dates, with the contacts as notes; its tests are none for the first factor and T5 for the second |

`Kit.b` is a logarithm that the state keeps: a desk is a value and cannot compute one.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.Curve.High (mx First)
open RangeLIS.Curve.Pass (Probe Hit Desk Row)
open DynLIS.CubeOuter (Price lg)

variable {σ τ : Type}

/-- What the desk of one group is made of. -/
structure Kit (σ τ : Type) where
  b : ℕ
  was : View σ τ
  now : View σ τ
  low : ℤ → Steps ℤ
  before : ℤ → ℤ → Steps ℤ
  test : List (Case (Notes ℕ)) → Steps (List Bool)

namespace Kit

variable (K : Kit σ τ) (B : ℕ)

/-- The numbers for at most `(2 ^ b) ^ B` events. -/
def nums : Nums := ⟨K.b + 2, K.b + 2, (B + 3) * K.b + 13⟩

/-- The paths of the two factors: the site of the least winner is the cut between them. -/
def pathT [Inhabited σ] (d : Bool) (L : List (ℤ × ℤ)) : Steps (List (List ℤ × List (Notes ℕ) × ℤ)) := do
  let A ← frozenT (K.nums B) (if d then K.now else K.was) K.low L
  let Z ← High.zipL L A
  mapL (fun x : (ℤ × ℤ) × Hit (Notes ℕ) => ([x.1.1, x.2.site, x.1.2], [[], x.2.note], x.2.val)) Z

/-- The first factor never fails. -/
def testT (k : ℕ) (L : List (Case (Notes ℕ))) : Steps (List Bool) := if k = 0 then mapL (fun _ => true) L else K.test L

def walker [Inhabited σ] : Walker (Notes ℕ) := ⟨K.pathT B, K.testT, K.low⟩

/-- **The desk.** -/
def desk [Inhabited σ] : Desk (Notes ℕ) := ⟨pointsT (K.nums B) K.now, frozenT (K.nums B) K.now K.low, K.before, prodScreen (K.walker B) 2 (K.b + 2)⟩

end Kit

/-- **The family belongs to the row**: the inputs at the cut `j`, frozen and at the date `t`. -/
structure Suits (Φ : Family) (R : Row) (j : ℕ) : Prop where
  names : Φ.a = R.a j ∧ Φ.n₁ = R.n₁ ∧ Φ.d = R.d ∧ Φ.e = R.e
  clip : ∀ i, Φ.Name i → Φ.l i = R.l i
  frozen : ∀ i x, (R.shape j).Feas i x → Φ.f₀ i x = R.F j false i x
  true_ : ∀ i x, (R.shape j).Feas i x → Φ.f₁ i x = R.F j true i x

/-- **Everything the desk is made from is right.**  `f`: the raw group at the two dates, as a factor of S2; `Note`: the right notes at the two dates; `c` events in between.  The two dates may have different continuations `Λ`, cells and layers. -/
structure Kit.Ready (K : Kit σ τ) (B : ℕ) (R : Row) (j : ℕ) (Φ₀ Φ : Family) (G₀ G : Stand σ τ) (f : Factor) (Note : Bool → ℤ → ℤ → Notes ℕ → Prop) (m c r κ P₀ P φ ρ : ℕ) : Prop where
  row : R.Good m ∧ j < R.g
  suits : Suits Φ₀ R j ∧ Suits Φ R j
  raw : ∀ x y, (f.F x y ↔ R.pairs.Feas x y) ∧ (R.pairs.Feas x y → ∀ d, f.M d x y = R.M j d x y)
  way : Low.Near R.pairs c (f.M false) (f.M true)
  /-- the group at `u` -/
  was : ∃ q miss, Base (K.nums B) K.was G₀ Φ₀.still (f.M false) (2 ^ K.b) 0 r q miss κ P₀ ∧ ∀ x y a, R.pairs.Feas x y → Noted G₀ (f.M false) ((K.b + 3) * miss) x y a → Note false x y a
  /-- the group at `t`, with the frozen inputs and with the true ones -/
  now : ∃ q miss, Base (K.nums B) K.now G Φ (f.M true) (2 ^ K.b) m r q miss κ P ∧ ∀ x y a, R.pairs.Feas x y → Noted G (f.M true) ((K.b + 3) * miss) x y a → Note true x y a
  low : ∀ i, Φ.Name i → (K.low i).val = Φ.l i ∧ (K.low i).cost ≤ κ
  before : ∀ i y, (R.shape j).Feas i y → (K.before i y).val = R.F (j + 1) false i y ∧ (K.before i y).cost ≤ κ
  test : TestGood (fun _ => f) (fun _ => Note) 0 K.test (φ * c) κ ρ

/-- **P2 and the first half of P3 for one group**: the desk is right.  The flags are those of the tests and two for each event. -/
def DeskGood (B : ℕ) (Q : Price) (E : ℕ) : Prop := ∀ (σ τ : Type) [Inhabited σ] (K : Kit σ τ) (R : Row) (j : ℕ) (Φ₀ Φ : Family) (G₀ G : Stand σ τ) (f : Factor) (Note : Bool → ℤ → ℤ → Notes ℕ → Prop) (m c r κ P₀ P φ ρ : ℕ),
  K.Ready B R j Φ₀ Φ G₀ G f Note m c r κ P₀ P φ ρ → let U := Q.unit (2 ^ K.b) κ * (κ + r + 1) ^ E
    (K.desk B).Good R (Note true) j U (φ + 2) m c (U * (P₀ + P + ρ + 1))

end RangeLIS.Curve.One
