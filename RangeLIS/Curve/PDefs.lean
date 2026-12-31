import RangeLIS.Curve.HBasic

/-!
# P1–P4: a list of names through a row of groups — the words and the services (definitions only)

**Paper:** `sec:desk`, `lem:row`, `lem:group-points`, `lem:frozen`, `lem:group-line`.

Source: P1–P4.

| words of the text | here |
|---|---|
| "a row of groups"; the cuts `0 … g`; the group `k` lies between the cuts `k` and `k+1` | `Row` |
| "An external **period** starts at `u`"; the tested date `t` | the date is a `Bool`: `false` is `u`, `true` is `t` |
| "At a cut the profiles `f_i^u` are the old scores reaching that cut. The analogous true scores at `t` are `f_i^t`" | `Row.F k false i x`, `Row.F k true i x` |
| "On its fixed domain `x ≥ l_i`", "`l_i` is nondecreasing" | `Row.l`, `Row.Good.clip` |
| "raw transfer `M_s(x, j)`", `x ≤ j` | `Row.M k s x j` |
| `G_i^s(j) = max_{l_i ≤ x ≤ j} (f_i^s(x) + M_s(x, j))` | this is the profile at the next cut: `Row.Good.next` |
| `Ĝ_i^t(j) = max_{l_i ≤ x ≤ j} (f_i^u(x) + M_t(x, j))`, the *frozen* maximum | `Row.Ice` |
| P4, "In the second the name is a physical source inside a group … then uses all whole groups to its right"; "ordered by increasing height and decreasing slot" | the names that reach the cut `k` are `a k … n₁`, `a` does not increase; all names reach the last cut |
| "the same mask condition on the true prefix profiles at all the cuts" | `Row.Good.masks`: at **every** cut the change is a sum of at most `D` signed masks |
| "Denote by `c` the events on this group" | `c k` |

| P4, "including the contacts needed in S2" | every winner comes with a **note** (`Hit.note`); what a right note is, is a parameter `Note`: for S2 it is `NoteOk` (`SRawWords.lean`) at the date `t` |

**What a group offers** (`Desk`): P2 at the true profiles (`points`), P2 at the frozen ones (`frozen`), the direct read of `G^u` (`before`), and the test of `Ĝ^t - G^u` (`screen`).
**The price of a call** on `b` requests is `κ (b + h + D + c + 1) + P`: the allowance `P` of the group (`P'_G` in the text, up to its logarithms) is added **once for the whole list**, and is not multiplied by anything.  `h` is "input listing work and internal variation".
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve.High (mx First)

/-! ### A row -/

/-- `g` consecutive groups on the height labels `d … e`, between two dates.  Values outside of the domains have no meaning. -/
structure Row where
  g : ℕ
  d : ℤ
  e : ℤ
  /-- the last name -/
  n₁ : ℤ
  /-- the names `a k … n₁` reach the cut `k` -/
  a : ℕ → ℤ
  l : ℤ → ℤ
  F : ℕ → Bool → Mat
  M : ℕ → Bool → Mat

namespace Row

variable (R : Row)

/-- The domain of the profiles at the cut `k`: the names `a k … n₁`, the name `i` on `l i … e`. -/
def shape (k : ℕ) : Shape := ⟨R.a k, R.n₁ + 1, R.e + 1, R.l⟩

/-- The pairs `d ≤ x ≤ j ≤ e`. -/
def pairs : Shape := ⟨R.d, R.e + 1, R.e + 1, fun x => x⟩

/-- The change of the profile of `i` at the cut `k`, `f_i^t - f_i^u`. -/
def turn (k : ℕ) (i x : ℤ) : ℤ := R.F k true i x - R.F k false i x

/-- What the name `i` maximizes in the group `k` at the exit height `j`, at the date `s`. -/
def goal (k : ℕ) (s : Bool) (i j x : ℤ) : ℤ := R.F k s i x + R.M k s x j

/-- The same with the frozen profile and the group at `t`. -/
def iceGoal (k : ℕ) (i j x : ℤ) : ℤ := R.F k false i x + R.M k true x j

/-- The frozen maximum `Ĝ_i^t(j)`. -/
def Ice (k : ℕ) (i j : ℤ) : ℤ := mx (R.l i) j (R.iceGoal k i j)

/-- `x` is the least site of `G_i^t(j)`, "its least true predecessor". -/
def From (k : ℕ) (i j x : ℤ) : Prop := First (R.l i) j (R.goal k true i j) x

/-- **What is assumed of a row** (P1 and P4).  No physical state is mentioned: nothing says that the profiles at `u` and the groups at `t` belong to one array. -/
structure Good (D : ℕ) : Prop where
  names : ∀ k < R.g, R.a (k + 1) ≤ R.a k
  clip : ∀ i i', R.a R.g ≤ i → i ≤ i' → i' ≤ R.n₁ → R.d ≤ R.l i ∧ R.l i ≤ R.l i' ∧ R.l i' ≤ R.e
  /-- the profile at the next cut, at both dates -/
  next : ∀ k < R.g, ∀ s i j, (R.shape k).Feas i j → R.F (k + 1) s i j = mx (R.l i) j (R.goal k s i j)
  /-- "At both dates the family satisfies the order assumption of H", at every cut -/
  rises : ∀ k ≤ R.g, ∀ s, Rising (R.shape k) (R.F k s)
  raw : ∀ k < R.g, ∀ s, Rising R.pairs (R.M k s)
  /-- "the same mask condition on the true prefix profiles at all the cuts" -/
  masks : ∀ k ≤ R.g, Masks (R.shape k) D (R.turn k)

end Row

/-! ### The services of one group -/

/-- One request of P2: "`b` pairs `(i, j)`", "a site interval `I` for each", "runs of `f_i^t - f_i^u` there". -/
structure Probe where
  i : ℤ
  j : ℤ
  x₀ : ℤ
  x₁ : ℤ
  runs : List Piece

/-- "Ordered": the names, the exits and the site intervals; common ends and repetitions are allowed. -/
def Probe.Before (p q : Probe) : Prop := p.i ≤ q.i ∧ p.j ≤ q.j ∧ p.x₁ ≤ q.x₀

/-- A right request at the group `k`. -/
structure Row.Asked (R : Row) (k : ℕ) (p : Probe) : Prop where
  pair : (R.shape k).Feas p.i p.j
  sites : R.l p.i ≤ p.x₀ ∧ p.x₀ ≤ p.x₁ ∧ p.x₁ ≤ R.e
  /-- "contains the true least optimizer of `G_i^t(j)`" -/
  holds : ∀ x, R.From k p.i p.j x → p.x₀ ≤ x ∧ x ≤ p.x₁
  runs : Splits (R.turn k p.i) p.x₁ p.x₀ p.runs

/-- "`h` be their total internal variation plus listing cost". -/
def Row.weight (R : Row) (k : ℕ) (i x₀ x₁ : ℤ) (P : List Piece) : ℕ := P.length + vary (R.turn k i) x₀ x₁

/-- An answer of P2: value, least winner, and the note for the edge (winner, exit), "including the contacts needed in S2". -/
structure Hit (ν : Type) where
  val : ℤ
  site : ℤ
  note : ν

instance {ν : Type} [Inhabited ν] : Inhabited (Hit ν) := ⟨⟨0, 0, default⟩⟩

def Hit.pair {ν : Type} (a : Hit ν) : ℤ × ℤ := (a.val, a.site)

/-- What a group offers between the dates `u` and `t`. -/
structure Desk (ν : Type) where
  /-- P2: the true value `G_i^t(j)` and its least winner -/
  points : List Probe → Steps (List (Hit ν))
  /-- P2, "the same calculation with full domains and zero corrections": `Ĝ_i^t(j)` and its least winner -/
  frozen : List (ℤ × ℤ) → Steps (List (Hit ν))
  /-- "We have direct `f_i^u, G_i^u`" -/
  before : ℤ → ℤ → Steps ℤ
  /-- P3, first half: the change of the frozen maximum on ordered boxes -/
  screen : Screen

/-- **The services of the group `k` are right**, with the additive allowance `P`, right notes in the sense of `Note x j` (edge `(x, j)` of this group at the date `t`), `c` events on the group since `u`, and at most `φ c` flags in one list.
"We require no direct read of `f_i^t`": the true profiles are known only through the runs in the requests.
**This is a contract; for a real group it is `deskGood` (`GDeskGood.lean`) with `desk_part` (`WDPart.lean`).**  `points` and `frozen` come from `High.ordered_maxima` and `ManyPointsGood`, and there the field `Group.Dense.covered` ("the least winner of a request lies in another term or in a visited high cell") is not given by the sample: whoever builds the desk must prove it for the list of visited cells that the desk makes. -/
structure Desk.Good {ν : Type} (Q : Desk ν) (R : Row) (Note : ℤ → ℤ → ν → Prop) (k κ φ D c P : ℕ) : Prop where
  points : ∀ L : List Probe, L.Pairwise Probe.Before → (∀ p ∈ L, R.Asked k p) →
    List.Forall₂ (fun p a => a.val = R.F (k + 1) true p.i p.j ∧ R.From k p.i p.j a.site ∧ Note a.site p.j a.note) L (Q.points L).val ∧
      (Q.points L).cost ≤ κ * (L.length + (L.map fun p => R.weight k p.i p.x₀ p.x₁ p.runs).sum + D + c + 1) + P
  frozen : ∀ L : List (ℤ × ℤ), OrderedPts L → (∀ x ∈ L, (R.shape k).Feas x.1 x.2) →
    List.Forall₂ (fun x a => a.val = R.Ice k x.1 x.2 ∧ First (R.l x.1) x.2 (R.iceGoal k x.1 x.2) a.site ∧ Note a.site x.2 a.note) L (Q.frozen L).val ∧
      (Q.frozen L).cost ≤ κ * (L.length + c + 1) + P
  before : ∀ i j, (R.shape k).Feas i j → (Q.before i j).val = R.F (k + 1) false i j ∧ (Q.before i j).cost ≤ κ
  screen : Q.screen.Good (R.shape k) (fun i j => R.Ice k i j - R.F (k + 1) false i j) κ (φ * c) (κ * c + P)

/-! ### The services of a row -/

/-- The cuts and groups of a row, as far as a program sees them.  `init k`: for names that start at the cut `k`, "obtain the corrections on the first prescribed interval"; a request is a name with an interval. -/
structure Crew (ν : Type) where
  d : ℤ
  e : ℤ
  first : ℕ → ℤ
  init : ℕ → List (ℤ × ℤ × ℤ) → Steps (List (List Piece))
  desk : ℕ → Desk ν

/-- The name `i` starts at the cut `k`. -/
def Row.Starts (R : Row) (k : ℕ) (i : ℤ) : Prop := (R.a k ≤ i ∧ i ≤ R.n₁) ∧ ∀ k' < k, i < R.a k'

/-- **The services of a row are right.**  `c k` are the events of the group `k`, `P k` is its allowance; `P₀ k` is the allowance of the initial solver at the cut `k` ("Beyond obtaining the initial inputs or solving inside the starting groups"). -/
structure Crew.Good {ν : Type} (C : Crew ν) (R : Row) (Note : ℕ → ℤ → ℤ → ν → Prop) (κ φ D : ℕ) (c P P₀ : ℕ → ℕ) : Prop where
  ends : C.d = R.d ∧ C.e = R.e
  first : ∀ k ≤ R.g, C.first k = R.a k
  init : ∀ k ≤ R.g, ∀ L : List (ℤ × ℤ × ℤ), L.Pairwise (fun p q => p.1 ≤ q.1 ∧ p.2.2 ≤ q.2.1) → (∀ q ∈ L, R.Starts k q.1 ∧ R.l q.1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ R.e) →
    List.Forall₂ (fun q A => Runs (R.turn k q.1) q.2.1 q.2.2 A) L (C.init k L).val ∧ (C.init k L).cost ≤ κ * (L.length + D + 1) + P₀ k
  desk : ∀ k < R.g, (C.desk k).Good R (Note k) k κ φ D (c k) (P k)

end RangeLIS.Curve.Pass
