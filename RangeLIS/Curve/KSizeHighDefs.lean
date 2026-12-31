import RangeLIS.Curve.DoorSizeSmall
import RangeLIS.Curve.DoorSizeLogsAll
import RangeLIS.Curve.PCellMove

/-!
# The size of the stored numbers, high cells 1: what is said

**Paper:** `sec:formal`, "The size of the numbers".

One predicate for each type of the state of a large high cell (`PCellDefs.lean`), by the pattern of its constructor; **a name that begins with `_` is a part without a condition**.  `B`: the bound; `t`: the last date; `Q`: what holds for the state of every group inside.

| field | here |
|---|---|
| `Cell`: numbers, box, period, age | `tallIn` |
| `pts`: the points through the life | `LogIn'` with `ShelfIn` |
| `Layer.lay`: pivots and ranges | `layIn`; `Lay.fix`: `fixedIn` |
| `Flank`: place, names, exits, vertices, depth, `base`, `ways`, `kids`, `log`, `evs` | `flankIn` |
| `Flank.base`: the static oracle with its scores (`Halves`) | `Nums.snap` (`CubeBlock/SizeNums.lean`) |
| `net` | `nestIn`: every number of every row, and its functions at all places `k ≤ g` (`id`: `k < g`) |
| `Ver`: profiles, changes, index | `verIn` |
| `trees` | `treeIn` for all four |
| `turned`, `fin` | lists of `shiftIn`; `fixedIn` |

**Not covered**: numbers captured by the functions `lo`, `hi`, `ask` of a `Fixed`; the values of the functions of a `Nest` at places outside of its rows; both cannot be seen from the state; and the lengths of lists and arrays.  `KSizeHighHoles.lean` has the examples against weaker forms of `flankIn`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size.High

open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Tall
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Little (Log)

/-- All sites, names and arguments of a tree of winners. -/
def treeIn (B : ℤ) : BelowHalf.Sel.Tree → Prop
  | .one l r => |l| ≤ B ∧ |r| ≤ B
  | .two l r sw p q => (|l| ≤ B ∧ |r| ≤ B) ∧ (∀ x ∈ sw.toList, |x.1| ≤ B ∧ |x.2| ≤ B) ∧ treeIn B p ∧ treeIn B q

def treesIn (B : ℤ) : Trees → Prop
  | ⟨t₀₀, t₀₁, t₁₀, t₁₁⟩ => (treeIn B t₀₀ ∧ treeIn B t₀₁) ∧ treeIn B t₁₀ ∧ treeIn B t₁₁

def roleIn (B : ℤ) : Role → Prop
  | ⟨id, x, y, p, q⟩ => (id : ℤ) ≤ B ∧ (|x| ≤ B ∧ |y| ≤ B) ∧ |p| ≤ B ∧ |q| ≤ B

def shiftIn (B : ℤ) : Shift → Prop
  | (p, l, h, c) => |p| ≤ B ∧ |l| ≤ B ∧ |h| ≤ B ∧ |c| ≤ B

/-- The profiles of one leg: `H` for the places, `O` for the entries. -/
def profIn (B H O : ℤ) (T : BelowHalf.Store.Table (Array Stripe)) : Prop := TabIn B (fun P => ∀ X ∈ P.toList, StripeIn H O X) T

def verIn (B : ℤ) : Ver → Prop
  | ⟨prof, V, index⟩ => TabIn B (fun P => ∀ X ∈ P.toList, Sized B (stripeN X)) prof ∧ (∀ v ∈ V, shiftIn B v) ∧ ∀ X ∈ index, Sized B (indexN X)

def trailIn (B : ℤ) : Trail → Prop
  | ⟨roles, cuts⟩ => (∀ r ∈ roles, roleIn B r) ∧ ∀ c ∈ cuts.toList, |c| ≤ B

def kidIn {A : Maker} (Q : A.State → Prop) (B : ℤ) : Tall.Kid A → Prop
  | ⟨role, st⟩ => roleIn B role ∧ Q st

def placeIn (B : ℤ) : Ind.Place → Prop
  | ⟨_g, a, b, d, e, D₀⟩ => (|a| ≤ B ∧ |b| ≤ B) ∧ (|d| ≤ B ∧ |e| ≤ B) ∧ (D₀ : ℤ) ≤ B

/-- All numbers of a starting tree: slot, width and last source of each row, its cuts, first sources and names, and the same below. -/
def nestIn (B : ℤ) : {m : ℕ} → Pass.Nest m → Prop
  | _, .zero => True
  | _, .row w g cut a n₁ id kid => (|w| ≤ B ∧ (g : ℤ) ≤ B ∧ |n₁| ≤ B) ∧ (∀ k ≤ g, |cut k| ≤ B ∧ |a k| ≤ B) ∧ (∀ k < g, (id k : ℤ) ≤ B) ∧ ∀ k ≤ g, nestIn B (kid k)

theorem nestIn_row {B w n₁ : ℤ} {g m : ℕ} {cut a : ℕ → ℤ} {id : ℕ → ℕ} {kid : ℕ → Pass.Nest m} : nestIn B (.row w g cut a n₁ id kid) ↔
    (|w| ≤ B ∧ (g : ℤ) ≤ B ∧ |n₁| ≤ B) ∧ (∀ k ≤ g, |cut k| ≤ B ∧ |a k| ≤ B) ∧ (∀ k < g, (id k : ℤ) ≤ B) ∧ ∀ k ≤ g, nestIn B (kid k) := Iff.rfl

/-- So all roles are in. -/
theorem nestIn.role {B : ℤ} : ∀ {m : ℕ} {N : Pass.Nest m}, nestIn B N → ∀ r ∈ N.roles, roleIn B r
  | _, .zero, _, r, hr => by simp [Pass.Nest.roles] at hr
  | _, .row w g cut a n₁ id kid, h, r, hr => by
    obtain ⟨⟨_, _, h1⟩, h2, h3, h4⟩ := nestIn_row.1 h
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
      have hk := List.mem_range.1 hk
      exact ⟨h3 k hk, ⟨(h2 k hk.le).1, (h2 (k + 1) hk).1⟩, (h2 k hk.le).2, h1⟩
    · obtain ⟨k, hk, hr⟩ := List.mem_flatMap.1 hr
      have hk := List.mem_range.1 hk
      exact nestIn.role (h4 k (by omega)) r hr

/-- One leg; `t`: the last date and the most versions. -/
def flankIn {A : Maker} (Q : A.State → Prop) (B : ℤ) (t : ℕ) : Flank A → Prop
  | ⟨J, n₀, n₁, c₀, c₁, src, base, m, net, ways, kids, log, evs⟩ => (placeIn B J ∧ Sized B [n₀, n₁, c₀, c₁, m]) ∧ (∀ z ∈ src.toList, PtIn B z) ∧
      DynLIS.CubeBlock.Nums.snap B base ∧ nestIn B net ∧ (∀ w ∈ ways.toList, trailIn B w) ∧ TabIn B (kidIn Q B) kids ∧ LogIn' B t t (verIn B) log ∧ LogIn' B t t (fun x : ℤ => |x| ≤ B) evs

/-- `lo`, `hi`, `ask` are functions. -/
def fixedIn (B : ℤ) : Fixed → Prop
  | ⟨p₀, p₁, d, _lo, _hi, _ask⟩ => |p₀| ≤ B ∧ |p₁| ≤ B ∧ (d : ℤ) ≤ B

def layerIn {A : Maker} (Q : A.State → Prop) (B : ℤ) (t : ℕ) : Tall.Layer A → Prop
  | ⟨lay, one, two, trees⟩ => (layIn B lay ∧ fixedIn B lay.fix) ∧ flankIn Q B t one ∧ flankIn Q B t two ∧ LogIn' B t t (treesIn B) trees

/-- **A large high cell**: all its numbers are at most `B`, all its dates at most `t`, and `Q` holds for the groups in it. -/
def tallIn {A : Maker} (Q : A.State → Prop) (B : ℤ) (t : ℕ) : Tall.Cell A → Prop
  | ⟨fx, dom, H, age, lays, pts, fin, turned⟩ => (Sized B (fixN fx) ∧ Sized B [dom.r₁, dom.r₂, dom.c₁, dom.c₂, H, age]) ∧ (∀ L ∈ lays, layerIn Q B t L) ∧
      LogIn' B t t (fun S => Sized B (shelfN S)) pts ∧ (∀ F ∈ fin, fixedIn B F) ∧ ∀ V ∈ turned, ∀ x ∈ V, (∀ v ∈ x.1, shiftIn B v) ∧ ∀ v ∈ x.2, shiftIn B v

/-- The same with a last date, for `InnerIn.high`. -/
def HighIn {A : Maker} (Q : A.State → Prop) (B : ℤ) (c : Tall.Cell A) : Prop := ∃ t : ℕ, (t : ℤ) ≤ B ∧ tallIn Q B t c

end RangeLIS.Curve.Size.High
