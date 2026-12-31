import RangeLIS.Curve.OPhys

/-!
# P5 and P6: the roles of the groups, flat (definitions only)

**Paper:** `lem:sources`, `lem:row-screen`, `cor:row-long`.

The common words of P5 (`Nest`) and P6.  Nothing here speaks of a starting tree: P5 proves these laws for its tree, P6 uses only the laws.

| text | here |
|---|---|
| P5, "every physical group role has a contiguous list of names traversing it" | `Role.p … Role.q`, `Net.Good.whole` |
| P5, "Count the original top whole groups for names starting to their left in this same convention" | they are roles too |
| P5, "A route first uses its bottom suffix with zero input and then, at each level, the whole later siblings" | `Net.route i`, a chain of slabs from the slot of the source to the last cut (`Linked`); a nonempty bottom suffix is a role with one name, an empty one is no role |
| P5, "A slot lies in at most one role per depth besides a possible bottom suffix" | `Net.Good.few`: at most `h` roles contain a slot |
| P5, "A source visits `O(1+g+F)` roles" | `Net.Good.visits`: at most `m` |
| P6, "enumerate the roles of its first source in forward order, with the already recovered entrance and exit labels" | `Visit`, `Net.Answers` |
| P6, "Every record carries its actual first contacts" | `Visit.note` |
| P6, "Role identifiers and cut positions allow direct lookups" | `Role.id`, `Role.x`, `Role.y` |

Everything is physical: the points `P` of one date, scores `ch` of paper 2.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Net

open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.Curve.High (First)
open RangeLIS.PaperText.Below

/-- **A role**: a group with the slots `(x, y]` that the names `p … q` traverse whole. -/
structure Role where
  id : ℕ
  x : ℤ
  y : ℤ
  p : ℤ
  q : ℤ

/-- The slot `c` is in the slab of the role. -/
def Role.Holds (r : Role) (c : ℤ) : Prop := r.x < c ∧ c ≤ r.y

instance (r : Role) (c : ℤ) : Decidable (r.Holds c) := inferInstanceAs (Decidable (_ ∧ _))

/-- One role on a least path: entrance height, exit height, and the note for this edge. -/
structure Visit (ν : Type) where
  role : Role
  x : ℤ
  j : ℤ
  note : ν

/-- The names `a … n₁` with their vertices `v i`, the last cut `z`, the labels `d … e`, all roles, and the route of every name from left to right. -/
structure _root_.RangeLIS.Curve.Net where
  a : ℤ
  n₁ : ℤ
  v : ℤ → Pt
  z : ℤ
  d : ℤ
  e : ℤ
  roles : List Role
  route : ℤ → List Role

/-- Adjacent slabs from the slot `c` to the slot `z`. -/
def Linked : ℤ → List Role → ℤ → Prop
  | c, [], z => c = z
  | c, r :: L, z => (r.x = c ∧ r.x ≤ r.y) ∧ Linked r.y L z

/-- The laws of the roles. -/
structure Good (N : Net) (h m : ℕ) : Prop where
  /-- "every physical group role": a group with at least one slot.  A simplification of this flat interface: without it these laws alone allow two names of one box that leave their last common group at different cuts; the trees of P5 do not -/
  solid : ∀ r ∈ N.roles, r.x < r.y
  /-- "an antichain ordered by increasing height and decreasing slot" -/
  order : ∀ i i', N.a ≤ i → i ≤ i' → i' ≤ N.n₁ → (N.v i).2 ≤ (N.v i').2 ∧ (N.v i').1 ≤ (N.v i).1
  labels : ∀ i, N.a ≤ i → i ≤ N.n₁ → N.d ≤ (N.v i).2 ∧ (N.v i).2 ≤ N.e
  route : ∀ i, N.a ≤ i → i ≤ N.n₁ → Linked (N.v i).1 (N.route i) N.z
  whole : ∀ i, N.a ≤ i → i ≤ N.n₁ → ∀ r, r ∈ N.route i ↔ r ∈ N.roles ∧ r.p ≤ i ∧ i ≤ r.q
  ids : (N.roles.map Role.id).Nodup
  few : ∀ c : ℤ, N.roles.countP (fun r => decide (r.Holds c)) ≤ h
  visits : ∀ i, N.a ≤ i → i ≤ N.n₁ → (N.route i).length ≤ m

/-- The names, and for each the exit heights at the last cut. -/
def shape (N : Net) : Shape := ⟨N.a, N.n₁ + 1, N.e + 1, fun i => (N.v i).2⟩

/-- "the initial line": the true scores of the sources at the last cut. -/
def last (N : Net) (P : Finset Pt) : Mat := fun i j => (ch P (N.v i) (N.z, j) : ℤ)

/-- Neighbours are joined, and the last exit is `j`. -/
def Joint {ν : Type} : List (Visit ν) → ℤ → Prop
  | [], _ => True
  | [v], j => v.j = j
  | v :: w :: L, j => v.j = w.x ∧ Joint (w :: L) j

/-- **The answer of the path operation of P5** for the name `i` and the exit `j`, at the date with the points `P`: the least optimal path, by its edges on the roles of the route, and the value.
`edge`: the entrance is the least winner for the exit, over the true profile at the entrance cut ("backtrack by least predecessors"). -/
structure Answers {ν : Type} (N : Net) (P : Finset Pt) (Note : Role → ℤ → ℤ → ν → Prop) (i j : ℤ) (a : List (Visit ν) × ℤ) : Prop where
  roles : a.1.map Visit.role = N.route i
  joint : Joint a.1 j
  edge : ∀ w ∈ a.1, First (N.v i).2 w.j (fun x => (ch P (N.v i) (w.role.x, x) : ℤ) + tr P w.role.x w.role.y x w.j) w.x
  note : ∀ w ∈ a.1, Note w.role w.x w.j w.note
  value : a.2 = N.last P i j

/-- **The path operation at one date is right**: `κp` for each pair of an ordered list of any length, and `ρ` for the call. -/
def PathGood {ν : Type} (N : Net) (P : Finset Pt) (Note : Role → ℤ → ℤ → ν → Prop) (path : List (ℤ × ℤ) → Steps (List (List (Visit ν) × ℤ))) (κp ρ : ℕ) : Prop :=
  ∀ L : List (ℤ × ℤ), (∀ x ∈ L, N.shape.Feas x.1 x.2) → OrderedPts L →
    List.Forall₂ (fun x a => N.Answers P Note x.1 x.2 a) L (path L).val ∧ (path L).cost ≤ κp * (L.length + 1) + ρ

/-- "Enumerate these group roles from event logs": the roles that contain a slot. -/
def AtGood (N : Net) (at_ : ℤ → Steps (List Role)) (h κ : ℕ) : Prop :=
  ∀ c, (at_ c).val.Nodup ∧ (∀ r, r ∈ (at_ c).val ↔ r ∈ N.roles ∧ r.Holds c) ∧ (at_ c).cost ≤ κ * (h + 1)

end RangeLIS.Curve.Net
