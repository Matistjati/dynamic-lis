import RangeLIS.Short.ClaimsUnits

/-!
# Short proof, contract 5: the programs and what is to be proved of each

**Paper:** `lem:small`, `lem:fixed`, `lem:advance`, `sec:low-calculation`, `lem:units`, `lem:suspend`, `lem:query`.

A program is a value of `Programs`; it may use the programs of its parts, but only through their record (`State`, `birth`, `act`, `view`).  A statement `…Ok` says: if the parts keep their claims with the constant `K`, the program keeps its own with every `K' ≥ K L^κ`.  The number `κ` comes before the parts, `n`, `S`, `g` and the level.
**Order of the exponents of `ω`.** `LegOk` and `LowOk` give an exponent `a'` that comes *before* the exponent of the groups inside.  Without this, the prices of direct reads would grow from level to level.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Curve.Text (L)

/-- lem:small, with `lem:prices` for leaf units. -/
def LeafOk (A : GMaker) : Prop := ∀ b, ∃ a κ, ∀ n H K, 2 ≤ n → L n ^ κ ≤ K → LeafClaims ⟨b, n, H⟩ (L n ^ a) K A

/-- sec:sizes, "after each event all its legs are computed anew". -/
def BottomOk (A : SMaker) : Prop := ∀ b, ∃ a κ, ∀ n H K, 2 ≤ n → L n ^ κ ≤ K → BottomClaims ⟨b, n, H⟩ (L n ^ a) K A

/-- lem:fixed, for legs and for transfers. -/
def FixedOk (A A' : SMaker) : Prop := ∀ b, ∃ a κ, ∀ n H K, 2 ≤ n → L n ^ (κ * (H + 1)) ≤ K → FixedLegClaims ⟨b, n, H⟩ (L n ^ a) K A ∧ FixedTransClaims ⟨b, n, H⟩ (L n ^ a) K A'

/-- A leg calculation from any groups: thm:calc, lem:recurrence, lem:advance, lem:cold-desk. -/
def LegOk (leg : GMaker → SMaker) : Prop := ∀ b, ∃ a', ∀ a, ∃ κ, ∀ n H h K K', 2 ≤ n → 1 ≤ K → K * L n ^ κ ≤ K' → ∀ A : GMaker,
  GroupClaims ⟨b, n, H⟩ (L n ^ a) K h A → LegClaims ⟨b, n, H⟩ (L n ^ a') K' h (leg A)

/-- A low rectangle from any groups and any leg calculation for the divider: lem:inputs, lem:sweep, thm:calc. -/
def LowOk (low : GMaker → SMaker → SMaker) : Prop := ∀ b, ∃ a', ∀ a a₁, ∃ κ, ∀ n H h K K', 2 ≤ n → 1 ≤ K → K * L n ^ κ ≤ K' → ∀ (A : GMaker) (D : SMaker),
  GroupClaims ⟨b, n, H⟩ (L n ^ a) K h A → LegClaims ⟨b, n, H⟩ (L n ^ a₁) K h D → LowClaims ⟨b, n, H⟩ (L n ^ a') K' h (low A D)

/-- A crossing unit from any leg calculation and any low calculation: sec:sizes, lem:cells, eq:quota. -/
def CrossOk (cross : SMaker → SMaker → GMaker) : Prop := ∀ b a₁ a₂, ∃ a' κ, ∀ n H h K K', 2 ≤ n → 1 ≤ K → K * L n ^ κ ≤ K' → ∀ G W : SMaker,
  LegClaims ⟨b, n, H⟩ (L n ^ a₁) K h G → LowClaims ⟨b, n, H⟩ (L n ^ a₂) K h W → CrossClaims ⟨b, n, H⟩ (L n ^ a') K' h (cross G W)

/-- **A group from its units**: the height tree, the starting unit, *Event* and *Save*, suspension and replacement: lem:units, lem:suspend.
For the capacity `0` there are no crossings, and starting units are bottom units (lem:units (a)). -/
def GroupOk (group : (leaf cross : GMaker) → (leg bottom fixLeg fixTrans : SMaker) → GMaker) : Prop := ∀ b a₁ a₂ a₃ a₄ a₅, ∃ a' κ, ∀ n H h K K', 2 ≤ n → 1 ≤ K → K * L n ^ κ ≤ K' →
  ∀ (leaf cross : GMaker) (leg bottom fixLeg fixTrans : SMaker), LeafClaims ⟨b, n, H⟩ (L n ^ a₁) K leaf →
    (∀ h', h = h' + 1 → CrossClaims ⟨b, n, H⟩ (L n ^ a₂) K h' cross ∧ LegClaims ⟨b, n, H⟩ (L n ^ a₃) K h' leg) → BottomClaims ⟨b, n, H⟩ (L n ^ a₄) K bottom →
    FixedLegClaims ⟨b, n, H⟩ (L n ^ a₅) K fixLeg ∧ FixedTransClaims ⟨b, n, H⟩ (L n ^ a₅) K fixTrans → GroupClaims ⟨b, n, H⟩ (L n ^ a') K' h (group leaf cross leg bottom fixLeg fixTrans)

/-- **The outermost program** from any group: sec:periods for the whole grid (a save after every `g² R` events), lem:query with its selectors. -/
def RootOk (root : GMaker → Nums → Outer) : Prop := ∀ b a, ∃ κ, ∀ n H K K', 2 ≤ n → 1 ≤ K → K * K * L n ^ κ ≤ K' → ∀ A : GMaker, GroupClaims ⟨b, n, H⟩ (L n ^ a) K H A →
  ∀ S g, Sizes g H n S → (root A ⟨S, g, H⟩).Good b n S K' (K' * askN g n S)

/-- **All programs of the short proof.** -/
structure Programs where
  leaf : GMaker
  bottom : SMaker
  fixLeg : SMaker
  fixTrans : SMaker
  leg : GMaker → SMaker
  low : GMaker → SMaker → SMaker
  cross : SMaker → SMaker → GMaker
  group : (leaf cross : GMaker) → (leg bottom fixLeg fixTrans : SMaker) → GMaker
  root : GMaker → Nums → Outer

structure Programs.Ok (P : Programs) : Prop where
  leaf : LeafOk P.leaf
  bottom : BottomOk P.bottom
  fixed : FixedOk P.fixLeg P.fixTrans
  leg : LegOk P.leg
  low : LowOk P.low
  cross : CrossOk P.cross
  group : GroupOk P.group
  root : RootOk P.root

/-- Nothing: for the crossings of a group with capacity `0`. -/
def idleSide : Side := ⟨fun _ _ => return 0, fun _ _ => return 0, Curve.calmScreen, fun _ => return none⟩
def idleS : SMaker := ⟨Unit, fun _ => return (), fun _ _ _ => return (), fun _ => idleSide⟩
def idleG : GMaker := ⟨Unit, fun _ => return (), fun _ _ _ => return ((), []), fun _ => ⟨return [], fun _ => return none, fun _ => return [], fun _ => return [], return [], idleSide⟩⟩

/-- **The groups of the capacity `h`** (sec:sizes): the units of the next level are made from the groups of the capacity `h - 1`. -/
def Programs.tower (P : Programs) : ℕ → GMaker
  | 0 => P.group P.leaf idleG idleS P.bottom P.fixLeg P.fixTrans
  | h + 1 => let G := P.leg (P.tower h)
    P.group P.leaf (P.cross G (P.low (P.tower h) G)) G P.bottom P.fixLeg P.fixTrans

/-- **The whole structure** for the numbers `N`. -/
def Programs.outer (P : Programs) (N : Nums) : Outer := P.root (P.tower N.h) N

end RangeLIS.Short
