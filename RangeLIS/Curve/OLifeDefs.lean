import RangeLIS.Curve.ODivDefs
import RangeLIS.Curve.OOpenDefs
import RangeLIS.Curve.RBirthDefs
import RangeLIS.Curve.STreeDefs

/-!
# O4, replacements and requests inside the low life: the programs (definitions only)

**Paper:** `lem:low-life`.

Source: O4.  Statements: `OLifeStatements.lean`.

* `attachT`: "At the birth of a new generation during the period install the same searches on the new geometry using the **original frozen family at that group entrance**": the birth of a layer of R2/R5 (`legBirthT`), whose weights are read from the entrance store that the opening has kept.  "There is no loop over names".
* `lowScreenT`: a screen of `T_t - T_s` for two dates of one period (21): "use O2 for the divider, P4 for the path calculations on the forward row and P6 with O1 for the raw exterior comparison".
  `entranceT`: "The entrance rectangles (18) are tested **once** at the first factor"; the factors `1 … g` are the raw groups.
* `lowPointsT`: the values at a date: the opened crossing plus the difference.
* `addScreen`, `lifeScreen`: "For arbitrary dates in this crossing's life, use the two partial periods and all intervening complete periods as in T2".

**The divider line** is computed inside `lowScreenT`, once for each of the two dates; a list of any length pays it once.
**The path operation** `path` is P4 for `lowCrew`, as the field `path` of `Walker`; it gets the screens of the inputs at the two dates.  It is an argument here.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps WaveLIS
open RangeLIS.Curve.Pass (Desk)

variable {ν : Type}

/-! ### Births inside a period -/

/-- **A layer that is born during the period**, for all names `a … μ` of the frozen family with the entrance store `A`. -/
def attachT (A : Sweep) (X : Slab) (z₀ z₁ : ℤ) (ra rc : Entry) (h : ℤ → Steps ℤ) (L : ℤ) (Z : List Point) : Steps Birth := legBirthT X z₀ z₁ (famReadT A) ra rc h L Z

/-! ### Two dates of one period -/

/-- Both boxes of every place on the inputs `Q_t - Q_s`. -/
def entranceT (Q : Screen) (L : List (Case ν)) : Steps (List Bool) := do
  let B ← mapL (fun x : Case ν => x.box false) L
  let T ← Q.test B
  let B' ← mapL (fun x : Case ν => x.box true) L
  let T' ← Q.test B'
  zipT (fun (o o' : Option ℤ) => o.isSome && o'.isSome) T T'

/-- The operations of a low crossing for the comparison of S2: factor `0` are the inputs, factor `k + 1` is the group `k` with its own raw tests between the two dates. -/
def lowWalker (a : ℤ) (path : Bool → List (ℤ × ℤ) → Steps (List (List ℤ × List ν × ℤ))) (Q : Screen) (raw : ℕ → List (Case ν) → Steps (List Bool)) : Walker ν where
  path := path
  test k := match k with
    | 0 => entranceT Q
    | k + 1 => raw k
  low _ := return a

/-- **The screen between the dates `s` (`false`) and `t` (`true`) of one period.**  `back s`: the services of the turned groups between the opening and the date; `path`: P4 on the forward row; `raw k`: the raw tests of the group `k` between the two dates. -/
def lowScreenT [Inhabited ν] (d g e e' : ℕ) (a μ b : ℤ) (back : Bool → List (Desk ν)) (path : (Bool → Screen) → Bool → List (ℤ × ℤ) → Steps (List (List ℤ × List ν × ℤ))) (raw : ℕ → List (Case ν) → Steps (List Bool)) : Steps Screen := do
  let A ← dividerT d a μ (back false)
  let A' ← dividerT d a μ (back true)
  let Q₀ ← inputT a μ b [(a, μ, 0)] A
  let Q₁ ← inputT a μ b [(a, μ, 0)] A'
  let Q ← inputT a μ b A A'
  return thinScreen (prodScreen (lowWalker a (path fun s => if s then Q₁ else Q₀) Q raw) (g + 1) e) e'

/-- **The values at one date**: `old` reads the crossing at the opening, `Q` is the screen from the opening to the date. -/
def lowPointsT (old : Entry) (Q : Screen) (L : List (ℤ × ℤ)) : Steps (List ℤ) := do
  let V ← traverseL (fun x : ℤ × ℤ => old x.1 x.2) L
  let D ← Q.points L
  zipT (fun v d => v + d) V D

/-! ### Any two dates of the life -/

/-- The sum of two differences: a box is flagged if one of them flags it. -/
def addScreen (Q Q' : Screen) : Screen where
  points L := do
    let V ← Q.points L
    let V' ← Q'.points L
    zipT (fun v v' => v + v') V V'
  test L := do
    let T ← Q.test L
    let T' ← Q'.test L
    zipT (fun (o o' : Option ℤ) => match o, o' with
      | some c, some c' => some (c + c')
      | _, _ => none) T T'

/-- "The two partial periods and all intervening complete periods": `Q` from `s` to the end of its period, the stored indices `M` of the complete periods, and `Q'` from the last opening to `t`.  The form for the statements; `acrossT` lists the tests with `mapL`. -/
def lifeScreen (Q : Screen) (M : List RectIndex) (Q' : Screen) : Screen := addScreen (addScreen Q (sumScreen (M.map RectIndex.testT))) Q'

end RangeLIS.Curve.Low
