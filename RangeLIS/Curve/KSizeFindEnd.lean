import RangeLIS.Curve.QHCall
import RangeLIS.Curve.KSizeFindAll
import RangeLIS.Curve.KSizeFindSpace

/-!
# The size of the stored numbers, part 3: SEARCHES WITH THEIR VERSIONS

**Paper:** `sec:formal`, "The size of the numbers".

**`found_sized`**: after every command, all numbers of `stN` of every generation are at most `foundM`, a polynomial in the bounds `T, H, Y, G, t` of `NumsOk`; no number depends on the length of a chain of versions.

| covered | why |
|---|---|
| `St.π`, `St.o`; keys `2 D`, `2 D + 1` and references of all logs | dates; the name of the first term is `headOf g` |
| `Birth`: slab, depth, terminals | the axes |
| `LayerSolver.J`, all versions | every stored number is a threshold itself, all sums of tags are `0` (`jointSet_in`) |
| `LayerSolver.L`, all versions: table, four stores of every live maximum | the changes are those of right values, so one version adds at most `50 Y (4 e + 1)` or `50 Y (3 U + 1)` to the sums of tags (`swap_in`) |
| `FlatVer.v`, `X`, `J`, all versions | the same without pivots |

**Hypotheses, proved in `DoorSizeFind.lean`**: `PivOk` (the pivots of the high cells), the names of the family and the units `U` of one new family (from the parent).

**NOT covered:**
* functions in the state: `Birth.pick`, `Birth.base`, `FlatVer.pick`, `FlatVer.a`, and what is looked up by them;
* `St.real` (a truth value) and the lengths of arrays;
* `Low.Versions` of an opening (`opens`: the files `KSizeLow*`);
* **the logs of selectors in the cells** (`Few.Fast`, `Little.High.log`, `_ver`): they belong to the cells and not to `St`; nothing is proved here about them;
* numbers inside one operation.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (compose sense composeMake deskAt meaning)
open DynLIS.CubeOuter (Price)
open RangeLIS.Curve.Quest

variable {T₀ : Tools} {B : ℕ} {N : Ind.Num} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Ind.Truth} {r : Script (composeMake (withNames T₀ B) B N A A')} {κ₀ K : ℕ} {k D : ℕ} {T H Y G : ℤ} {t U : ℕ}

/-- **Such numbers exist**, all of them polynomials in `n ^ B`, `H`, `U`, the date and the number of events: `NumsOk` asks for nothing that is impossible. -/
theorem nums_exist {Φ : Step} {r : Script (Φ.make N A A')} (hH : (|r.φ.n₀| ≤ H ∧ |r.φ.n₁| ≤ H) ∧ |r.I.d| + 1 ≤ H ∧ |r.I.e| + 1 ≤ H) :
    let Y : ℤ := 2 * W.n + (8 * W.n + 8) * W.n + (W.n + 2 * (4 * W.n + 4) * H) + 1
    NumsOk (2 * H + 3 + ((2 * W.n ^ B + 2 : ℕ) + 3)) H Y (50 * Y * (4 * W.es.length + 1) + 50 * Y * (3 * U + 1)) (2 * D + 1) U W r B D := by
  intro Y
  have H0 : 0 ≤ H := (abs_nonneg _).trans hH.1.1
  have a1 : (0 : ℤ) ≤ (8 * W.n + 8) * W.n := by positivity
  have a2 : (0 : ℤ) ≤ 2 * (4 * W.n + 4) * H := mul_nonneg (by positivity) H0
  have Y0 : 1 ≤ Y := by show 1 ≤ 2 * (W.n : ℤ) + (8 * W.n + 8) * W.n + (W.n + 2 * (4 * W.n + 4) * H) + 1; omega
  have a3 : 0 ≤ 50 * Y * (4 * W.es.length + 1) := mul_nonneg (by omega) (by positivity)
  have a4 : 0 ≤ 50 * Y * (3 * U + 1) := mul_nonneg (by omega) (by positivity)
  exact ⟨hH.1, hH.2, Y0, by show _ ≤ 2 * (W.n : ℤ) + (8 * W.n + 8) * W.n + (W.n + 2 * (4 * W.n + 4) * H) + 1; omega, by show _ ≤ 2 * (W.n : ℤ) + (8 * W.n + 8) * W.n + (W.n + 2 * (4 * W.n + 4) * H) + 1; omega, by omega, by omega, by omega, by omega, le_rfl⟩

/-- The bound of all numbers of the searches, without the name of the first term. -/
def foundM (T H Y G : ℤ) (t n : ℕ) : ℤ := T + 4 * H + 6 * Y + 2 * (G * t) + t + n + bits n + 3

/-- **THE SIZE OF THE SEARCHES**, after `k` commands at the date `D`. -/
theorem found_sized (h : Body (sense (withNames T₀ B) B) N K Z Z' W r) (hr : r.Right ((sense (withNames T₀ B) B).of N Z Z') W N.S κ₀) (hW : W.Ok B) (hc : Calls W r) (h₀ : r.Upto k D)
    (hN : NumsOk (Φ := compose (withNames T₀ B) B) (N := N) (A := A) (A' := A') T H Y G t U W r B D) (hU : ∀ (m d : ℕ) (L : List Shift), r.cs[m]? = some (d, Cmd.expose L) → unitsOf L ≤ U) (hp : ∀ s ≤ r.I.loc W D, ∀ g ∈ (meaning W r).G.V s, PivOk H (Script.kit (Φ := compose (withNames T₀ B) B) (N := N) (A := A) (A' := A') r W k) g) :
    ∀ s ≤ r.I.loc W D, ∀ g ∈ (meaning W r).G.V s, ∀ n, Has r W k g → (r.play W.seed k).searches g.name = some n → Sized (foundM T H Y G t W.n + headOf g) (stN n) := by
  intro s hs g hg n has en
  obtain ⟨P, hP⟩ := exists_pays
  have Y0 : 0 ≤ Y := by have := hN.one; omega
  have sp := fun s hs g hg => space_of (κ₀ := κ₀) (P := P) (b₀ := bits W.n) h h₀ hs hg hN (hp s hs g hg)
  have key := hN.keys
  have F : FitsFind T H Y G t (bits W.n) U Z Z' W r κ₀ K P k D := ⟨sp, hU, Y0, (sp s hs g hg).tags, le_rfl, by omega⟩
  have a := found_all h hr hW hc hP h₀ F k le_rfl D le_rfl h₀ s hs g hg has n en
  obtain ⟨n', e1, e2, -⟩ := searched_of h hr hW hc hP h₀ k le_rfl D le_rfl h₀ s hs g hg has
  obtain rfl : n = n' := Option.some.inj (en.symm.trans e1)
  have ok := lab_ok (κ₀ := κ₀) (P := P) h hr hW h₀ hs hg
  have half := keyAt_half r k D
  exact st_sized ok (sp s hs g hg) Y0 (by omega) e2 a

end RangeLIS.Curve.Size
