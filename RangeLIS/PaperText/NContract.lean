import RangeLIS.CubeBlock.Programs

/-! # The contract of one side of a layer

`SideGoodT`: the contract `SideGood` of the library, and a better bound for the build: `Õ(m + r + 1 + H/T)` steps for `m` points, `r` sources and height at most `H`. With `H ≤ m`
this is `Õ(m + r + 1)`: "The build takes `Õ(m_ν+1)` time for each strip, besides the turns of the staircases, and `Õ(m_W+r)` for the static scores and the staircases" (lem:layer). -/

set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube

open WaveLIS DirectLIS DynLIS.CubeOuter DynLIS.CubeBlock

structure SideGoodT {σ : Type} (O : SideOps σ) (inv : ℕ → ℕ → ℕ → ℤ → ℤ → (ℤ → ℤ) → List Point → σ → Grid → ℕ → Prop) (R : Price) : Prop where
  good : SideGood O inv R
  build : ∀ (n T H : ℕ) (X Y : ℤ) (V : ℤ → ℤ) (src : List Point), 1 ≤ T → 0 ≤ X → 0 ≤ Y → X + Y ≤ n → IsCut X Y V → Antichain src → src.length ≤ n →
    (∀ p ∈ src, vertex V (p.2 - p.1) = p ∧ 0 ≤ p.1 ∧ p.1 ≤ X ∧ 0 ≤ p.2 ∧ p.2 ≤ Y) → ∀ v Z, InGrid X Y Z →
    (∀ z ∈ Z, Past V z ∧ ∀ p ∈ src, z.1 ≠ p.1 ∧ z.2 ≠ p.2) → DynLIS.lis (Z.map Prod.snd) ≤ H →
      (O.build n T X Y v src Z).cost ≤ R.unit n 0 * (Z.length + src.length + 1 + H / T)

end RangeLIS.PaperText.Cube
