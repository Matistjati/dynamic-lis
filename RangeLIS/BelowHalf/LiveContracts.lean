module

public import RangeLIS.BelowHalf.LiveDefs
public import RangeLIS.BelowHalf.StoreVec
public import RangeLIS.BelowHalf.MeetStep

/-!
# Part 5, one live weighted maximum: the contract

What the programs of `LiveDefs.lean` do and cost. The words `Shape`, `Rising`, `Top`, `Sits`, `Edit`, `MaskEnds` are those of `MeetDefs.lean`; one price is
`P.unit n κ = c · lg n ^ e · (κ + 1)`, where `n` bounds the number of rows and of arguments, and `κ` one call of a reader.

**Hypotheses.** `Base.Good`: the readers of the **initial** functions are right; this is what the cold selector gives (`Seed.Good` of `SelContracts.lean`). Nothing is
assumed about a later version except the reader of its matrix: no witness, no minimum and no restricted maximum. `Event.Reads`: the readers of the mask are right.

**The state.** `Is`: the four stores of `R` stand for the weights `b`, their maxima `G`, the gap and a monotone witness, for the matrix `M`.

**`LiveGood`.** Installation costs one price without readers. In every version the maximum at `x` and its first and last winner are read at one price.
Every event gives, at one price, the state of the new version, and exactly the arguments `J` whose maximum changes. The old version `R` is an input that
stays as it is, so `Is … R …` can be used again: that is persistence.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Dual

open Steps Store
open Meet (Shape Mat Rising Top Wins Sits Edit MaskEnds Up)
open DynLIS.CubeOuter (Price)

/-- The axes of `B` in the words of `MeetDefs.lean`, with the begins `ad` of the rows. -/
def Base.shape (B : Base) (ad : ℤ → ℤ) : Shape := ⟨B.lo, B.hi + 1, B.x1 + 1, ad⟩

/-- The initial functions and their readers: the weights `b`, the maxima `G`, the distances `g` with their minima, and the witness `u`. -/
structure Base.Good (B : Base) (κ : ℕ) (S : Shape) (M : Mat) (b G g u : ℤ → ℤ) : Prop where
  shape : S = B.shape S.adm
  some : B.lo ≤ B.hi
  begins : B.x0 = S.adm B.lo
  good : S.Good
  adm : ∀ z, S.Row z → (B.adm z).val = S.adm z ∧ (B.adm z).cost ≤ κ
  rising : Rising S M
  top : Top S b M G
  coldB : B.b.Reads κ B.lo B.hi b
  coldG : B.G.Reads κ B.x0 B.x1 G
  coldU : B.u.Reads κ B.lo B.hi u
  coldZ : B.z.Reads κ B.lo B.hi g ∧ B.z.Mins B.lo B.hi g
  gap : ∀ z x, Sits S M G z x → g z = G x - M z x - b z
  sit : ∀ z, S.Row z → Sits S M G z (u z)
  up : Up S u

/-- `m` reads the matrix `M` where it has an entry. Elsewhere nothing is assumed. -/
def ReadsMat (m : ℤ → ℤ → Steps ℤ) (κ : ℕ) (S : Shape) (M : Mat) : Prop := ∀ z x, S.Feas z x → (m z x).val = M z x ∧ (m z x).cost ≤ κ

/-- The readers of the mask `A` are right. Empty slices also have two (equal) ends, and all ends never increase: the directories of part 3 give such ends. -/
structure Event.Reads (E : Event) (κ : ℕ) (S : Shape) (A : ℤ → ℤ → Prop) (α β : ℤ → ℤ) : Prop where
  ends : MaskEnds S A α β
  rows : ∀ z, S.Row z → (E.rows z).val = (α z, β z) ∧ (E.rows z).cost ≤ κ
  cols : ∀ x, S.Col x → (∀ z, A z x ↔ (E.cols x).val.1 ≤ z ∧ z < (E.cols x).val.2) ∧ (E.cols x).cost ≤ κ
  cols_down : ∀ x y, S.Col x → S.Col y → x ≤ y → (E.cols y).val.1 ≤ (E.cols x).val.1 ∧ (E.cols y).val.2 ≤ (E.cols x).val.2
  hull : ∀ l h, let r := (E.hull l h).val;
    (∀ z x, l ≤ z → z ≤ h → A z x → r.1 ≤ z ∧ z ≤ r.2) ∧
    (r.1 ≤ r.2 → (l ≤ r.1 ∧ r.2 ≤ h) ∧ (∃ x, A r.1 x) ∧ ∃ x, A r.2 x) ∧ (E.hull l h).cost ≤ κ

/-- **The state.** `b₀ G₀ g₀ u₀` are the initial functions. -/
structure Is (B : Base) (S : Shape) (b₀ G₀ g₀ u₀ : ℤ → ℤ) (R : Roots) (M : Mat) (b G : ℤ → ℤ) : Prop where
  rising : Rising S M
  top : Top S b M G
  rootB : Vec.Is False b₀ B.lo B.hi R.b b
  rootG : Vec.Is False G₀ B.x0 B.x1 R.G G
  rootU : ∃ u, Vec.Is False u₀ B.lo B.hi R.u u ∧ (∀ z, S.Row z → Sits S M G z (u z)) ∧ Up S u
  rootZ : ∃ g, Vec.Is True g₀ B.lo B.hi R.z g ∧ ∀ z x, Sits S M G z x → g z = G x - M z x - b z

/-- One up or one down. -/
def sign (up : Bool) : ℤ := if up then 1 else -1

/-- What an event returns: the state of the new version with the maxima changed by `c` exactly on `J`, at the price `k`. -/
def Moves (B : Base) (S : Shape) (b₀ G₀ g₀ u₀ : ℤ → ℤ) (r : Steps (Roots × (ℤ × ℤ))) (M' : Mat) (b' G : ℤ → ℤ) (c : ℤ) (k : ℕ) : Prop :=
  Is B S b₀ G₀ g₀ u₀ r.val.1 M' b' (fun x => if r.val.2.1 ≤ x ∧ x ≤ r.val.2.2 then G x + c else G x) ∧
    (r.val.2.1 ≤ r.val.2.2 → B.x0 ≤ r.val.2.1 ∧ r.val.2.2 ≤ B.x1) ∧ r.cost ≤ k

def LiveGood (P : Price) : Prop := ∀ (n κ : ℕ) (B : Base) (S : Shape) (M₀ : Mat) (b₀ G₀ g₀ u₀ : ℤ → ℤ), B.Good κ S M₀ b₀ G₀ g₀ u₀ →
  B.hi - B.lo ≤ n → B.x1 - B.x0 ≤ n →
  (Is B S b₀ G₀ g₀ u₀ (start B).val M₀ b₀ G₀ ∧ (start B).cost ≤ P.unit n 0) ∧
  ∀ (R : Roots) (M : Mat) (b G : ℤ → ℤ) (m : ℤ → ℤ → Steps ℤ), Is B S b₀ G₀ g₀ u₀ R M b G → ReadsMat m κ S M →
    (∀ x, S.Col x → let r := ask B m R x
      r.val.1 = G x ∧ IsLeast {z | Wins S b M G z x} r.val.2.1 ∧ IsGreatest {z | Wins S b M G z x} r.val.2.2 ∧ r.cost ≤ P.unit n κ) ∧
    (∀ (up : Bool) (v w : ℤ), Moves B S b₀ G₀ g₀ u₀ (edit B m m R (Event.weight B up v w)) M
      (fun z => if v ≤ z ∧ z ≤ w then b z + sign up else b z) G (sign up) (P.unit n κ)) ∧
    ∀ (E : Event) (M' : Mat) (m' : ℤ → ℤ → Steps ℤ) (A : ℤ → ℤ → Prop) (α β : ℤ → ℤ), E.wt = none → ReadsMat m' κ S M' → Rising S M' →
      E.Reads κ S A α β → (if E.up then Edit S M M' A else Edit S M' M A) →
      Moves B S b₀ G₀ g₀ u₀ (edit B m m' R E) M' b G (sign E.up) (P.unit n κ)

end RangeLIS.BelowHalf.Dual
