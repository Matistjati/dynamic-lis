module

public import RangeLIS.BelowHalf.SelSeedDefs
public import RangeLIS.BelowHalf.StoreContracts
public import RangeLIS.BelowHalf.MeetDefs

/-!
# Part 4, the shared cold selector: the contracts

What the programs of `SelDefs.lean` and `SelSeedDefs.lean` do and cost. Prices as in `StoreContracts.lean`: `P.unit n κ = c · lg n ^ e · (κ + 1)`, where `n` bounds the number of
names, of sites and of arguments, and `κ` one call of a reader.

**Hypotheses.** `Family`: the entries that exist, orders of the domains, increasing differences of both matrices. `Reads`: the readers are right where an entry
exists; elsewhere nothing is assumed, so no program may use such a value. `Runs`: what a run of sites is. `Osc`: `o z` bounds the oscillation of
`M(z, ·) - M(z + 1, ·)` over the arguments that both rows have.

**Contracts.**
* **`SelGood`**: installation costs one price for each run, and one for each unit of the sum of all `o z`; then every question about every name, argument
  and interval of sites is answered (`Right`) at one price.
* **`TwoGood`**: two stages. `D` is the product of `A` and `M` over the marks; the answers are also those for `F` and `D`, with the extreme sites.
* **`ColdGood`**: for one name, the initial functions in the words of `MeetDefs.lean`, as `Cold.Reads` and `Cold.Mins` ask for them.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Sel

open Steps Ord
open RangeLIS.BelowHalf.Store (Cold)
open DynLIS.CubeOuter (Price)

/-! ### Hypotheses -/

/-- The name `i` has the sites `lo i …`, the site `z` has the arguments `ad z …`; both begin later for a later index. -/
structure Family (B : Frame) (F M : PMat) (lo ad : ℤ → ℤ) : Prop where
  okF : ∀ i z, F.ok i z ↔ (B.n0 ≤ i ∧ i ≤ B.n1) ∧ (B.s0 ≤ z ∧ z ≤ B.s1) ∧ lo i ≤ z
  okM : ∀ z x, M.ok z x ↔ (B.s0 ≤ z ∧ z ≤ B.s1) ∧ ad z ≤ x ∧ x ≤ B.x1
  lo_mono : ∀ i k, B.n0 ≤ i → i ≤ k → k ≤ B.n1 → lo i ≤ lo k
  ad_mono : ∀ z w, B.s0 ≤ z → z ≤ w → w ≤ B.s1 → ad z ≤ ad w
  incF : F.Inc
  incM : M.Inc

/-- `n` bounds the lengths of the three axes; there is a site. -/
structure Fits (B : Frame) (ad : ℤ → ℤ) (n : ℕ) : Prop where
  names : B.n1 - B.n0 ≤ n
  some : B.s0 ≤ B.s1
  sites : B.s1 - B.s0 ≤ n
  args : B.x1 - ad B.s0 ≤ n

/-- The readers are right, and take at most `κ` steps, where they have to be. -/
structure Src.Reads (S : Src) (κ : ℕ) (B : Frame) (F M : PMat) (lo ad : ℤ → ℤ) : Prop where
  F : ∀ i z, F.ok i z → (S.F i z).val = F.val i z ∧ (S.F i z).cost ≤ κ
  M : ∀ z x, M.ok z x → (S.M z x).val = M.val z x ∧ (S.M z x).cost ≤ κ
  low : ∀ i, B.n0 ≤ i → i ≤ B.n1 → (S.low i).val = lo i ∧ (S.low i).cost ≤ κ
  adm : ∀ z, B.s0 ≤ z → z ≤ B.s1 → (S.adm z).val = ad z ∧ (S.adm z).cost ≤ κ

/-- New runs begin at the sites of `es`. Two neighbours of one run have the same row of `M` where both have it, and the later one never has less weight. -/
structure Runs (B : Frame) (F M : PMat) (es : List ℤ) : Prop where
  sorted : es.Pairwise (· < ·)
  range : ∀ e ∈ es, B.s0 < e ∧ e ≤ B.s1
  row : ∀ z x, z + 1 ∉ es → M.ok z x → M.ok (z + 1) x → M.val z x = M.val (z + 1) x
  rise : ∀ i z, z + 1 ∉ es → F.ok i z → F.ok i (z + 1) → F.val i z ≤ F.val i (z + 1)

/-- The oscillation of the difference of two neighbouring rows, over their common arguments. -/
def Osc (M : PMat) (o : ℤ → ℕ) : Prop := ∀ z x y, M.ok z x → M.ok (z + 1) x → M.ok z y → M.ok (z + 1) y →
  (M.val z x - M.val (z + 1) x) - (M.val z y - M.val (z + 1) y) ≤ o z

/-! ### Answers -/

/-- Only the sites `a … b`. -/
def within (A : PMat) (a b : ℤ) : PMat := A.only (fun _ => True) fun z => a ≤ z ∧ z ≤ b

/-- The right answer for row `x` of `A`: the maximum, the first and the last site that attain it. -/
def IsAnswer (A : PMat) (x : ℤ) : Option (ℤ × ℤ × ℤ) → Prop
  | none => ∀ z, ¬ A.ok x z
  | some (v, l, g) => Best A x v ∧ Least A x l ∧ Greatest A x g

def IsBest (A : PMat) (x : ℤ) : Option ℤ → Prop
  | none => ∀ z, ¬ A.ok x z
  | some v => Best A x v

/-- The tree answers every question right, in at most `κ` steps. -/
def Right (S : Src) (B : Frame) (T : Tree) (F M : PMat) (κ : ℕ) : Prop := ∀ i x a b, B.n0 ≤ i → i ≤ B.n1 → x ≤ B.x1 →
  (IsAnswer (within (offer F M i) a b) x (T.read S B i x a b).val ∧ (T.read S B i x a b).cost ≤ κ) ∧
    IsBest (within (offer F M i) a b) x (T.best S B i x a b).val ∧ (T.best S B i x a b).cost ≤ κ

/-! ### One stage -/

/-- **The shared selector.** -/
def SelGood (P : Price) : Prop := ∀ (n κ : ℕ) (B : Frame) (S : Src) (F M : PMat) (lo ad : ℤ → ℤ) (es : List ℤ) (o : ℤ → ℕ),
  Family B F M lo ad → Fits B ad n → S.Reads κ B F M lo ad → Runs B F M es → Osc M o → let T := Tree.build S B es
    T.cost ≤ P.unit n κ * (1 + es.length + ∑ z ∈ Finset.Ico B.s0 B.s1, o z) ∧ Right S B T.val F M (P.unit n κ)

/-! ### Two stages -/

/-- The readers of a layer are right. -/
structure Layer.Reads (L : Layer) (κ : ℕ) (B : Frame2) (F A M : PMat) (lo up ad : ℤ → ℤ) : Prop where
  one : L.src1.Reads κ B.one F A lo up
  M : ∀ p x, M.ok p x → (L.M p x).val = M.val p x ∧ (L.M p x).cost ≤ κ
  adm : ∀ p, B.p0 ≤ p → p ≤ B.p1 → (L.adm p).val = ad p ∧ (L.adm p).cost ≤ κ

/-- The second matrix of a layer: marks against terminals. -/
structure Family2 (B : Frame2) (M : PMat) (ad : ℤ → ℤ) : Prop where
  okM : ∀ p x, M.ok p x ↔ (B.p0 ≤ p ∧ p ≤ B.p1) ∧ ad p ≤ x ∧ x ≤ B.x1
  ad_mono : ∀ p q, B.p0 ≤ p → p ≤ q → q ≤ B.p1 → ad p ≤ ad q
  incM : M.Inc

/-- **Two stages.** The first line of the conclusion is the installation, the second is about the marks, the third about the sites. `C` has the maxima of the
first stage, `D` those of `A(z, p) + M(p, x)` over the marks. -/
def TwoGood (P : Price) : Prop := ∀ (n κ : ℕ) (B : Frame2) (L : Layer) (F A M C D : PMat) (lo up ad : ℤ → ℤ) (es : List ℤ) (o o' : ℤ → ℕ),
  Family B.one F A lo up → Family2 B M ad → Fits B.one up n → Fits B.two ad n → (∀ z, B.s0 ≤ z → z ≤ B.s1 → B.p0 ≤ up z ∧ up z ≤ B.p1 + 1) →
  L.Reads κ B F A M lo up ad → Runs B.one F A es → Osc A o → Osc M o' → IsProd F A C → IsProd A M D → let T := Two.build L B es
    T.cost ≤ P.unit n κ * (1 + es.length + (B.p1 - B.p0).toNat + ∑ z ∈ Finset.Ico B.s0 B.s1, o z + ∑ p ∈ Finset.Ico B.p0 B.p1, o' p) ∧
    (Right L.src1 B.one T.val.one F A (P.unit n κ) ∧ Right (L.src2 B T.val.one) B.two T.val.two C M (P.unit n κ)) ∧
    ∀ i x, B.n0 ≤ i → i ≤ B.n1 → x ≤ B.x1 → IsAnswer (offer F D i) x (T.val.sites L B i x).val ∧ (T.val.sites L B i x).cost ≤ P.unit n κ

/-! ### One name -/

/-- The rows and arguments of the name in the form of `MeetDefs.lean`. -/
def Seed.shape (s : Seed) (B : Frame) (ad : ℤ → ℤ) : Meet.Shape := ⟨s.lo, s.hi + 1, B.x1 + 1, ad⟩

/-- What the readers give for the weights `b`: the maximum `G`, its first and last winner, the distances `h - b` with all their minima, and the first
minimizer `u` of each row. -/
structure Seed.Good (s : Seed) (S : Src) (B : Frame) (T : Tree) (M : PMat) (ad b : ℤ → ℤ) (κ : ℕ) (G g u : ℤ → ℤ) : Prop where
  shape : (s.shape B ad).Good
  rising : Meet.Rising (s.shape B ad) M.val
  top : Meet.Top (s.shape B ad) b M.val G
  coldB : (s.coldB S).Reads κ s.lo s.hi b
  coldG : (s.coldG S B T).Reads κ (ad s.lo) B.x1 G
  ext : ∀ x, ad s.lo ≤ x → x ≤ B.x1 → (s.ext S B T x).cost ≤ κ ∧ (s.ext S B T x).val.1 = G x ∧
    IsLeast {z | Meet.Wins (s.shape B ad) b M.val G z x} (s.ext S B T x).val.2.1 ∧ IsGreatest {z | Meet.Wins (s.shape B ad) b M.val G z x} (s.ext S B T x).val.2.2
  gap : ∀ z x, Meet.Sits (s.shape B ad) M.val G z x → g z = G x - M.val z x - b z
  coldGap : (s.coldGap S B T).Reads κ s.lo s.hi g ∧ (s.coldGap S B T).Mins s.lo s.hi g
  coldU : (s.coldU S B T).Reads κ s.lo s.hi u
  wit : ∀ z, s.lo ≤ z → z ≤ s.hi → IsLeast {x | Meet.Sits (s.shape B ad) M.val G z x} (u z)
  up : Meet.Up (s.shape B ad) u

/-- **The initial state of one name**, for any tree that answers right: `none` exactly if no site of the name has an argument. -/
def ColdGood (P : Price) : Prop := ∀ (n κ κ' : ℕ) (B : Frame) (S : Src) (T : Tree) (F M : PMat) (lo ad : ℤ → ℤ) (i c : ℤ),
  Family B F M lo ad → Fits B ad n → S.Reads κ B F M lo ad → κ ≤ κ' → Right S B T F M κ' → B.n0 ≤ i → i ≤ B.n1 → let r := Seed.make S B i c
    r.cost ≤ P.unit n κ ∧ match r.val with
      | none => ∀ z x, ¬ (F.ok i z ∧ M.ok z x)
      | some s => (∀ z, F.ok i z ∧ (∃ x, M.ok z x) ↔ s.lo ≤ z ∧ z ≤ s.hi) ∧
        ∃ G g u, s.Good S B T M ad (fun z => F.val i z - c) (P.unit n κ') G g u

end RangeLIS.BelowHalf.Sel
