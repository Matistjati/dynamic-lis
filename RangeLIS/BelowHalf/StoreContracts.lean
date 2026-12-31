module

public import RangeLIS.BelowHalf.StoreFindDefs
public import RangeLIS.BelowHalf.OrderDefs

/-!
# Part 3, stores: the contracts

What the programs of `StoreDefs.lean` and `StoreFindDefs.lean` do and cost. Every bound is one price `P.unit n κ = c · lg n ^ e · (κ + 1)`
(`CubeOuter/Spec.lean`), where `n` bounds the length of the orders and `κ` one reading of the initial data or of a test. The numbers `c`, `e` do not
depend on anything else. Proofs: `StoreVec.lean` (`vecGood`), `StoreArr.lean` (`tableGood`), `StoreFind.lean` (`findGood`), `StoreMask.lean` (`maskGood`, `clipGood`).

* **`VecGood`**. `mins` says whether minima are asked of the store; only then the reader of minima has to be right. `inv mins f lo hi v F`: the store
  `v` on `lo … hi`, started from the function `f`, stands for `F`. An interval `l … h` of a change may stick out of `lo … hi`, and it may be
  empty. The input `v` is not changed, so it can be used again.
* **`MaskGood`**. If the rectangles together are a mask (`Box`), the directory gives for every row, empty or not, the ends `a z`, `b z` of
  `Ends`, and the next nonempty rows; the same with rows and columns exchanged. `ClipGood`: the same after restriction of both axes.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Store

open Steps DynLIS.CubeBlock Ord
open DynLIS.CubeOuter (Price)
open DynLIS.CubeBlock.K3 (Up Down)

/-! ### Vocabulary -/

/-- `m` is the least value of `f` on `l … h`. -/
def IsLow (f : ℤ → ℤ) (l h m : ℤ) : Prop := (∃ i, l ≤ i ∧ i ≤ h ∧ f i = m) ∧ ∀ i, l ≤ i → i ≤ h → m ≤ f i

/-- The first place in `l … h` with a value at most `c`, or `none` if there is none. -/
def IsFirst (f : ℤ → ℤ) (l h c : ℤ) : Option ℤ → Prop
  | none => ∀ i, l ≤ i → i ≤ h → c < f i
  | some i => (l ≤ i ∧ i ≤ h ∧ f i ≤ c) ∧ ∀ j, l ≤ j → j < i → c < f j

/-- The last place. -/
def IsLast (f : ℤ → ℤ) (l h c : ℤ) : Option ℤ → Prop
  | none => ∀ i, l ≤ i → i ≤ h → c < f i
  | some i => (l ≤ i ∧ i ≤ h ∧ f i ≤ c) ∧ ∀ j, i < j → j ≤ h → c < f j

/-- The readers of the initial function `f` on `lo … hi` take at most `κ` steps, and the reader of its values is right. -/
structure Cold.Reads (C : Cold) (κ : ℕ) (lo hi : ℤ) (f : ℤ → ℤ) : Prop where
  val : ∀ i, lo ≤ i → i ≤ hi → (C.at' i).val = f i
  cost : ∀ i, lo ≤ i → i ≤ hi → (C.at' i).cost ≤ κ
  least_cost : ∀ l h, lo ≤ l → l ≤ h → h ≤ hi → (C.least l h).cost ≤ κ

/-- The reader of its minima is right too. -/
def Cold.Mins (C : Cold) (lo hi : ℤ) (f : ℤ → ℤ) : Prop := ∀ l h, lo ≤ l → l ≤ h → h ≤ hi → IsLow f l h (C.least l h).val

/-! ### The lazy store -/

def VecGood (inv : Prop → (ℤ → ℤ) → ℤ → ℤ → Vec → (ℤ → ℤ) → Prop) (P : Price) : Prop :=
  ∀ (n κ : ℕ) (lo hi : ℤ) (C : Cold) (f : ℤ → ℤ), lo ≤ hi → hi - lo ≤ n → C.Reads κ lo hi f →
    ((∀ mins, inv mins f lo hi (Vec.start lo hi).val f) ∧ (Vec.start lo hi).cost ≤ P.unit n 0) ∧
    ∀ (mins : Prop) (v : Vec) (F : ℤ → ℤ), (mins → C.Mins lo hi f) → inv mins f lo hi v F →
      (∀ i, lo ≤ i → i ≤ hi → (v.get C i).val = F i ∧ (v.get C i).cost ≤ P.unit n κ) ∧
      (∀ l h c, inv mins f lo hi (v.add C l h c).val (fun i => if l ≤ i ∧ i ≤ h then F i + c else F i) ∧ (v.add C l h c).cost ≤ P.unit n κ) ∧
      (∀ l h c, inv mins f lo hi (v.set C l h c).val (fun i => if l ≤ i ∧ i ≤ h then c else F i) ∧ (v.set C l h c).cost ≤ P.unit n κ) ∧
      (mins → (∀ l h, lo ≤ l → l ≤ h → h ≤ hi → IsLow F l h (v.least C l h).val ∧ (v.least C l h).cost ≤ P.unit n κ) ∧
        ∀ l h c, lo ≤ l → h ≤ hi → (IsFirst F l h c (v.firstLe C l h c).val ∧ (v.firstLe C l h c).cost ≤ P.unit n κ) ∧
          IsLast F l h c (v.lastLe C l h c).val ∧ (v.lastLe C l h c).cost ≤ P.unit n κ)

/-- An array with shared parts. -/
def TableGood (inv : {α : Type} → ℤ → ℤ → Table α → (ℤ → Option α) → Prop) (P : Price) : Prop :=
  ∀ (α : Type) (n : ℕ) (lo hi : ℤ), lo ≤ hi → hi - lo ≤ n →
    (inv lo hi (Table.start (α := α) lo hi).val (fun _ => none) ∧ (Table.start (α := α) lo hi).cost ≤ P.unit n 0) ∧
    ∀ (T : Table α) (F : ℤ → Option α), inv lo hi T F → ∀ i, lo ≤ i → i ≤ hi →
      ((T.get i).val = F i ∧ (T.get i).cost ≤ P.unit n 0) ∧
      ∀ x, inv lo hi (T.put i x).val (fun j => if j = i then some x else F j) ∧ (T.put i x).cost ≤ P.unit n 0

/-! ### Searches -/

/-- `g` never decreases, or never increases, on `lo … hi`. -/
def Mono (g : ℤ → ℤ) (lo hi : ℤ) : Prop :=
  (∀ i j, lo ≤ i → i ≤ j → j ≤ hi → g i ≤ g j) ∨ ∀ i j, lo ≤ i → i ≤ j → j ≤ hi → g j ≤ g i

/-- The intervals of the list are adjacent and nonempty, begin at `lo`, end at `hi`, and carry the values of `g`. -/
def Splits (g : ℤ → ℤ) (hi : ℤ) : ℤ → List (ℤ × ℤ × ℤ) → Prop
  | lo, [] => hi < lo
  | lo, r :: rs => (r.1 = lo ∧ lo ≤ r.2.1 ∧ r.2.1 ≤ hi) ∧ (∀ i, lo ≤ i → i ≤ r.2.1 → g i = r.2.2) ∧ Splits g hi (r.2.1 + 1) rs

/-- `κ` bounds one call of a test. A list of `runs` has at most as many members as `g` has values, for a monotone `g`. -/
def FindGood (P : Price) : Prop := ∀ (n κ : ℕ) (lo hi : ℤ), hi - lo ≤ n →
  (∀ p q, Up lo hi p → Down lo hi q → (∀ i, lo ≤ i → i ≤ hi → (p i).cost ≤ κ ∧ (q i).cost ≤ κ) →
    (∀ i, lo ≤ i → i ≤ hi → ((p i).val = true ∧ (q i).val = true ↔ (both lo hi p q).val.1 ≤ i ∧ i ≤ (both lo hi p q).val.2)) ∧
    (lo ≤ hi + 1 → lo ≤ (both lo hi p q).val.1 ∧ (both lo hi p q).val.2 ≤ hi) ∧ (both lo hi p q).cost ≤ P.unit n κ) ∧
  (∀ m p, lo ≤ m → m ≤ hi → (p m).val = true → (∀ i j k, lo ≤ i → i ≤ j → j ≤ k → k ≤ hi → (p i).val = true → (p k).val = true → (p j).val = true) →
    (∀ i, lo ≤ i → i ≤ hi → (p i).cost ≤ κ) →
    (∀ i, lo ≤ i → i ≤ hi → ((p i).val = true ↔ (around lo hi m p).val.1 ≤ i ∧ i ≤ (around lo hi m p).val.2)) ∧
    (lo ≤ (around lo hi m p).val.1 ∧ (around lo hi m p).val.2 ≤ hi) ∧ (around lo hi m p).cost ≤ P.unit n κ) ∧
  ∀ (g : ℤ → Steps ℤ) (V : Finset ℤ), Mono (fun i => (g i).val) lo hi → (∀ i, lo ≤ i → i ≤ hi → (g i).val ∈ V ∧ (g i).cost ≤ κ) →
    Splits (fun i => (g i).val) hi lo (runs g hi lo).val ∧ (runs g hi lo).val.length ≤ V.card ∧ (runs g hi lo).cost ≤ P.unit n κ * (V.card + 1)

/-! ### Masks -/

def Rect.Has (r : Rect) (z x : ℤ) : Prop := (r.a ≤ z ∧ z < r.b) ∧ r.u ≤ x ∧ x < r.v

/-- The rows are in `R … R'`, the columns in `L … L'`. -/
def Rect.In (r : Rect) (R R' L L' : ℤ) : Prop := (R ≤ r.a ∧ r.b ≤ R' + 1) ∧ L ≤ r.u ∧ r.v ≤ L' + 1

/-- What a directory of the rows of `D` answers, for the rows `-n … n`; `a`, `b` are the ends of all slices, in `L … U`. -/
structure DirReads (n κ : ℕ) (L U : ℤ) (T : Dir) (D : ℤ → ℤ → Prop) (a b : ℤ → ℤ) : Prop where
  is_ends : Ends D a b
  range : ∀ z, L ≤ a z ∧ b z ≤ U
  ends : ∀ z, Fit n z → (T.ends z).val = (a z, b z) ∧ (T.ends z).cost ≤ κ
  succ : ∀ z, Fit n z → (z ≤ (T.succ z).val ∧ ((T.succ z).val ≤ n → ∃ x, D (T.succ z).val x) ∧ ∀ w x, z ≤ w → D w x → (T.succ z).val ≤ w) ∧
    (T.succ z).cost ≤ κ
  pred : ∀ z, Fit n z → ((T.pred z).val ≤ z ∧ (-n ≤ (T.pred z).val → ∃ x, D (T.pred z).val x) ∧ ∀ w x, w ≤ z → D w x → w ≤ (T.pred z).val) ∧
    (T.pred z).cost ≤ κ

def MaskGood (P : Price) : Prop := ∀ (n : ℕ) (R R' L L' : ℤ) (rs : List Rect), -n ≤ R → R ≤ R' → R' ≤ n → -n ≤ L → L ≤ L' → L' ≤ n →
  (∀ r ∈ rs, r.In R R' L L') → Box (fun z x => ∃ r ∈ rs, r.Has z x) → let M := Mask.build n R R' L L' rs
  (∃ a b, DirReads n (P.unit n 0) L (L' + 1) M.val.rows (fun z x => ∃ r ∈ rs, r.Has z x) a b) ∧
    (∃ a b, DirReads n (P.unit n 0) R (R' + 1) M.val.cols (fun x z => ∃ r ∈ rs, r.Has z x) a b) ∧ M.cost ≤ P.unit n 0 * (rs.length + 1)

/-- Rows `p … q` and columns `c … d` of the mask `D`, for one name. Only `make` searches. -/
def ClipGood (P : Price) : Prop := ∀ (n κ : ℕ) (L U : ℤ) (T : Dir) (D : ℤ → ℤ → Prop) (a b : ℤ → ℤ) (p q c d : ℤ), DirReads n κ L U T D a b →
  -n ≤ p → p ≤ q → q ≤ n → c ≤ d → let K := Clip.make T p q c d
  let D' := fun z x => D z x ∧ (p ≤ z ∧ z ≤ q) ∧ c ≤ x ∧ x ≤ d
  K.cost ≤ P.unit n κ ∧
  (∀ z, p ≤ z → z ≤ q → (K.val.ends T z).val = (clampI c d (a z), clampI c d (b z)) ∧ (K.val.ends T z).cost ≤ P.unit n κ ∧
    ∀ x, D' z x ↔ (K.val.ends T z).val.1 ≤ x ∧ x < (K.val.ends T z).val.2) ∧
  ∀ l h, let r := K.val.hull T l h
    (∀ z x, l ≤ z → z ≤ h → D' z x → r.val.1 ≤ z ∧ z ≤ r.val.2) ∧
    (r.val.1 ≤ r.val.2 → (l ≤ r.val.1 ∧ r.val.2 ≤ h) ∧ (∃ x, D' r.val.1 x) ∧ ∃ x, D' r.val.2 x) ∧ r.cost ≤ P.unit n κ

end RangeLIS.BelowHalf.Store
