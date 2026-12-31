import RangeLIS.BelowHalf.PieceCell

/-!
# One live maximum as the text has it (a section of an earlier version of the text, `lem:live`): the programs and their contract

Definitions and statements only.  `liveStartT`, `readT`, `changeT` are the procedures *Start*, reading and `Change` of the section "One live maximum"; the docstrings quote the sentences that they carry out.  `CellT`: one live maximum of
one input, with its initial functions from the selector of `lem:shared`.  Proofs: `liveGoodT` (`JMain.lean`) and `cellGoodT` (`JCell.lean`).

**Rows** `B.lo … B.hi`, **columns** `B.x0 … B.x1`; row `s` is feasible from `B.adm s = a(s)` on.  `m s z` reads the score `σ(s,z)` of the state that is asked about; it is an argument and not stored.  `B.b`, `B.G`, `B.z`, `B.u` read the initial
weights, maxima, slack (with minima) and witnesses, from the initial state only (`Sel.Seed`).  An interval of columns `[i₀,i₁]` that belongs to a row is the pair `(i₀, i₁+1)`; intervals `J` and intervals of rows are pairs with both ends.

**Taken from the library as they are**, since they are what the text says: `Dual.gapAt` is `f_s(z)`; `Dual.span`: the ends of a contact from one of its columns, by two binary searches; `Dual.tied`: the rows with `z ∈ I(s)`; `Dual.meets`,
`Dual.below`, `Dual.above`: the rows of `lem:meeting`, (a) and the two cases of (b); `Dual.Event`: the ends of a patch and of its restriction (`Dual.Event.clip`), or an interval of rows whose weights change.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Dual
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins Sits Edit MaskEnds Up)
open RangeLIS.BelowHalf.Sel (Seed)
open DynLIS.CubeOuter (Price)

/-! ### What is stored -/

/-- One version.  "We keep three stores (`sec:stores`): `g`, the slack `e` with minima, and a *witness* `u(s) ∈ I(s)` for each row, such that `u` does not decrease with `s`." -/
structure LiveT where
  g : Vec
  e : Vec
  u : Vec

/-- **Start.**  "So nothing has to be computed at the start. All initial values are computed when they are needed, from the initial weights and scores and not from a later state." -/
def liveStartT (B : Base) : Steps LiveT := do
  let g ← Vec.start B.x0 B.x1
  let e ← Vec.start B.lo B.hi
  let u ← Vec.start B.lo B.hi
  return ⟨g, e, u⟩

/-- "Since `h(s) = f_s(u(s))`, `lem:contact` (a) gives the ends of `I(s)` by two binary searches, to the left and to the right of `u(s)`." -/
def contactT (B : Base) (m : ℤ → ℤ → Steps ℤ) (R : LiveT) (s : ℤ) : Steps (ℤ × ℤ) := do
  let w ← R.u.get B.u s
  span B m (R.g.get B.G) s w

/-- **Reading.**  "For a column `z` the rows with `z ∈ I(s)` … form an interval, which we find by binary search. By `eq:contact` its first and its last row with slack `0` are the least and the greatest best row at `z`." -/
def readT (B : Base) (m : ℤ → ℤ → Steps ℤ) (R : LiveT) (z : ℤ) : Steps (ℤ × ℤ × ℤ) := do
  let v ← R.g.get B.G z
  let r ← tied B (contactT B m R) z
  let l ← R.e.firstLe B.z r.1 r.2 0
  let h ← R.e.lastLe B.z r.1 r.2 0
  return (v, l.getD B.lo, h.getD B.lo)

/-! ### The interval `J` -/

/-- The test `z ∈ J` in the lower state: "by `eq:contact` we look for a zero of `e` among the rows with `z ∈ I(s)` that are in `[r₀(z),r₁(z)]`. Both are intervals of rows." -/
def inJT (B : Base) (m : ℤ → ℤ → Steps ℤ) (R : LiveT) (E : Event) (z : ℤ) : Steps Bool := do
  let r ← tied B (contactT B m R) z
  let a ← E.cols z
  let s ← R.e.firstLe B.z (max r.1 a.1) (min r.2 (a.2 - 1)) 0
  return s.isSome

/-- "find a row `s` with `e(s) = 0` in `[r₀,r₁]`, or for a patch among the rows whose contact meets the patch; … take a column `y` of `I(s)` that belongs to the change".  For a patch the rows are those of `lem:meeting` (a), "where `W` is the set
of all columns. We take the first zero of the store `e` in this interval."  `none`: there is no such row. -/
def columnT (B : Base) (m : ℤ → ℤ → Steps ℤ) (R : LiveT) (E : Event) : Steps (Option ℤ) := do
  match E.wt with
  | some w =>
    let s ← R.e.firstLe B.z (max B.lo w.1) (min B.hi w.2) 0
    match s with
    | none => return none
    | some s =>
      let y ← R.u.get B.u s
      return some y
  | none =>
    let r ← meets B (contactT B m R) E B.x0 B.x1
    let s ← R.e.firstLe B.z (max B.lo r.1) (min B.hi r.2) 0
    match s with
    | none => return none
    | some s =>
      let i ← contactT B m R s
      let a ← E.rows s
      return some (max i.1 a.1)

/-- **The interval `J`**, from the present state.  "if `τ = -1`: find `J` by `lem:change` with the least and the greatest best rows of the present state; else … if there is none, `J := ∅`, else … find the ends of `J` by binary search to both sides
of `y`". -/
def intervalT (B : Base) (m : ℤ → ℤ → Steps ℤ) (R : LiveT) (E : Event) : Steps (ℤ × ℤ) := do
  if E.up then
    let y ← columnT B m R E
    match y with
    | none => return (B.x0, B.x0 - 1)
    | some y => around B.x0 B.x1 y (inJT B m R E)
  else gains B.x0 B.x1 (fun z => do let r ← readT B m R z; return r.2) E.cols

/-! ### The new contacts -/

/-- The first of the cuts `c₁, …, c₄` behind `a`, and at most `t`. -/
def nextCutT (c₁ c₂ c₃ c₄ t a : ℤ) : ℤ :=
  let f := fun c => if a < c then min c t else t
  min (min (f c₁) (f c₂)) (min (f c₃) (f c₄))

/-- "So the columns `z ≥ a(s)` are cut into at most five intervals on which `f'_s - f_s` is constant. On each of them `f'_s` is smallest at the column nearest to `u(s)`": the least value of `f` at these columns, and a column where it has it.  The
intervals from the column `a` on, at most `d` of them; `t` is behind the last column, `w = u(s)`. -/
def lowestT (f : ℤ → Steps ℤ) (c₁ c₂ c₃ c₄ t w : ℤ) : ℕ → ℤ → Steps (Option (ℤ × ℤ))
  | 0, _ => do tick; return none
  | d + 1, a => do
    tick
    if t ≤ a then return none
    else
      let y := max a (min w (nextCutT c₁ c₂ c₃ c₄ t a - 1))
      let v ← f y
      let o ← lowestT f c₁ c₂ c₃ c₄ t w d (nextCutT c₁ c₂ c₃ c₄ t a)
      return match o with
        | none => some (v, y)
        | some p => if v ≤ p.1 then some (v, y) else some p

/-- **`eq:newcontact`**: "one of at most five columns is in `I'(s)`, and two binary searches give the ends of `I'(s)`."  `m` and `g` read the new state, `u` the old witness; the cuts are the first columns of `J` and of `[c₀(s),c₁(s)]` and the columns
behind them. -/
def newContactT (B : Base) (m : ℤ → ℤ → Steps ℤ) (g u : ℤ → Steps ℤ) (E : Event) (J : ℤ × ℤ) (s : ℤ) : Steps (ℤ × ℤ) := do
  let w ← u s
  let a ← B.adm s
  let c ← E.rows s
  let o ← lowestT (gapAt m g s) J.1 (J.2 + 1) c.1 c.2 (B.x1 + 1) w 5 a
  span B m g s (o.getD (0, w)).2

/-! ### The new slack -/

/-- **The new slack**, `eq:drops`.  `lower`, `higher`: the contacts in the lower and in the higher state.  "A condition with `A_s ∖ J` is about the contact in the lower state … So we can use `lem:meeting` (a), with the two parts of the columns outside
`J` as `W`; an empty part is left out, and if `J = ∅`, then `W` is the set of all columns. A condition with `J ∖ A_s` is a case of `lem:meeting` (b) with `W = J`, and there are no such rows if `J = ∅`. … If there are two, then no row is in both. So the
numbers `-1` and `+1` can be added to each interval by itself." -/
def slackT (B : Base) (e : Vec) (E : Event) (J : ℤ × ℤ) (lower higher : ℤ → Steps (ℤ × ℤ)) (τ : ℤ) : Steps Vec := do
  if J.1 ≤ J.2 then
    let r ← meets B lower E B.x0 (J.1 - 1)
    let e ← e.add B.z r.1 r.2 (-τ)
    let r ← meets B lower E (J.2 + 1) B.x1
    let e ← e.add B.z r.1 r.2 (-τ)
    let r ← below B higher E J.1 J.2
    let e ← e.add B.z r.1 r.2 τ
    let r ← above B higher E J.1 J.2
    e.add B.z r.1 r.2 τ
  else
    let r ← meets B lower E B.x0 B.x1
    e.add B.z r.1 r.2 (-τ)

/-- "and by `-τ` on `[r₀,r₁]` if the weights change" -/
def slackWT (B : Base) (e : Vec) (E : Event) (τ : ℤ) : Steps Vec :=
  match E.wt with
  | none => return e
  | some w => e.add B.z w.1 w.2 (-τ)

/-! ### The new witness -/

/-- "`u'(s) :=` the element of `I'(s)` nearest to `u(s)`" -/
def nearestT (I : ℤ → Steps (ℤ × ℤ)) (u : ℤ → Steps ℤ) (s : ℤ) : Steps ℤ := do
  let i ← I s
  let w ← u s
  return min (max w i.1) (i.2 - 1)

/-- The eight functions `φ` of `lem:eight`: "`j₀-1`, `j₀`, `j₁`, `j₁+1`, `c₀(s)-1`, `c₀(s)`, `c₁(s)`, `c₁(s)+1`". -/
def eightT (E : Event) (J : ℤ × ℤ) (k : ℕ) (s : ℤ) : Steps ℤ :=
  if k = 0 then return J.1 - 1
  else if k = 1 then return J.1
  else if k = 2 then return J.2
  else if k = 3 then return J.2 + 1
  else do
    let c ← E.rows s
    if k = 4 then return c.1 - 1
    else if k = 5 then return c.1
    else if k = 6 then return c.2 - 1
    else return c.2

/-- "For each `φ` we find the interval by binary search, because `u'(s) - φ(s)` does not decrease, and write the constant into the store `u`. The values `u'(s)` are computed for this from the old version of `u`. Rows outside of the eight intervals keep
their witness."  `w` computes `u'`, `φ k` is function number `k`.  The constant is read as `u'` of the first row of the interval. -/
def writeT (B : Base) (w : ℤ → Steps ℤ) (φ : ℕ → ℤ → Steps ℤ) : List ℕ → Vec → Steps Vec
  | [], v => do tick; return v
  | k :: ks, v => do
    tick
    let r ← both B.lo B.hi
      (fun s => do let x ← w s; let y ← φ k s; return decide (0 ≤ x - y))
      (fun s => do let x ← w s; let y ← φ k s; return decide (x - y ≤ 0))
    if r.1 ≤ r.2 then
      let c ← w r.1
      let v' ← v.set B.u r.1 r.2 c
      writeT B w φ ks v'
    else writeT B w φ ks v

/-! ### The change -/

/-- **`Change`**: "a patch with sign `τ`, or `τ` added to the weights of the rows `[r₀,r₁]`. Returns `J` and a new version."  `m` reads the scores before and `m'` those after the change.  "if `J = ∅`, leave out the first four of the following
numbers". -/
def changeT (B : Base) (m m' : ℤ → ℤ → Steps ℤ) (R : LiveT) (E : Event) : Steps (LiveT × (ℤ × ℤ)) := do
  let τ : ℤ := if E.up then 1 else -1
  let J ← intervalT B m R E
  let g ← R.g.add B.G J.1 J.2 τ
  let old := contactT B m R
  let new := newContactT B m' (g.get B.G) (R.u.get B.u) E J
  let e ← slackT B R.e E J (if E.up then old else new) (if E.up then new else old) τ
  let e ← slackWT B e E τ
  let u ← writeT B (nearestT new (R.u.get B.u)) (eightT E J) (if J.1 ≤ J.2 then [0, 1, 2, 3, 4, 5, 6, 7] else [4, 5, 6, 7]) R.u
  return (⟨g, e, u⟩, J)

/-! ### The contract of one live maximum -/

/-- **The version `R` is right** for the scores `M`, the weights `b` and their maxima `G`: the three stores stand for `g`, for the slack and for a monotone witness.  `G₀`, `g₀`, `u₀` are the initial maxima, slack and witnesses. -/
structure IsT (B : Base) (S : Shape) (G₀ g₀ u₀ : ℤ → ℤ) (R : LiveT) (M : Mat) (b G : ℤ → ℤ) : Prop where
  rising : Rising S M
  top : Top S b M G
  max : Vec.Is False G₀ B.x0 B.x1 R.g G
  wit : ∃ u, Vec.Is False u₀ B.lo B.hi R.u u ∧ (∀ s, S.Row s → Sits S M G s (u s)) ∧ Up S u
  slack : ∃ e, Vec.Is True g₀ B.lo B.hi R.e e ∧ ∀ s z, Sits S M G s z → e s = G z - M s z - b s

/-- What a change returns: a right version for the new state, whose maxima differ by `c` exactly on the returned interval `J`; `k` bounds the steps. -/
def MovesT (B : Base) (S : Shape) (G₀ g₀ u₀ : ℤ → ℤ) (r : Steps (LiveT × (ℤ × ℤ))) (M' : Mat) (b' G : ℤ → ℤ) (c : ℤ) (k : ℕ) : Prop :=
  IsT B S G₀ g₀ u₀ r.val.1 M' b' (fun z => if r.val.2.1 ≤ z ∧ z ≤ r.val.2.2 then G z + c else G z) ∧
    (r.val.2.1 ≤ r.val.2.2 → B.x0 ≤ r.val.2.1 ∧ r.val.2.2 ≤ B.x1) ∧ r.cost ≤ k

/-- **The contract**: `Dual.LiveGood` with the programs of the text.  The hypotheses are the same (`Base.Good`, `ReadsMat`, `Event.Reads`), and so is the conclusion, but for the store of the weights, which the text does not have. -/
def LiveGoodT (P : Price) : Prop := ∀ (n κ : ℕ) (B : Base) (S : Shape) (M₀ : Mat) (b₀ G₀ g₀ u₀ : ℤ → ℤ), B.Good κ S M₀ b₀ G₀ g₀ u₀ →
  B.hi - B.lo ≤ n → B.x1 - B.x0 ≤ n →
  (IsT B S G₀ g₀ u₀ (liveStartT B).val M₀ b₀ G₀ ∧ (liveStartT B).cost ≤ P.unit n 0) ∧
  ∀ (R : LiveT) (M : Mat) (b G : ℤ → ℤ) (m : ℤ → ℤ → Steps ℤ), IsT B S G₀ g₀ u₀ R M b G → ReadsMat m κ S M →
    (∀ z, S.Col z → let r := readT B m R z
      r.val.1 = G z ∧ IsLeast {s | Wins S b M G s z} r.val.2.1 ∧ IsGreatest {s | Wins S b M G s z} r.val.2.2 ∧ r.cost ≤ P.unit n κ) ∧
    (∀ (up : Bool) (v w : ℤ), MovesT B S G₀ g₀ u₀ (changeT B m m R (Event.weight B up v w)) M
      (fun s => if v ≤ s ∧ s ≤ w then b s + sign up else b s) G (sign up) (P.unit n κ)) ∧
    ∀ (E : Event) (M' : Mat) (m' : ℤ → ℤ → Steps ℤ) (A : ℤ → ℤ → Prop) (α β : ℤ → ℤ), E.wt = none → ReadsMat m' κ S M' → Rising S M' →
      E.Reads κ S A α β → (if E.up then Edit S M M' A else Edit S M' M A) →
      MovesT B S G₀ g₀ u₀ (changeT B m m' R E) M' b G (sign E.up) (P.unit n κ)

end RangeLIS.PaperText.Below
