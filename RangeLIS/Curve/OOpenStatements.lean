import RangeLIS.Curve.OOpenDefs
import RangeLIS.Curve.ODivStatements
import RangeLIS.Curve.OTermStatements

/-!
# O3, one opening: the statements

**Paper:** `lem:opening`.

| text | here |
|---|---|
| O1, "a decrement by one on a single nonempty prefix", "The terminal steps are zero or one" | `Shaped`; for the forward row from `Low.names`, `Low.steps`; for the turned row there is one name |
| "require full dense attainment as in H, and polylogarithmic term incidence at any terminal or shift boundary" | `Block.Good`: `covered`, `ends`, `across` with the number `t` |
| "Let `B` count all terms and all pivot occurrences across layers" | `Block.weight`: `Σ (1 + r_k)` over the terms of one group |
| one group: "There are `≲ 1 + V` probes and updates per group"; "cost polylogarithmic time per boundary"; "The first step charges the term and pivot listings" | `GroupGood`: `(t + 1)(weight + rises + drops + 1)`; **no** number of names or labels |
| "This is an independent direct representation for the next group" | `FamGood` |
| "with this data one can install the old solvers, materialize direct independent profile reads at every cut for all names" | `GroupsGood`, `Kept.Is` for every group and every name |
| (20) `≲ B + (1 + g₊ + g₋)(1 + V)`, "and output the crossing's direct R1 representation" | `OpenGood` |
| O4, "At each complete period store the R1 difference between the two successive opening matrices, with mixed support `O(1 + V)`" | `PeriodGood` |

**Hypotheses and who supplies them.**  `Block.Good.term`: `PlainGood`, `LayerGood`, `OTermStatements.lean`, from direct entries at the date of the opening.  "This excludes obtaining the direct entries themselves": the entries are a private capture or a private crossing of the children, which is `Σ_G Σ_v (A_high + A_low)` in (32).
`Block.Good.covered`: for the high cells the density of the sample at this date (`group_dense`), for the other terms the partition of the pairs (T4).  `offers`: "a feasible concatenation is a raw candidate", paper 2.  `ends`, `across`: the height paths of T4.
**`V` is paid once for each group of the two rows**, `(1 + g + g')(1 + V)`, and is not multiplied by a number of groups of the enclosing cell.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open DynLIS.CubeOuter (Price lg)
open RangeLIS.Curve.High (mx)

variable {σ : Type}

/-! ### Families -/

/-- **The shape of a family at one cut** (O1): names `a … n₁`, sites `d … e`; `dr i`: the name `i` is a drop name. -/
structure Shaped (a n₁ d e : ℤ) (dr : ℤ → Prop) (F : Mat) : Prop where
  steps : ∀ x, d ≤ x → x < e → F a x ≤ F a (x + 1) ∧ F a (x + 1) ≤ F a x + 1
  same : ∀ i, a < i → i ≤ n₁ → ¬ dr i → ∀ x, d ≤ x → x ≤ e → F i x = F (i - 1) x
  drop : ∀ i, a < i → i ≤ n₁ → dr i → ∃ w, (d ≤ w ∧ w ≤ e) ∧ ∀ x, d ≤ x → x ≤ e → F i x = F (i - 1) x - if x ≤ w then 1 else 0

/-- The list data `S` describes the family `F`. -/
structure Stair.Is (S : Stair) (a n₁ d e : ℤ) (dr : ℤ → Prop) (F : Mat) : Prop where
  rises : S.rises.Pairwise (· < ·) ∧ ∀ y ∈ S.rises, d < y ∧ y ≤ e
  drops : S.drops.Pairwise (fun p q => p.1 < q.1) ∧ ∀ p ∈ S.drops, d ≤ p.2 ∧ p.2 ≤ e
  names : ∀ i, (a < i ∧ i ≤ n₁) ∧ dr i ↔ ∃ w, (i, w) ∈ S.drops
  val : ∀ i x, a ≤ i → i ≤ n₁ → d ≤ x → x ≤ e → F i x = S.val i x

/-- The number of its entries. -/
def Stair.size (S : Stair) : ℕ := S.rises.length + S.drops.length

/-- **The direct store of a family.** -/
def FamGood (P : Price) : Prop := ∀ (n : ℕ) (a n₁ d e : ℤ) (dr : ℤ → Prop) (F : Mat) (S : Stair), a ≤ n₁ → n₁ - a ≤ n → d ≤ e → e - d ≤ n → S.Is a n₁ d e dr F →
  let A := famT a n₁ d e S
  (famReadT A.val).Reads (full a n₁ d e) F (P.unit n 0) ∧ A.cost ≤ P.unit n 0 * (S.size + 1)

/-! ### One group -/

/-- `Σ (1 + r_k)` over the terms: "all terms and all pivot occurrences across layers". -/
def Block.weight (B : Block σ) (r : ℕ → ℕ) : ℕ := ∑ k ∈ Finset.range B.N, (r k + 1)

/-- **The searches of one group are right** for the raw transfer `M` on `d ≤ x ≤ j ≤ e`: at most `t` terms at a terminal or at a boundary. -/
structure Block.Good (B : Block σ) (I : ℕ → σ → (ℤ → ℤ) → Prop) (cand : ℕ → ℤ → ℤ → ℤ → Prop) (M : Mat) (d e : ℤ) (κ t : ℕ) (r : ℕ → ℕ) (W : ℤ) : Prop where
  term : ∀ k < B.N, (B.term k).Good (I k) (cand k) κ (r k) W
  inside : ∀ k < B.N, (d ≤ (B.term k).x₀ ∧ (B.term k).x₁ ≤ e) ∧ d ≤ (B.term k).z₀ ∧ (B.term k).z₁ ≤ e
  ends : ∀ j, d ≤ j → j ≤ e → (∀ k, k ∈ (B.ends j).val ↔ k < B.N ∧ (B.term k).z₀ ≤ j ∧ j ≤ (B.term k).z₁) ∧ (B.ends j).val.length ≤ t ∧ (B.ends j).cost ≤ κ
  across : ∀ x, d < x → x ≤ e → (B.across x).val.Nodup ∧ (∀ k, k ∈ (B.across x).val ↔ k < B.N ∧ (B.term k).x₀ < x ∧ x ≤ (B.term k).x₁) ∧ (B.across x).val.length ≤ t ∧ (B.across x).cost ≤ κ
  /-- "A feasible concatenation is a raw candidate." -/
  offers : ∀ k < B.N, ∀ x j a, cand k x j a → ((B.term k).z₀ ≤ j ∧ j ≤ (B.term k).z₁) ∧ x ≤ j ∧ a ≤ M x j
  /-- "At a truly optimal pair a layer attains it": asked for every pair, "full dense attainment as in H" -/
  covered : ∀ x j, d ≤ x → x ≤ j → j ≤ e → ∃ k < B.N, ((B.term k).x₀ ≤ x ∧ x ≤ (B.term k).x₁) ∧ cand k x j (M x j)

/-- **The versions are right**: at every name every term has the weights `F i x - F i x₀`, "Subtract the first site's current weight in each term". -/
def Versions.Is (V : Versions σ) (B : Block σ) (I : ℕ → σ → (ℤ → ℤ) → Prop) (a n₁ : ℤ) (F : Mat) (κ : ℕ) : Prop := ∀ i, a ≤ i → i ≤ n₁ → ∀ k < B.N,
  (V.getT i k).cost ≤ κ ∧ ∃ s, (V.getT i k).val = some s ∧ I k s fun x => F i x - F i (B.term k).x₀

/-- **One group of either row.** -/
def GroupGood (P : Price) : Prop := ∀ (σ : Type) (n κ t : ℕ) (a n₁ d e W : ℤ) (dr : ℤ → Prop) (B : Block σ) (I : ℕ → σ → (ℤ → ℤ) → Prop) (cand : ℕ → ℤ → ℤ → ℤ → Prop) (M F F' : Mat) (r : ℕ → ℕ) (f : Entry) (S : Stair),
  a ≤ n₁ → n₁ - a ≤ n → d ≤ e → e - d ≤ n → B.N ≤ n → B.Good I cand M d e κ t r W → S.Is a n₁ d e dr F → Shaped a n₁ d e dr F' →
  (∀ i j, a ≤ i → i ≤ n₁ → d ≤ j → j ≤ e → F' i j = mx d j fun x => F i x + M x j) → (∀ i x y, a ≤ i → i ≤ n₁ → d ≤ x → x ≤ e → d ≤ y → y ≤ e → F i x - F i y ≤ W) →
  f.Reads (full a n₁ d e) F κ →
  let R := groupT B a n₁ d e f S
  R.val.1.Is a n₁ d e dr F' ∧ R.val.2.Is B I a n₁ F (P.unit n 0) ∧ R.cost ≤ P.unit n κ * (t + 1) * (B.weight r + S.size + R.val.1.size + 1)

/-! ### A row -/

/-- What is kept of a group is right for its incoming family. -/
structure Kept.Is (K : Kept σ) (B : Block σ) (I : ℕ → σ → (ℤ → ℤ) → Prop) (a n₁ d e : ℤ) (F : Mat) (κ : ℕ) : Prop where
  store : (famReadT K.store).Reads (full a n₁ d e) F κ
  vers : K.vers.Is B I a n₁ F κ

/-- **A row of groups at one date**: families `F 0, …, F g` at the cuts, at most `V` rises and `V` drops at each cut. -/
def GroupsGood (P : Price) : Prop := ∀ (σ : Type) (n κ t V : ℕ) (a n₁ d e W : ℤ) (dr : ℤ → Prop) (L : List (Block σ)) (I : ℕ → ℕ → σ → (ℤ → ℤ) → Prop) (cand : ℕ → ℕ → ℤ → ℤ → ℤ → Prop) (M F : ℕ → Mat) (r : ℕ → ℕ → ℕ) (S : Stair),
  a ≤ n₁ → n₁ - a ≤ n → d ≤ e → e - d ≤ n → (∀ k (hk : k < L.length), L[k].N ≤ n ∧ L[k].Good (I k) (cand k) (M k) d e κ t (r k) W) → S.Is a n₁ d e dr (F 0) →
  (∀ k ≤ L.length, Shaped a n₁ d e dr (F k) ∧ F k a e - F k a d ≤ V) → (∃ D : Finset ℤ, D.card ≤ V ∧ ∀ i, a < i → i ≤ n₁ → dr i → i ∈ D) →
  (∀ k < L.length, ∀ i j, a ≤ i → i ≤ n₁ → d ≤ j → j ≤ e → F (k + 1) i j = mx d j fun x => F k i x + M k x j) →
  (∀ k < L.length, ∀ i x y, a ≤ i → i ≤ n₁ → d ≤ x → x ≤ e → d ≤ y → y ≤ e → F k i x - F k i y ≤ W) →
  let R := groupsT a n₁ d e L S
  R.val.2.Is a n₁ d e dr (F L.length) ∧ R.val.2.size ≤ 2 * V ∧ (∀ k (hk : k < L.length), ∃ K, R.val.1[k]? = some K ∧ K.Is L[k] (I k) a n₁ d e (F k) (P.unit n 0)) ∧
    R.cost ≤ P.unit n κ * (t + 1) * ((∑ k : Fin L.length, L[k].weight (r k)) + (L.length + 1) * (V + 1))

/-! ### (20) -/

/-- A row of groups for O3 at the first date (`false`) of a row `R` of P4, with the raw transfers of `R`. -/
structure RowBlocks (R : Pass.Row) (L : List (Block σ)) (I : ℕ → ℕ → σ → (ℤ → ℤ) → Prop) (cand : ℕ → ℕ → ℤ → ℤ → ℤ → Prop) (n κ t : ℕ) (r : ℕ → ℕ → ℕ) (W : ℤ) : Prop where
  length : L.length = R.g
  good : ∀ k (hk : k < L.length), L[k].N ≤ n ∧ L[k].Good (I k) (cand k) (R.M k false) R.d R.e κ t (r k) W

/-- **O3, (20).**  The date is the opening `u` of `Z` (`Z.P`; the events of `Z` are not used).  `V ≥ T_u(a, b)`; `B₋`, `B₊` are the weights of the two rows.  Returned are
the searches of both rows, right for every name at every group, on the turned family of the divider and on the artificial family; and the crossing `T_u` on `a … μ` × `μ … b` as at most `2 V + 1` signed rectangles with their index. -/
def OpenGood (P : Price) : Prop := ∀ (σ : Type) (n κ t V : ℕ) (Z : Low) (g' : ℕ) (cut' : ℕ → ℤ) (back front : List (Block σ)) (I I' : ℕ → ℕ → σ → (ℤ → ℤ) → Prop) (cand cand' : ℕ → ℕ → ℤ → ℤ → ℤ → Prop) (r r' : ℕ → ℕ → ℕ),
  Z.Ok → Turned Z g' cut' → Z.b - Z.a ≤ n → V ≤ n → Z.T false Z.a Z.b ≤ V → RowBlocks (Z.back g' cut').row back I' cand' n κ t r' (2 * V) → RowBlocks Z.row front I cand n κ t r (2 * V) →
  let O := openT Z.a Z.μ Z.b back front
  (∀ k (hk : k < back.length), ∃ K, O.val.back[k]? = some K ∧ K.Is back[k] (I' k) 0 0 0 (Z.μ - Z.a) ((Z.back g' cut').row.F k false) (P.unit n 0)) ∧
  (∀ k (hk : k < front.length), ∃ K, O.val.front[k]? = some K ∧ K.Is front[k] (I k) Z.a Z.μ Z.a Z.b (Z.row.F k false) (P.unit n 0)) ∧
  (famReadT O.val.exit).Reads (full Z.a Z.μ Z.a Z.b) (Z.row.F Z.g false) (P.unit n 0) ∧
  (famReadT O.val.turn).Reads (full 0 0 0 (Z.μ - Z.a)) ((Z.back g' cut').row.F g' false) (P.unit n 0) ∧
  (∀ x ∈ O.val.rects, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) ∧ O.val.rects.length ≤ 2 * V + 1 ∧
  (∀ i j, (full Z.a Z.μ Z.μ Z.b).Feas i j → rectSum O.val.rects i j = Z.T false i j ∧ (O.val.index.readT i j).val = Z.T false i j ∧ (O.val.index.readT i j).cost ≤ P.unit n 0) ∧
  Exact O.val.index.testT (full Z.a Z.μ Z.μ Z.b) (Z.T false) (P.unit n 0) ∧
  O.cost ≤ P.unit n κ * (t + 1) * ((∑ k : Fin back.length, back[k].weight (r' k)) + (∑ k : Fin front.length, front[k].weight (r k)) + (1 + Z.g + g') * (V + 1))

/-- **A complete period**: from the rectangles of two openings the direct signed comparison, with at most `4 V + 2` rectangles. -/
def PeriodGood (P : Price) : Prop := ∀ (n V : ℕ) (Z : Low) (X X' : List Rect), Z.Ok → Z.b - Z.a ≤ n → V ≤ n → X.length ≤ 2 * V + 1 → X'.length ≤ 2 * V + 1 → (∀ x ∈ X ++ X', x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) →
  (∀ i j, (full Z.a Z.μ Z.μ Z.b).Feas i j → rectSum X i j = Z.T false i j ∧ rectSum X' i j = Z.T true i j) →
  let I := periodT Z.a Z.μ Z.b X X'
  Exact I.val.testT (full Z.a Z.μ Z.μ Z.b) (fun i j => Z.T true i j - Z.T false i j) (P.unit n 0) ∧ I.cost ≤ P.unit n 0 * (V + 1)

end RangeLIS.Curve.Low
