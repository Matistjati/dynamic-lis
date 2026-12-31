import RangeLIS.Curve.ERightDefs
import RangeLIS.Curve.BSpec

/-!
# E3, first change: the selector of E2 on the small high cells of the exterior — the statements (contracts)

**Paper:** `lem:right`, `lem:pick`.

| text | here |
|---|---|
| E3: "On an exterior small triangle use E2.  Its setup and update charges fit (33)." | `AddGood`: `≲ 1 + m` at the birth, paid by the new generation; `MoveGood`: `≲ S` for each event **on every prefix** of the life |
| "Equation (37) gives the desired price"; (37): "`≲ 1 + √(m_C/S)`" | `FewGood`: `≲ 1 + y` for every `y` with `m ≤ S y²`; `m ≤ min(n, 2 S²)` (`Num.Ok.few`), and on RIGHT `y = ⌈√(n/S)⌉` |
| "It returns the exact best **of the layer**"; "it suffices to compare the values over the sampled layers" | `Clause`: the clause `few` of `Rates.Door.Good`, word for word |
| "through all births and retirements" | `Shown`, `in_history`: every small generation of a `History`, at every date of its life |

`Clause` is what `Door.Good` asks for a term of the kind `few`.  `m` is the number of points at the birth of the triangle; `Given`, `Site.unit`: `BSpec.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Few

open WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.BelowHalf.Piece (Keep)
open RangeLIS.Curve.Little
open RangeLIS.Curve.Rates (Largest)

variable {σs σl : Type}

/-- **The program along the dates**: `i` dates after the birth, as `triAt`. -/
def quadAt (K : Kit σs σl) (q : Site) (s₀ : ℕ) (Z₀ : List Point) (act : ℕ → Act) : ℕ → Quad σs σl
  | 0 => (quadBuildT K q s₀ Z₀).val
  | i + 1 => match act (s₀ + i) with
    | none => quadAt K q s₀ Z₀ act i
    | some a => (quadEventT K q (s₀ + i + 1) a.1 a.2 (quadAt K q s₀ Z₀ act i)).val

/-- What the selectors cost at the date `s₀ + i`. -/
def moveCost (K : Kit σs σl) (q : Site) (s₀ : ℕ) (Z₀ : List Point) (act : ℕ → Act) (i : ℕ) : ℕ := match act (s₀ + i) with
  | none => 0
  | some a => (moveT K q (s₀ + i + 1) a.2 (quadAt K q s₀ Z₀ act (i + 1)).tri (quadAt K q s₀ Z₀ act i).fast).cost

/-- **The clause `few` of `Door.Good`** at the pair `(x, j)` of score `v`, with the prices `u` and `u (1 + y)`. -/
def Clause (layers : Steps (List ℕ)) (near : ℕ → Steps (Option ℤ)) (x j v : ℤ) (u y : ℕ) : Prop :=
  layers.cost ≤ u ∧ layers.val.length ≤ u ∧ ∃ ps A B, Rates.Layered layers.val ps A B x j v ∧
    ∀ l ∈ layers.val, Largest (fun p => p ∈ ps l) (fun p => A l x p + B l p j) (near l).val ∧ (near l).cost ≤ u * (1 + y)

/-- **The birth**, `≲ 1 + m` beside B4. -/
def AddGood (K : Kit σs σl) (P : Price) (k : ℕ) : Prop := ∀ (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now : ℕ), Given q Z act s₀ now →
  (addT K q s₀ (triBuildT K q s₀ (Z s₀)).val).cost ≤ q.unit P k * ((Z s₀).length + 1)

/-- **The events**, `≲ S` for each on every prefix of the life. -/
def MoveGood (K : Kit σs σl) (P : Price) (k : ℕ) : Prop := ∀ (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now : ℕ), Given q Z act s₀ now → ∀ i, s₀ + i ≤ now →
  ∑ m ∈ Finset.range i, moveCost K q s₀ (Z s₀) act m ≤ q.unit P k * q.S * evs (evAll act) s₀ (s₀ + i)

/-- **The questions** at the present date `s₀ + i` to any date `s` of the life; the triangle inside is that of B4. -/
def FewGood (K : Kit σs σl) (P : Price) (k : ℕ) : Prop := ∀ (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now : ℕ), Given q Z act s₀ now → ∀ i, s₀ + i ≤ now → let D := quadAt K q s₀ (Z s₀) act i
  D.tri = triAt K q s₀ (Z s₀) act i ∧ ∀ e ∈ D.tri.part.entries, e.term.kind = .high → ∀ s, s₀ ≤ s → s ≤ s₀ + i → ∀ x j, e.term.Has x j → ∀ y, (Z s₀).length ≤ q.S * y ^ 2 →
    Clause (D.layersT e) (fun γ => D.nearT K q e s γ x j) x j (Story.T q Z s x j) (q.unit P k) y

/-- **E2 on a small triangle of the exterior**, for one kit of imported programs. -/
structure Right (K : Kit σs σl) (P : Price) (k : ℕ) : Prop where
  add : AddGood K P k
  move : MoveGood K P k
  few : FewGood K P k

/-! ### In a history -/

/-- **The small generation `g` of the history `G` is the triangle of the story `Z`, `act`** from its birth, the date `s₀`, to the date `now` (the present one, or that of its retirement; both belong to its life).  `clock D`: the time of the group at the date `D`. -/
structure Shown (G : History) (rec : ℕ → Finset ℤ) (g : Gen) (clock : ℕ → ℕ) (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now : ℕ) : Prop where
  given : Given q Z act s₀ now
  /-- "Current points are a subset of the records by height" -/
  points : (Z s₀).length ≤ held (rec g.birth) g.dom
  score : ∀ D, s₀ ≤ D → D ≤ now → ∀ x j, g.dom.Owns x j → G.T (clock D) x j = Story.T q Z D x j
  count : ∀ D, s₀ ≤ D → D ≤ now → evs (evAll act) s₀ D = G.count g.dom g.birth (clock D)

/-- **What the exterior of RIGHT gets for each small generation**: the clause of `Door.Good` at every date of its life with the price `q = y`; the part of the selectors in `born g` (`Prices.born`) and in `spent g t` (`Inner`, with `δ = u S`). -/
def InHistory (K : Kit σs σl) (P : Price) (k : ℕ) : Prop := ∀ (G : History) (rec : ℕ → Finset ℤ) (g : Gen) (clock : ℕ → ℕ) (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now : ℕ), Shown G rec g clock q Z act s₀ now →
  let u := q.unit P k
  (addT K q s₀ (triBuildT K q s₀ (Z s₀)).val).cost ≤ u * (q.S + held (rec g.birth) g.dom) ∧
  ∀ i, s₀ + i ≤ now → let D := quadAt K q s₀ (Z s₀) act i
    ∑ m ∈ Finset.range i, moveCost K q s₀ (Z s₀) act m ≤ u * q.S * G.count g.dom g.birth (clock (s₀ + i)) ∧
    ∀ e ∈ D.tri.part.entries, e.term.kind = .high → ∀ s, s₀ ≤ s → s ≤ s₀ + i → ∀ x j, e.term.Has x j → g.dom.Owns x j → ∀ y, min q.n (2 * q.S ^ 2) ≤ q.S * y ^ 2 →
      Clause (D.layersT e) (fun γ => D.nearT K q e s γ x j) x j (G.T (clock s) x j) u y

/-- The step from one triangle to all generations. -/
theorem in_history {K : Kit σs σl} {P : Price} {k : ℕ} (h : Right K P k) : InHistory K P k := by
  intro G rec g clock q Z act s₀ now H u
  have hS : 1 ≤ q.S := by have := H.given.site.bins; omega
  refine ⟨(h.add q Z act s₀ now H.given).trans (Nat.mul_le_mul_left _ (by have := H.points; omega)), fun i hi => ⟨?_, fun e he hk s h1 h2 x j hx ho y hy => ?_⟩⟩
  · rw [← H.count (s₀ + i) (Nat.le_add_right _ _) hi]; exact h.move q Z act s₀ now H.given i hi
  · rw [H.score s h1 (h2.trans hi) x j ho]
    refine (h.few q Z act s₀ now H.given i hi).2 e he hk s h1 h2 x j hx y ((le_min (H.given.story.pts s₀ le_rfl H.given.story.span).2 (H.given.lasts.small.trans ?_)).trans hy)
    have a : q.quota ≤ q.S := Nat.div_le_self _ _
    have b : q.S ≤ q.S ^ 2 := Nat.le_self_pow (by norm_num) _
    omega

/-- `√(n/S)`, rounded up, is a `y` for the price. -/
theorem root_price {n S : ℕ} (hS : 1 ≤ S) : n ≤ S * ⌈√((n : ℝ) / S)⌉₊ ^ 2 := by
  have h0 : (0 : ℝ) < S := by exact_mod_cast hS
  have h1 := Nat.le_ceil (√((n : ℝ) / S))
  have h2 : (n : ℝ) / S ≤ (⌈√((n : ℝ) / S)⌉₊ : ℝ) ^ 2 := by
    calc (n : ℝ) / S = √((n : ℝ) / S) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ _ := by gcongr
  rw [div_le_iff₀ h0] at h2
  have : (n : ℝ) ≤ ((S * ⌈√((n : ℝ) / S)⌉₊ ^ 2 : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

end RangeLIS.Curve.Few
