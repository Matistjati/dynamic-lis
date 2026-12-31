import RangeLIS.PaperText.HOneBuild
import RangeLIS.PaperText.TLeafText
import RangeLIS.PaperText.VHighText
import RangeLIS.PaperText.ULowText

/-!
# The outer terms with the bounds of the text

`TermGood` (`QSpec.lean`) asks of all three kinds the same query time `Õ(R⁴+√(n/S))`, and of a leaf the build `Õ(m+S)`.  This is enough for the theorem.  The text says more, and the programs have it:

* **`leafText_sharp`**: a leaf is built in `Õ(m+1)` steps and has a query in `Õ(√(n/S))`.
* **`highText_sharp`**: a high rectangle has a query in `Õ(√(n/S))`.
* **`lowText_sharp`**: a low rectangle has a query in `Õ(GR)`.

`1 ≤ √(n/S)`, since `S ≤ n`.  In each theorem the bounds hold for the same states (`Inv`) as the rest of the contract `TermGood`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame
open RangeLIS.BelowHalf.Route (Shelf)
open RangeLIS.BelowHalf.Odds (gridN)
open RangeLIS.BelowHalf.Piece (Keep Imported)
open RangeLIS.PaperText.Below.All
open DynLIS.CubeOuter (Price lg)

variable {a c : ℕ} {σs σl τ : Type} {K : BelowHalf.Piece.Inner σs σl} {O : PickOps σl τ} {V : Keep σs σl} {inv : RowInvQ σl τ} {PL PS PB R : Price}

/-- A sharper query time for a kind of terms: `Õ(q n S)`. -/
def SharpAsk (O : TermOps) (Inv : Run a c → ℕ → ℕ → Entry → O.State → ℕ → Prop) (q : ℕ → ℕ → ℕ) (K e : ℕ) : Prop :=
  ∀ (C : Run a c) (s t : ℕ) (en : Entry) (x : O.State) (φ : ℕ), Inv C s t en x φ → s ≤ t → t ≤ C.zs.length → ∀ i j, en.term.Has i j → let r := O.ask C.par x i j
    r.val = C.H t i j ∧ r.cost ≤ unit K e C.n * q C.n C.S

/-- "`Õ(√(n/S))`", rounded down twice, so this is at most the real number. -/
def rootQ (n S : ℕ) : ℕ := Nat.sqrt (n / S)

theorem rootQ_one (C : Run a c) : 1 ≤ rootQ C.n C.S := by
  have h2 := C.sized.S_two
  exact Nat.le_sqrt.2 ((Nat.one_le_div_iff (by omega)).2 C.sized.S_le)

theorem unit_up {K K' e e' : ℕ} (hK : K ≤ K') (he : e ≤ e') (n m : ℕ) : unit K e n * m ≤ unit K' e' n * m :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul hK (Nat.pow_le_pow_right (by have := Account.two_le_lg n; omega) he))

theorem SharpAsk.up {O : TermOps} {Inv : Run a c → ℕ → ℕ → Entry → O.State → ℕ → Prop} {q : ℕ → ℕ → ℕ} {K K' e e' : ℕ} (h : SharpAsk O Inv q K e) (hK : K ≤ K') (he : e ≤ e') : SharpAsk O Inv q K' e' :=
  fun C s t en x φ hx h1 h2 i j hij => (h C s t en x φ hx h1 h2 i j hij).imp id (·.trans (unit_up hK he _ _))

/-! ### High rectangles -/

/-- **A high rectangle**: "best of the best offers of its layers, in `Õ(√(n/S))`" (eq. `high-query`), and the rest of the contract. -/
theorem highText_sharp (a c : ℕ) : ∃ Inv, ∃ K e : ℕ, TermGood (a := a) (c := c) highText Inv .high K e ∧ SharpAsk highText Inv rootQ K e := by
  obtain ⟨V, Pr, hV⟩ := smallT_good
  obtain ⟨inv, hI⟩ := pickT_good.2 _
  obtain ⟨K, e, hK⟩ := roomV_unit Pr pickT_good.1 a c
  refine ⟨_, _, _, highV_good hV hI hK, fun C s t en x φ H _ _ i j hij => (highV_ask hI H hij (hK C)).imp id (·.trans ?_)⟩
  have ex : unit (12000 * K ^ 2) (2 * e) C.n = 2 * (6000 * unit K e C.n ^ 2) := by unfold unit; ring
  rw [ex]
  have r1 := rootQ_one C
  change 6000 * unit K e C.n ^ 2 * (rootQ C.n C.S + 1) ≤ _
  calc _ ≤ 6000 * unit K e C.n ^ 2 * (2 * rootQ C.n C.S) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-! ### Low rectangles -/

/-- **A low rectangle**: `Õ(GR)` for a query (`lem:replay`), and the rest of the contract. -/
theorem lowText_sharp (a c : ℕ) : ∃ Inv, ∃ K e : ℕ, TermGood (a := a) (c := c) lowText Inv .low K e ∧ SharpAsk lowText Inv (fun n S => sizeG n S * sizeR n S) K e := by
  obtain ⟨V, Pr, hV⟩ := smallT_good
  obtain ⟨K, e, hK⟩ := kit_unit Pr a c
  refine ⟨_, _, _, lowU_good hV hK, fun C s t en x φ H _ _ i j hij => (lowU_ask hV H hij (hK C.toCtx).1).imp id (·.trans (le_of_eq ?_))⟩
  unfold unit; ring

/-! ### Leaves -/

/-- The build of a leaf in `Õ(m+1)` steps. -/
def SharpBuild (O : TermOps) (a c K e : ℕ) : Prop := ∀ (C : Run a c) (s : ℕ) (en : Entry), Born C s en → en.term.kind = .leaf → (O.build C.par en).cost ≤ unit K e C.n * (en.pts.length + 1)

theorem leaf_build_sharp (H : Imported K V PL PS) (hB : SharpShort K PB) (hO : LayerPick O inv R) : ∃ K' e', SharpBuild (leafQ K O) a c K' e' := by
  obtain ⟨P, hP⟩ := nestS_price PL PS PB R
  refine ⟨leafK a c P, leafE P, fun C s en hb hk => ?_⟩
  obtain ⟨-, h2, -⟩ := leaf_born hb hk
  have i2 := nest_sharp H hB hO (leafSetQ_good hb hk s)
  have i2 : (nestNew K O (spotQ C.par en.term) (C.own en s)).cost ≤ (spotQ C.par en.term).unit P 0 * ((C.own en s).length + 1) := i2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hP _).1))
  obtain ⟨-, f2⟩ := Shelf.fill_spec (n := (spotQ C.par en.term).n) (x₀ := 0) (x₁ := ((C.par.X : ℕ) : ℤ)) (Int.natCast_nonneg _) (slab_wide C en.term) (own_sorted C.toCtx en s) (leaf_slots C en s)
  simp only [leafQ, leafStartQ, h2, cost_bind, cost_tick, cost_pure, Nat.add_zero]
  exact (Nat.add_le_add_left (Nat.add_le_add i2 f2) 1).trans (leaf_new_price (S := 1) le_rfl (DynLIS.CubeBlock.K3.one_le_lg C.n) (slab_lg C en.term) (leaf_price C en.term P))

theorem leaf_ask_sharp (H : Imported K V PL PS) (hO : LayerPick O inv R) : SharpAsk (a := a) (c := c) (leafQ K O) (LeafInvQ V inv K PL R (nestP PL PS R).1) rootQ (20 * leafK a c (nestP PL PS R).1) (leafE (nestP PL PS R).1) := by
  obtain ⟨P, hP⟩ := nestP PL PS R
  dsimp only
  rintro C s t en y φ ⟨r, φ₁, hx, rfl⟩ hs ht i j hij
  obtain ⟨hb, hk⟩ := hx.born
  have S1 : 1 ≤ C.S := by have := C.sized.S_two; omega
  obtain ⟨g1, g2⟩ := nest_ask H hO (leafSetQ_good hb hk r) hx.nest (leaf_cert hb hk hx.since.2 ht (hx.calm.trans hx.young.le)) hij.1 hij.2.2.2.2 hij.2.2.2.1 (μ := 29 * (Nat.sqrt (C.n / C.S) + 1)) fun y hy =>
    leaf_reach S1 (le_trans hy (Nat.mul_le_mul_left _ (own_le C.toCtx en r)))
  have g2 : (nestAsk K O (spotQ C.par en.term) y.x i j).cost ≤ (spotQ C.par en.term).unit P 0 * (1 + 29 * (Nat.sqrt (C.n / C.S) + 1)) := g2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hP _).2.2))
  simp only [leafQ, leafAskQ, val_bind, cost_bind, cost_tick, hx.spot]
  constructor
  · refine Eq.trans g1 ?_
    change strip _ 0 ((C.par.X : ℕ) : ℤ) i j = _
    rw [par_X]
    exact own_score (C := C.toCtx) t hij.1 hij.2.2.2.1
  · have r1 := rootQ_one C
    have p := leaf_price C en.term P
    have g := DynLIS.CubeBlock.K3.one_le_lg C.n
    have big : unit (20 * leafK a c P) (leafE P) C.n = 20 * unit (leafK a c P) (leafE P) C.n := by unfold unit; ring
    rw [big]
    change (nestAsk K O (spotQ C.par en.term) y.x i j).cost ≤ (spotQ C.par en.term).unit P 0 * (1 + 29 * (rootQ C.n C.S + 1)) at g2
    generalize rootQ C.n C.S = ρ at r1 g2 ⊢
    generalize unit (leafK a c P) (leafE P) C.n = v at p ⊢
    generalize (spotQ C.par en.term).unit P 0 = u at p g2 ⊢
    calc _ ≤ 1 + u * (59 * ρ) := Nat.add_le_add_left (g2.trans (Nat.mul_le_mul_left _ (by omega))) 1
      _ ≤ lg C.n * ρ + u * (59 * ρ) := Nat.add_le_add_right (Nat.mul_pos g r1) _
      _ = (59 * u + lg C.n) * ρ := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- **A leaf**: built in `Õ(m+1)` steps, an event in it `Õ(S)` on average, a query `Õ(√(n/S))`, as in `lem:one-level` with `M` of the order of its points. -/
theorem leafText_sharp (a c : ℕ) : ∃ Inv, ∃ K e : ℕ, TermGood (a := a) (c := c) leafText Inv .leaf K e ∧ SharpAsk leafText Inv rootQ K e ∧ SharpBuild leafText a c K e := by
  obtain ⟨V, H⟩ := innerT_is.2.2
  obtain ⟨inv, hO⟩ := pickT_good.2 _
  obtain ⟨PB, hB⟩ := innerT_sharp
  obtain ⟨K', e', h3⟩ := leaf_build_sharp (a := a) (c := c) H hB hO
  have h1 := leafQ_terms (a := a) (c := c) H hO
  have h2 := leaf_ask_sharp (a := a) (c := c) H hO
  exact ⟨_, _, _, term_up h1 (Nat.le_add_right _ K') (Nat.le_add_right _ e'), h2.up (Nat.le_add_right _ K') (Nat.le_add_right _ e'), fun C s en hb hk => (h3 C s en hb hk).trans (unit_up (Nat.le_add_left _ _) (Nat.le_add_left _ _) _ _)⟩

end RangeLIS.PaperText.Below.Trade
