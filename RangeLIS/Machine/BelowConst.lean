import RangeLIS.Headline.BelowHalf

/-!
# The constants of the counted theorem, as numbers

`Headline.BelowHalf` (`RangeLIS/Headline/BelowHalf.lean`) says that for each `a`, `c` there are limits `K`, `e` of the program and constants `C`, `p` of the bounds. Its proof computes them from the prices of the parts, and
those are definitions. Here they have names, and the theorem is stated for them (`counted`). With `s = 2 a + c + 12`:

| Number | Name | Value |
|---|---|---|
| `K`, the constant in the limits | `limK a c` | at most `2 ^ 799 · s ^ 4` (`limK_le`) |
| `e`, the power of the logarithm in the limits | – | 211 |
| `C`, the constant of the bounds | `countC a c` | with `2 ^ 213` at most `2 ^ 3995 · s ^ 4` (`countC_le`) |
| `p`, the power of the logarithm in the bounds | – | 213 |

The kernel computes the prices (`decide +kernel`).

`tools_at`, `parts_at`, `counted` have the proofs of `exists_tools`, `parts_of` (`BelowHalf/FinalParts.lean`) and `BelowHalf_parts` (`Headline/BelowHalf.lean`); only the constants are not hidden.

What it does NOT say: that so large constants are needed.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowConst

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.Headline
open DynLIS.CubeOuter (Price)
open Piece (innerK pieceOps PieceGood GeoGood)
open Odds (gridN tapes numBits numBits_le)
open Scale (side)

/-! ### The statement with its constants -/

/-- The body of `Headline.BelowHalfFor`, word for word. -/
def BelowHalfAt (a c : ℕ) (S : Service (List Bool)) (stores : List Bool → List ℤ → Policy → ℕ → ℕ → Prop) (C p : ℕ) : Prop := ∀ (n : ℕ) (A : List ℤ), 1 ≤ n → A.length = n →
    let Λ := C * (Nat.log 2 (n + 2) + 1) ^ p
    let tape := tapes (numBits a c n)
    numBits a c n ≤ Λ ∧
    (∀ bits : List Bool, (S.start bits A).cost ≤ Λ * n ∧
      ∀ π : Policy, π.Valid n → ∀ s : ℕ,
        Below (Λ * (n : ℝ) ^ (4 / 9 : ℝ)) (S.play bits A π s) ∧ Below (C * (n : ℝ) ^ (17 / 36 : ℝ)) (S.play bits A π s) ∧ stores bits A π s (Λ * n)) ∧
    (∀ π : Policy, π.Valid n → 1 - 1 / (64 * ((n : ℝ) + 2)) ^ (c + 1) ≤ prob tape fun bits => ∀ s ≤ n ^ a, Exact A π s (S.play bits A π s)) ∧
    ∀ (Γ : Type) (coins : Finset Γ), coins.Nonempty → ∀ π : Γ → Policy, (∀ g ∈ coins, (π g).Valid n) →
      1 - 1 / (64 * ((n : ℝ) + 2)) ^ (c + 1) ≤ prob (coins ×ˢ tape) fun z => ∀ s ≤ n ^ a, Exact A (π z.1) s (S.play z.2 A (π z.1) s)

theorem for_iff (a c : ℕ) (S : Service (List Bool)) (stores : List Bool → List ℤ → Policy → ℕ → ℕ → Prop) : BelowHalfFor a c S stores ↔ ∃ C p, BelowHalfAt a c S stores C p := Iff.rfl

theorem below_of_within {U : ℕ} {V : ℝ} {L : List Event} (h : Within U U L) (hU : (U : ℝ) ≤ V) : Below V L := by
  refine ⟨fun i => (Nat.cast_le.2 (h.1 i)).trans ?_, fun x hx => (Nat.cast_le.2 (h.2 x hx)).trans hU⟩
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)

/-- `Headline.BelowHalf_parts` with its constants. -/
theorem parts_count {a c : ℕ} (P : Parts a c) : BelowHalfAt a c P.service (Stores P.epoch P.lim (P.e + 3) a c) (16 * P.C * (4 + 72 * P.p) ^ P.p) P.p := by
  rintro n A hn rfl Λ tape
  have q1 : 1 ≤ (4 + 72 * P.p) ^ P.p := Nat.one_le_pow _ _ (by omega)
  have c1 : 16 * P.C ≤ 16 * P.C * (4 + 72 * P.p) ^ P.p := Nat.le_mul_of_pos_right _ q1
  have l1 : 16 * (P.C * PivotAlg.lg A.length ^ P.p) ≤ Λ := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ c1
  have R := resources P A hn
  refine ⟨?_, fun bits => ⟨(R bits).1.trans (Nat.mul_le_mul_right _ (by omega)), fun π hπ s => ?_⟩, fun π hπ => Odds.policy_grid _ A (right P A hn) hπ,
    fun Γ coins ne π hπ => Odds.coins_grid _ A (right P A hn) ne π hπ⟩
  · refine (numBits_le a c _).trans (le_trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by have := Account.two_le_lg A.length; omega) ?_)) ((Nat.le_mul_of_pos_left _ (by norm_num)).trans l1))
    · unfold Parts.C Account.bigC; omega
    · unfold Parts.p; omega
  · obtain ⟨w, g, h⟩ := (R bits).2 π hπ s
    have b : P.C * PivotAlg.lg A.length ^ P.p * A.length ≤ Λ * A.length := Nat.mul_le_mul_right _ (by omega)
    refine ⟨below_of_within w ?_, below_of_within w ?_, g, { h with size := h.size.trans b, during := h.during.mono b }⟩
    · have t := (Scale.T_real (n := A.length) hn).2
      have l2 : (16 : ℝ) * ((P.C * PivotAlg.lg A.length ^ P.p : ℕ) : ℝ) ≤ (Λ : ℝ) := by exact_mod_cast l1
      have x0 : (0 : ℝ) ≤ (A.length : ℝ) ^ (4 / 9 : ℝ) := by positivity
      rw [Nat.cast_mul]
      calc _ ≤ ((P.C * PivotAlg.lg A.length ^ P.p : ℕ) : ℝ) * (16 * (A.length : ℝ) ^ (4 / 9 : ℝ)) := mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _)
        _ = 16 * ((P.C * PivotAlg.lg A.length ^ P.p : ℕ) : ℝ) * (A.length : ℝ) ^ (4 / 9 : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right l2 x0
    · have r := Scale.rate (n := A.length) hn P.C P.p
      push_cast at r ⊢; exact r

/-! ### The parts with their constants -/

/-- The price of the small pieces and the first vectors. -/
def toolK (a c : ℕ) : ℕ := toolC Route.rootPrice.1 Piece.pieceGood.1 (32 * (2 * a + c + 12) + 1)
def toolE : ℕ := Route.rootPrice.1.e + Piece.pieceGood.1.e + 2
/-- The price of the three kinds of terms. -/
def partK (a c : ℕ) : ℕ := 4 * leafK a c Piece.geoGood.1 + 20000 * toolK a c ^ 2 + 11000 * toolK a c ^ 2
def partE : ℕ := leafE Piece.geoGood.1 + 2 * toolE + 2 * toolE

/-- `exists_tools` with its constants. -/
theorem tools_at (a c : ℕ) : ∃ M : Tools a c gearS, M.K = toolK a c ∧ M.e = toolE := by
  obtain ⟨VP, hP⟩ := Piece.pieceGood.2
  unfold toolK toolE
  generalize Piece.pieceGood.1 = P at *
  let p := Route.rootPrice.1
  let B := 32 * (2 * a + c + 12) + 1
  refine ⟨{
    inv := fun C => Route.OfPiece.inv VP Route.rootVecs (Route.Root.Is (gridN C.n)) (gridN C.n) (side C.n ^ 4) C.ws (p.unit (gridN C.n) 0)
    K := toolC p P B
    e := p.e + P.e + 2
    good := fun C => ?_
    begins := fun C => start_mono (Route.snapStart_good _).2 (tool_price p P (words_le C)).2.1
    room := fun C => (tool_price p P (words_le C)).2.2 }, rfl, rfl⟩
  have e : kitS C.env = Route.OfPiece.kit (pieceOps innerK) Route.rootVecs (gridN C.n) (side C.n ^ 4) C.ws := by unfold kitS; rw [Route.four_eq]; rfl
  have T1 : 1 ≤ side C.n ^ 4 := Nat.one_le_pow _ _ (by have := Scale.two_le_side C.n; omega)
  change (kitS C.env).Good _ _ _ _ _
  rw [e]
  exact (Route.pieceKit _ VP P _ _ hP (gridN C.n) (side C.n ^ 4) _ C.ws (Route.snapStart_good _).1 T1 (scale_le C.pos)).mono (tool_price p P (words_le C)).1

/-- `parts_of` with its constants. -/
theorem parts_at (a c : ℕ) : ∃ P : Parts a c, P.epoch = epochS ∧ P.service = rangeLisS P.lim (P.e + 3) a c ∧ P.K = partK a c ∧ P.e = partE := by
  obtain ⟨M, hK, he⟩ := tools_at a c
  obtain ⟨V, hG⟩ := Piece.geoGood.2
  unfold partK partE
  rw [← hK, ← he]
  generalize Piece.geoGood.1 = PG at *
  let Q : Parts a c := {
    leaf := leafTerms
    low := lowTerms
    high := highTerms
    leafInv := leafInv innerK (Piece.Inv V) PG
    lowInv := lowInv M
    highInv := highInv M
    K := 4 * leafK a c PG + 20000 * M.K ^ 2 + M.highK
    e := leafE PG + 2 * M.e + M.highE
    leafGood := (show TermGood leafTerms (leafInv innerK (Piece.Inv V) PG) .leaf _ _ from leafGood hG).mono (by omega) (by omega)
    lowGood := (show TermGood lowTerms (lowInv M) .low _ _ from lowGood M).mono (by omega) (by omega)
    highGood := (show TermGood highTerms (highInv M) .high _ _ from .of_eq highTerms_eq.symm HEq.rfl (highGood M)).mono (Nat.le_add_left _ _) (Nat.le_add_left _ _) }
  have h : Q.epoch = epochS := rfl
  exact ⟨Q, h, congrArg (fun O => service (index O Q.lim (Q.e + 3) a c)) h, rfl, rfl⟩

/-! ### The theorem -/

/-- The constant in the limits of the program. -/
def limK (a c : ℕ) : ℕ := (partK a c + 1) * 2 ^ 28
/-- The constant of the bounds. -/
def countC (a c : ℕ) : ℕ := 16 * Account.bigC (limK a c) 211 a c * (4 + 72 * 213) ^ 213

theorem partE_eq : partE = 208 := by decide +kernel

/-- **The counted theorem with its constants.** -/
theorem counted (a c : ℕ) : BelowHalfAt a c (rangeLisS (limK a c) 211 a c) (Stores epochS (limK a c) 211 a c) (countC a c) 213 := by
  obtain ⟨P, h1, h2, h3, h4⟩ := parts_at a c
  have h := parts_count P
  have e : P.lim = limK a c := by rw [← P.lim_eq, h3]; rfl
  have he : P.e + 3 = 211 := by rw [h4, partE_eq]
  have hp : P.p = 213 := by unfold Parts.p; rw [he]
  have hC : P.C = Account.bigC (limK a c) 211 a c := by unfold Parts.C; rw [e, he]
  rw [h1, h2, hp, hC, e, he] at h
  exact h

/-! ### How large they are

First the sums and products, for any prices. -/

theorem tool_num {X Y s : ℕ} (hs : 1 ≤ s) (hY : Y + 1 ≤ 2 ^ 28) : 8 * (X * (32 * s + 1) ^ 2 + Y + 1) + 21 + (32 * s + 1) ≤ (8 * X * 33 ^ 2 + 2 ^ 32) * s ^ 2 := by
  have h3 : (32 * s + 1) ^ 2 ≤ 33 ^ 2 * s ^ 2 := by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) _
  have h4 : s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) _
  calc 8 * (X * (32 * s + 1) ^ 2 + Y + 1) + 21 + (32 * s + 1) ≤ 8 * (X * (33 ^ 2 * s ^ 2) + Y + 1) + 21 + (32 * s + 1) := by gcongr
    _ = 8 * X * 33 ^ 2 * s ^ 2 + (8 * (Y + 1) + 22 + 32 * s) := by ring
    _ ≤ 8 * X * 33 ^ 2 * s ^ 2 + 2 ^ 32 * s ^ 2 := by generalize s ^ 2 = t at *; omega
    _ = _ := by ring

theorem leaf_num {X s : ℕ} (hs : 1 ≤ s) : 4 * (X * (64 * s + 1) ^ 2) + 300 ≤ (4 * X * 65 ^ 2 + 300) * s ^ 2 := by
  have h3 : (64 * s + 1) ^ 2 ≤ 65 ^ 2 * s ^ 2 := by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) _
  have h4 : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ hs
  calc 4 * (X * (64 * s + 1) ^ 2) + 300 ≤ 4 * (X * (65 ^ 2 * s ^ 2)) + 300 * s ^ 2 := by gcongr; omega
    _ = _ := by ring

theorem lim_num {L M l m s : ℕ} (hs : 1 ≤ s) (hL : L ≤ l * s ^ 2) (hM : M ≤ m * s ^ 2) : (4 * L + 20000 * M ^ 2 + 11000 * M ^ 2 + 1) * 2 ^ 28 ≤ (4 * l + 31000 * m ^ 2 + 1) * 2 ^ 28 * s ^ 4 := by
  have h1 : 1 ≤ s ^ 4 := Nat.one_le_pow _ _ hs
  have h2 : l * s ^ 2 ≤ l * s ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (by norm_num))
  have h3 : M ^ 2 ≤ m ^ 2 * s ^ 4 := (Nat.pow_le_pow_left hM _).trans_eq (by ring)
  calc _ ≤ (4 * (l * s ^ 4) + 20000 * (m ^ 2 * s ^ 4) + 11000 * (m ^ 2 * s ^ 4) + s ^ 4) * 2 ^ 28 := by gcongr; exact hL.trans h2
    _ = _ := by ring

theorem count_num {K k s q : ℕ} (hs : 1 ≤ s) (hK : K ≤ k * s ^ 4) : 16 * (2 ^ 17 * K + 400 * s + 2 * 211 + 600) * q ≤ 16 * (2 ^ 17 * k + 1422) * q * s ^ 4 := by
  have h1 : 1 ≤ s ^ 4 := Nat.one_le_pow _ _ hs
  have h2 : s ≤ s ^ 4 := Nat.le_self_pow (by norm_num) _
  calc _ ≤ 16 * (2 ^ 17 * (k * s ^ 4) + 1422 * s ^ 4) * q := by gcongr ?_ * q; generalize k * s ^ 4 = x at *; omega
    _ = _ := by ring

/-! Then the kernel computes the prices. -/

theorem pos (a c : ℕ) : 1 ≤ 2 * a + c + 12 := Nat.le_add_left 1 _

theorem toolK_le (a c : ℕ) : toolK a c ≤ 2 ^ 378 * (2 * a + c + 12) ^ 2 :=
  (tool_num (pos a c) (by decide +kernel)).trans (Nat.mul_le_mul_right _ (by decide +kernel))

theorem leafK_le (a c : ℕ) : leafK a c Piece.geoGood.1 ≤ 2 ^ 238 * (2 * a + c + 12) ^ 2 :=
  (leaf_num (pos a c)).trans (Nat.mul_le_mul_right _ (by decide +kernel))

/-- The constant in the limits: polynomial in `a` and `c`. -/
theorem limK_le (a c : ℕ) : limK a c ≤ 2 ^ 799 * (2 * a + c + 12) ^ 4 :=
  (lim_num (pos a c) (leafK_le a c) (toolK_le a c)).trans (Nat.mul_le_mul_right _ (by decide +kernel))

theorem countC_pos (a c : ℕ) : 1 ≤ countC a c := Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) (Nat.pow_pos (by norm_num))

/-- The constant of the bounds, with the factor `2 ^ p` of `below_words`. -/
theorem countC_le (a c : ℕ) : countC a c * 2 ^ 213 ≤ 2 ^ 3995 * (2 * a + c + 12) ^ 4 := by
  unfold countC Account.bigC
  rw [Nat.mul_assoc]
  exact (count_num (pos a c) (limK_le a c)).trans (Nat.mul_le_mul_right _ (by decide +kernel))

end RangeLIS.Machine.BelowConst
