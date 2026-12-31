import RangeLIS.Curve.QRowPrice
import RangeLIS.Curve.QNestGood

/-!
# The text word for word, §15.2: the screens of a row and of the legs between two dates; **`lem_row_screen_a`**, **`lem_row_screen_b`** (lem:row-screen), **`cor_row_long_a`**, **`cor_row_long_b`** (cor:row-long)

**Paper:** `cor:row-long`, `lem:row-screen`.

The two dates are `s = false` and `s = true`, both in the period that starts at `τ₀`.

| the text | here |
|---|---|
| (a) "In the situation of lem:row, if all inputs start at the first cut" | `RowSetting`: `R s` is the row of lem:row from `τ₀` to the date `s`, with the same groups and inputs (`Twins`), its desks `C s` |
| "the first profiles have a screen with the price `1 + k` and `≲ k'` flags" | `N 0`, `τ 0` in `Tests` |
| lem:dates for each group between the two dates | `N (f+1)`, `τ (f+1)` in `Tests`: `k'_f = c' f` events, the price `PR f` |
| "the values at the last cut change by `≲ k'` patches" | `RowSetting.masks`, with `K = k'` |
| (b) the second legs of lem:sources | the tree `N` of `lem_sources`; `W.es` are the events from `τ₀` to the first date, `es` those from the first date to the second one, `k' = log.val.length` of them in the slab |
| "≲" | `Y` stands for the factor in the hypotheses; the results have `c₀ · lg n ^ e₀` and fixed powers of `Y`, `κ + 1`, `φ + 1` |

A screen with the price `K (ℓ + 1) + ρ` on `ℓ` boxes is `Screen.Good`; so the corollary is the stronger statement, and here the lemma follows from it.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.PaperText.Below
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Low (scores)
open RangeLIS.Curve.Pass

/-- The tests of the factors between the two dates: the first profiles (`0`), and the group `f` (`f + 1`), which has `c' f` of the `k'` events. -/
structure Tests (q k k' X Y κt : ℕ) (c' N τ PR : ℕ → ℕ) : Prop where
  one : 1 ≤ Y ∧ κt + 1 ≤ Y * X
  events : ∑ f ∈ Finset.range q, c' f ≤ k' ∧ k' ≤ k
  first : N 0 ≤ X * k' ∧ τ 0 ≤ Y * (X * (k + 1))
  groups : ∀ f < q, N (f + 1) ≤ X * c' f ∧ τ (f + 1) ≤ Y * (X * (c' f + 1) + PR f)

/-- **cor:row-long, the row.**  "If the values at `τ₀` are read directly, then in lem:row-screen and for ordered lists of values the time is `≲ 1 + ℓ + (1+q)(1+k) + ∑_f (P_{G_f} - 1)`."

First part: the screen between the two dates, with `4 X k'` flags.  Second part: if the first date is `τ₀` (nothing has changed yet), the values at the second date on any ordered list of points. -/
theorem cor_row_long_a : ∃ c₀ e₀ : ℕ, ∀ (ν : Type) [Inhabited ν] (R : Bool → Row) (C : Bool → Crew ν) (Note : ℕ → Bool → ℤ → ℤ → ν → Prop) (low : ℤ → Steps ℤ) (old : Bool → ℤ → ℤ → Steps ℤ) (test : ℕ → List (Case ν) → Steps (List Bool))
    (κ φ κt k k' n d h e e' Y : ℕ) (c PG P₀ N τ c' PR : ℕ → ℕ), RowSetting R C Note low old test κ φ κt k k' n d h e e' c PG P₀ N τ →
    let q := (R false).g
    let X := (κ + 1) * (φ + 1)
    let S := (R false).shape 0
    Tests q k k' X Y κt c' N τ PR →
    let K := c₀ * lg n ^ e₀
    let ρ := K * (X * Y) ^ 2 * ((1 + q) * (1 + k) + (∑ f ∈ Finset.range q, PG f + ∑ f ∈ Finset.range q, PR f + ∑ f ∈ Finset.range (q + 1), P₀ f))
    let Q := rowScreenT C low old test q d h e e'
    Q.Good S (fun i z => (R true).F q true i z - (R false).F q true i z) K (4 * X * k') ρ ∧
      ((∀ i z, S.Feas i z → (R false).F q true i z = (R false).F q false i z) →
        ∀ L : List (ℤ × ℤ), (∀ x ∈ L, S.Feas x.1 x.2) → OrderedPts L →
          (dateT (old false) Q L).val = L.map (fun x => (R true).F q true x.1 x.2) ∧ (dateT (old false) Q L).cost ≤ (κ + K + 3) * (L.length + 1) + ρ) := by
  obtain ⟨P, hP⟩ := rowScreenGood
  refine ⟨20 * (P.c + 1) ^ 2, 2 * P.e, fun ν _ R C Note low old test κ φ κt k k' n d h e e' Y c PG P₀ N τ c' PR hR => ?_⟩
  intro q X S hT K ρ Q
  have l1 : 1 ≤ lg n := by unfold lg; omega
  obtain ⟨-, r2⟩ := hP ν R C Note low old test κ φ κt k k' n d h e e' c PG P₀ N τ hR
  have X1 : 1 ≤ X := Nat.mul_pos (Nat.succ_pos κ) (Nat.succ_pos φ)
  obtain ⟨u, hu⟩ : ∃ u, u = (P.c + 1) * lg n ^ P.e := ⟨_, rfl⟩
  have u1 : 1 ≤ u := hu ▸ Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos l1)
  have pu : P.unit n 0 ≤ u := by
    rw [hu]; unfold Price.unit; rw [Nat.zero_add, mul_one]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have eK : K = 20 * u ^ 2 := by rw [hu]; show 20 * (P.c + 1) ^ 2 * lg n ^ (2 * P.e) = _; rw [mul_pow, ← pow_mul, mul_comm P.e 2]; ring
  have uY : Y ≤ u * Y := Nat.le_mul_of_pos_left _ u1
  have uK : u ≤ K := eK ▸ (Nat.le_self_pow (by norm_num) u).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  obtain ⟨f1, f2⟩ := rowPrice (u * Y) X k q k' k' κt N τ c' PG PR P₀ (Nat.mul_pos u1 hT.one.1) X1 hT.events.2 le_rfl (hT.one.2.trans (Nat.mul_le_mul_right _ uY)) hT.events.1 hT.first.1 (hT.first.2.trans (Nat.mul_le_mul_right _ uY))
    fun f hf => ⟨(hT.groups f hf).1, (hT.groups f hf).2.trans (Nat.mul_le_mul_right _ uY)⟩
  have up : P.unit n 0 ≤ u * Y := pu.trans (Nat.le_mul_of_pos_right _ hT.one.1)
  have good : Q.Good S (fun i z => (R true).F q true i z - (R false).F q true i z) K (4 * X * k') ρ := by
    refine r2.looser (pu.trans uK) f1 (((Nat.mul_le_mul_right _ up).trans f2).trans ?_)
    obtain ⟨A, hA⟩ : ∃ A, A = ∑ f ∈ Finset.range q, PG f + ∑ f ∈ Finset.range q, PR f + ∑ f ∈ Finset.range (q + 1), P₀ f := ⟨_, rfl⟩
    have a1 : A ≤ 20 * X ^ 2 * A := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (Nat.pow_pos X1))
    show _ ≤ K * (X * Y) ^ 2 * ((1 + q) * (1 + k) + (∑ f ∈ Finset.range q, PG f + ∑ f ∈ Finset.range q, PR f + ∑ f ∈ Finset.range (q + 1), P₀ f))
    calc _ = 20 * (u * Y) ^ 2 * X ^ 2 * ((1 + q) * (k + 1)) + (u * Y) ^ 2 * A := by rw [hA]
      _ ≤ 20 * (u * Y) ^ 2 * X ^ 2 * ((1 + q) * (k + 1)) + (u * Y) ^ 2 * (20 * X ^ 2 * A) := Nat.add_le_add_left (Nat.mul_le_mul_left _ a1) _
      _ = _ := by rw [eK, hA]; ring
  refine ⟨good, fun h0 L hL o => ?_⟩
  have g' : Q.Good S (gap fun s i z => if s then (R true).F q true i z else (R false).F q true i z) K (4 * X * k') ρ := good
  obtain ⟨v1, v2⟩ := dateGood S (fun s i z => if s then (R true).F q true i z else (R false).F q true i z) (old false) Q κ K (4 * X * k') ρ (fun i z hz => ⟨(hR.old false i z hz).1.trans (h0 i z hz).symm, (hR.old false i z hz).2⟩) g' L hL o
  exact ⟨v1, v2⟩

/-- From a long list to a short one: the factor `1 + q` also at the length. -/
theorem short_time {K Z q ℓ k A : ℕ} (hZ : 1 ≤ Z) : K * (ℓ + 1) + K * Z * ((1 + q) * (1 + k) + A) ≤ 2 * (K * Z * ((1 + q) * (1 + ℓ + k) + A)) := by
  have s1 : K * (ℓ + 1) ≤ K * Z * ((1 + q) * (1 + ℓ)) := by
    refine Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hZ) ?_
    rw [add_comm ℓ]; exact Nat.le_mul_of_pos_left _ (by omega)
  have s2 : (1 + q) * (1 + ℓ) + ((1 + q) * (1 + k) + A) ≤ 2 * ((1 + q) * (1 + ℓ + k) + A) := by nlinarith
  calc _ ≤ K * Z * ((1 + q) * (1 + ℓ)) + K * Z * ((1 + q) * (1 + k) + A) := Nat.add_le_add_right s1 _
    _ = K * Z * ((1 + q) * (1 + ℓ) + ((1 + q) * (1 + k) + A)) := by ring
    _ ≤ K * Z * (2 * ((1 + q) * (1 + ℓ + k) + A)) := Nat.mul_le_mul_left _ s2
    _ = _ := by ring

/-- **lem:row-screen (Screen of a row), (a).**  "Let two dates of one period with `k'` events between them be given.  In the situation of lem:row, if all inputs start at the first cut, the first profiles have a screen with the price `1 + k` and `≲ k'` flags, and the values at the last cut change by `≲ k'` patches, then the change at the last cut has a screen with `≲ k'` flags in the time (eq:row-price)." -/
theorem lem_row_screen_a : ∃ c₀ e₀ : ℕ, ∀ (ν : Type) [Inhabited ν] (R : Bool → Row) (C : Bool → Crew ν) (Note : ℕ → Bool → ℤ → ℤ → ν → Prop) (low : ℤ → Steps ℤ) (old : Bool → ℤ → ℤ → Steps ℤ) (test : ℕ → List (Case ν) → Steps (List Bool))
    (κ φ κt k k' n d h e e' Y : ℕ) (c PG P₀ N τ c' PR : ℕ → ℕ), RowSetting R C Note low old test κ φ κt k k' n d h e e' c PG P₀ N τ →
    let q := (R false).g
    let X := (κ + 1) * (φ + 1)
    Tests q k k' X Y κt c' N τ PR →
    ∀ L : List Box, (∀ b ∈ L, b.In ((R false).shape 0)) → Ordered L →
    let r := (rowScreenT C low old test q d h e e').test L
    List.Forall₂ (fun b o => ∀ v ∈ o, ∀ i z, b.Has i z → (R true).F q true i z - (R false).F q true i z = v) L r.val ∧ r.val.countP Option.isNone ≤ 4 * X * k' ∧
      r.cost ≤ c₀ * lg n ^ e₀ * (X * Y) ^ 2 * ((1 + q) * (1 + L.length + k) + (∑ f ∈ Finset.range q, PG f + ∑ f ∈ Finset.range q, PR f + ∑ f ∈ Finset.range (q + 1), P₀ f)) := by
  obtain ⟨c₀, e₀, H⟩ := cor_row_long_a
  refine ⟨2 * c₀, e₀, fun ν _ R C Note low old test κ φ κt k k' n d h e e' Y c PG P₀ N τ c' PR hR => ?_⟩
  intro q X hT L hL o r
  obtain ⟨r1, r2, r3⟩ := (H ν R C Note low old test κ φ κt k k' n d h e e' Y c PG P₀ N τ c' PR hR hT).1.test L hL o
  have XY : 1 ≤ (X * Y) ^ 2 := Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos κ) (Nat.succ_pos φ)) hT.one.1)
  exact ⟨r1, r2, r3.trans ((short_time XY).trans (le_of_eq (by ring)))⟩

end RangeLIS.Curve.Text
