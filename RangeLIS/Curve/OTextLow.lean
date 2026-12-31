import RangeLIS.Curve.OLifeGood

/-!
# The text word for word, §16.3: between openings; **`lem_low_life_a`**, **`lem_low_life_b`**, **`lem_low_life_periods`** (lem:low-life)

**Paper:** `lem:low-life`.

| the text | here |
|---|---|
| (a) "If a region of a group is replaced, its solvers for the inputs of `τ₀` are built" | `attachT`: the live maximum of one layer with `Zc.length` points in its span and the pivots `X.p₀ … X.p₁`, for the entrance profile `ω^{τ₀,f}` that is kept in `A`; the sum over the layers and terms is taken by the owner of the region |
| (b) one period: the opening `τ₀` (`Y.P`) and two dates of it | `Between`; `k' = Y.gap.count` events between the two dates |
| "Let an opening be made after every `D` events that concern it" | the hypotheses `≤ D` on the events since the opening |
| the desks of the turned and of the forward row, with their prices | `Desk.Good`, `PG'` and `PG` |
| lem:dates for the groups between the two dates | `Tested`: `c' f` of the `k'` events in the group `f`, the price `PR f` |
| several periods | `lifeScreen`: the screens of the two partial periods and the prepared changes of the full periods between them |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.BelowHalf.Sel (Marks MatReads legA legB)
open RangeLIS.Curve.Pass (Desk walkT)
open RangeLIS.Curve.Low

/-- **lem:low-life (Between openings), (a), for one layer.**  "If a region of a group is replaced, its solvers for the inputs of `τ₀` are built in `≲ 1 + m + (number of its terms and pivots)` time for `m` points, whatever the number of starts."

`k` is the cut at the entrance of the group; `ra`, `rc` read the legs of the new layer; the result is a right live maximum for the weights `ω^{τ₀,k}` of all inputs `Z.a … Z.μ`.  The number of inputs is not in the time. -/
theorem lem_low_life_a : ∃ c₀ e₀ : ℕ, ∀ (n κ V' k : ℕ) (Z : Low) (A : Sweep) (X : Curve.Slab) (z₀ z₁ a b L : ℤ) (Zc : List Point) (mk : ℤ → Point) (ra rc : Entry) (h : ℤ → Steps ℤ), Z.Ok → Z.T false Z.a Z.b ≤ V' → k ≤ Z.g →
    (famReadT A).Reads (full Z.a Z.μ Z.a Z.b) (Z.row.F k false) κ → X.Good n → (X.i₀ = Z.a ∧ X.i₁ = Z.μ) → (Z.a ≤ X.x₀ ∧ X.x₁ ≤ Z.b) → X.p₁ - X.p₀ < 2 ^ X.d → z₀ ≤ z₁ → z₁ - z₀ ≤ n →
    Sorted Zc → (Zc.map Prod.snd).Nodup → Zc.length ≤ n → Marks a b X.p₀ X.p₁ mk → (∀ p q, X.p₀ ≤ p → p < q → q ≤ X.p₁ → (mk p).2 < (mk q).2) →
    (∀ p, X.p₀ ≤ p → p ≤ X.p₁ → X.x₀ ≤ (mk p).2 ∧ (h p).val = (mk p).2 ∧ (h p).cost ≤ κ) → 2 * V' + Zc.length < L →
    MatReads ra κ (legA Zc a X.x₀ X.x₁ X.p₀ X.p₁ mk) → MatReads rc κ (legB Zc b X.p₀ X.p₁ z₀ z₁ mk) →
    let r := attachT A X z₀ z₁ ra rc h L Zc
    (∃ O : Origin, O.f = Z.row.F k false ∧ O.A = legFirst Zc a mk L ∧ O.C = legSecond Zc b mk L ∧ r.val.Good O n (c₀ * lg n ^ e₀ * (κ + 1))) ∧ (r.val.X = X ∧ r.val.z₀ = z₀ ∧ r.val.z₁ = z₁) ∧
      r.cost ≤ c₀ * lg n ^ e₀ * (κ + 1) * (1 + Zc.length + (X.p₁ - X.p₀).toNat) := by
  obtain ⟨P, hP⟩ := attachGood
  refine ⟨P.c, P.e, fun n κ V' k Z A X z₀ z₁ a b L Zc mk ra rc h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := hP n κ V' k Z A X z₀ z₁ a b L Zc mk ra rc h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  exact ⟨a1, ⟨a2, a3, a4⟩, a5.trans (le_of_eq (by unfold Price.unit; ring))⟩

variable {ν : Type}

/-- **One period**: the opening and two later dates, at most `D` events, `q` forward and `q'` turned groups with their desks since the opening, and direct reads at the opening. -/
structure Period (Y : Between) (q' : ℕ) (cut' : ℕ → ℤ) (back : Bool → List (Desk ν)) (desk : Bool → ℕ → Desk ν) (old : Entry) (Note' : ℕ → ℤ → ℤ → ν → Prop) (Note : ℕ → Bool → ℤ → ℤ → ν → Prop) (κ φ D n d h e e' : ℕ)
    (c PG : ℕ → ℕ) (PG' : Bool → ℕ → ℕ) : Prop where
  right : ∀ s, (Y.since s).Ok ∧ Turned (Y.since s) q' cut'
  few : ∀ s, backCount (Y.since s) q' cut' ≤ D ∧ (Y.since s).count ≤ D
  size : 3 * D ≤ n ∧ Y.b - Y.a ≤ n
  sites : Y.b - Y.a < 2 ^ d ∧ d ≤ lg n + 1
  pairs : Y.μ + Y.b - (Y.a + Y.a) + 1 < 2 ^ h ∧ h ≤ lg n + 1
  starts : Y.μ - Y.a + 1 ≤ 2 ^ e ∧ e ≤ lg n + 2
  axes : 2 * (Y.μ - Y.a) + 2 * (Y.b - Y.a) + 1 ≤ 2 ^ e' ∧ e' ≤ lg n + 3
  turned : ∀ s, (back s).length = q' ∧ ∀ k (hk : k < (back s).length), ∃ c ≤ 3 * D, ((back s)[k]).Good ((Y.since s).back q' cut').row (Note' k) k κ φ (3 * D) c (PG' s k)
  forward : ∀ k < Y.g, c k ≤ 3 * D ∧ ∀ s, (desk s k).Good (Y.since s).row (Note (k + 1) s) k κ φ (3 * D) (c k) (PG k)
  old : old.Reads (full Y.a Y.μ Y.a Y.b) ((Y.since false).row.F Y.g false) κ

/-- lem:dates for the forward groups between the two dates; `X = (κ + 1)(φ + 1)`, `U` is the factor hidden in `≲` there. -/
structure Tested (Y : Between) (raw : ℕ → List (Case ν) → Steps (List Bool)) (Note : ℕ → Bool → ℤ → ℤ → ν → Prop) (U X κt : ℕ) (c' N τ PR : ℕ → ℕ) : Prop where
  one : 1 ≤ U ∧ κt + 1 ≤ U * X
  events : ∑ k ∈ Finset.range Y.g, c' k ≤ Y.gap.count
  tests : ∀ k < Y.g, TestGood (lowFactor Y.gap) Note (k + 1) (raw k) (N k) κt (τ k)
  prices : ∀ k < Y.g, N k ≤ X * c' k ∧ τ k ≤ U * (X * (c' k + 1) + PR k)

/-- **lem:low-life (Between openings), (b), one period.**  "For any date an ordered list of `ℓ` pairs of the rectangle is answered, and for any two dates of the life with `k'` events between them there is a screen of the change of `T` with `≲ k'` flags, in `≲ 1 + ℓ + k' + (1+q)(1+D) + ∑_G (P_G - 1)` time."

`r` makes the screen `r.val` for the two dates.  With `B` the bound without `ℓ`: making it costs at most `B`, a list of `ℓ` boxes at most `K (ℓ + 1) + B`.  If the first date is the opening (`Y.es₁ = []`), the values at the second date are found on any ordered list of points (`lowPointsT`), where `T_{τ₀}` is read directly. -/
theorem lem_low_life_b : ∃ c₀ e₀ : ℕ, ∀ (ν : Type) [Inhabited ν] (Y : Between) (q' : ℕ) (cut' : ℕ → ℤ) (back : Bool → List (Desk ν)) (desk : Bool → ℕ → Desk ν) (old : Entry) (raw : ℕ → List (Case ν) → Steps (List Bool))
    (Note' : ℕ → ℤ → ℤ → ν → Prop) (Note : ℕ → Bool → ℤ → ℤ → ν → Prop) (κ φ D n d h e e' U κt : ℕ) (c PG c' N τ PR : ℕ → ℕ) (PG' : Bool → ℕ → ℕ),
    Period Y q' cut' back desk old Note' Note κ φ D n d h e e' c PG PG' →
    let X := (κ + 1) * (φ + 1)
    Tested Y raw Note U X κt c' N τ PR →
    let r := lowScreenT d Y.g e e' Y.a Y.μ Y.b back (fun Qs => walkT (fun s => lowCrew Y.a Y.b (Qs s) d (desk s)) (fun _ => return Y.a) (fun _ => old) Y.g d h) raw
    let k' := Y.gap.count
    let K := c₀ * lg n ^ e₀
    let B := K * (U * X) ^ 2 * ((1 + Y.g + q') * (1 + D) + (∑ f ∈ Finset.range Y.g, PG f + ∑ f ∈ Finset.range Y.g, PR f + ∑ s : Bool, ∑ f ∈ Finset.range q', PG' s f))
    r.cost ≤ B ∧ r.val.Good (full Y.a Y.μ Y.μ Y.b) (fun i z => Y.gap.T true i z - Y.gap.T false i z) K (19 * X * k') B ∧
      (Y.es₁ = [] → ∀ L : List (ℤ × ℤ), (∀ x ∈ L, (full Y.a Y.μ Y.μ Y.b).Feas x.1 x.2) → OrderedPts L →
        (lowPointsT old r.val L).val = L.map (fun x => Y.gap.T true x.1 x.2) ∧ (lowPointsT old r.val L).cost ≤ (2 * (κ + K) + 3) * (L.length + 1) + B) := by
  obtain ⟨P, hP⟩ := lowScreenGood
  refine ⟨300 * (P.c + 1) ^ 2, 2 * P.e, fun ν _ Y q' cut' back desk old raw Note' Note κ φ D n d h e e' U κt c PG c' N τ PR PG' hY => ?_⟩
  intro X hT r k' K B
  have l1 : 1 ≤ lg n := by unfold lg; omega
  obtain ⟨g1, g2⟩ := hP ν Y q' cut' back desk old raw Note' Note κ φ κt (3 * D) n d h e e' c PG N τ PG' (fun s => ⟨(hY.right s).1, (hY.right s).2, (hY.few s).1.trans (by omega), Nat.mul_le_mul_left _ (hY.few s).2⟩)
    hY.size.1 hY.size.2 hY.sites hY.pairs hY.starts hY.axes hY.turned hY.forward hY.old hT.tests
  obtain ⟨u, hu⟩ : ∃ u, u = (P.c + 1) * lg n ^ P.e := ⟨_, rfl⟩
  have u1 : 1 ≤ u := hu ▸ Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos l1)
  have pu : P.unit n 0 ≤ u := by rw [hu]; unfold Price.unit; rw [Nat.zero_add, mul_one]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have eK : K = 300 * u ^ 2 := by rw [hu]; show 300 * (P.c + 1) ^ 2 * lg n ^ (2 * P.e) = _; rw [mul_pow, ← pow_mul, mul_comm P.e 2]; ring
  have uK : u ≤ K := eK ▸ (Nat.le_self_pow (by norm_num) u).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have X1 : 1 ≤ X := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have uU : U ≤ u * U := Nat.le_mul_of_pos_left _ u1
  have pU : P.unit n 0 ≤ u * U := pu.trans (Nat.le_mul_of_pos_right _ hT.one.1)
  have kD : k' ≤ 3 * D := by
    have : Y.gap.count ≤ (Y.since true).count := by
      show Y.es₂.countP _ ≤ (Y.es₁ ++ Y.es₂).countP _
      rw [List.countP_append]; exact Nat.le_add_left _ _
    exact this.trans ((hY.few true).2.trans (by omega))
  obtain ⟨p1, p2⟩ := price21 (u * U) X (3 * D) Y.g q' k' κt N τ c' PG PR PG' (Nat.mul_pos u1 hT.one.1) X1 kD (hT.one.2.trans (Nat.mul_le_mul_right _ uU)) hT.events
    fun k hk => ⟨(hT.prices k hk).1, (hT.prices k hk).2.trans (Nat.mul_le_mul_right _ uU)⟩
  have eB : 100 * (u * U) ^ 2 * X ^ 2 * ((1 + Y.g + q') * (3 * D + 1)) + (u * U) ^ 2 * (∑ k ∈ Finset.range Y.g, PG k + ∑ k ∈ Finset.range Y.g, PR k + ∑ s : Bool, ∑ k ∈ Finset.range q', PG' s k) ≤ B := by
    obtain ⟨Pr, hPr⟩ : ∃ A, A = ∑ k ∈ Finset.range Y.g, PG k + ∑ k ∈ Finset.range Y.g, PR k + ∑ s : Bool, ∑ k ∈ Finset.range q', PG' s k := ⟨_, rfl⟩
    show _ ≤ K * (U * X) ^ 2 * ((1 + Y.g + q') * (1 + D) + (∑ f ∈ Finset.range Y.g, PG f + ∑ f ∈ Finset.range Y.g, PR f + ∑ s : Bool, ∑ f ∈ Finset.range q', PG' s f))
    rw [← hPr, eK]
    have a1 : Pr ≤ 300 * X ^ 2 * Pr := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (Nat.pow_pos X1))
    calc _ ≤ 100 * (u * U) ^ 2 * X ^ 2 * ((1 + Y.g + q') * (3 * (1 + D))) + (u * U) ^ 2 * (300 * X ^ 2 * Pr) := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul_left _ a1)
      _ = _ := by ring
  have c1 := (Nat.add_le_add (Nat.mul_le_mul_right _ pU) (Nat.mul_le_mul_right _ pU)).trans (p1.trans eB)
  have good : r.val.Good (full Y.a Y.μ Y.μ Y.b) (fun i z => Y.gap.T true i z - Y.gap.T false i z) K (19 * X * k') B := screen_dearer g1 (pu.trans uK) p2 ((Nat.le_add_left _ _).trans c1)
  refine ⟨g2.trans ((Nat.le_add_right _ _).trans c1), good, fun h0 L hL o => ?_⟩
  refine lowPointsGood Y.gap old r.val (κ + K) (19 * X * k') B (fun i z hz => ?_) (screen_dearer good (Nat.le_add_left _ _) le_rfl le_rfl) L hL o
  obtain ⟨f1, f2, f3⟩ := feas_full.1 hz
  have o1 := (hY.right true).1.order
  obtain ⟨v1, v2⟩ := hY.old i z (feas_full.2 ⟨f1, by show Y.a ≤ z; have h1 : Y.a < Y.μ := o1.1; have h2 : Y.μ ≤ z := f2; omega, f3⟩)
  refine ⟨v1.trans ?_, v2.trans (Nat.le_add_right _ _)⟩
  refine (Low.exact (hY.right false).1 false f1 f2).trans ?_
  show ((PaperText.Below.tr _ _ _ _ _ : ℕ) : ℤ) = ((PaperText.Below.tr _ _ _ _ _ : ℕ) : ℤ)
  congr 2
  show Y.P = PaperText.Below.runEv Y.P Y.es₁
  rw [h0]; rfl

/-- **lem:low-life, (b), several periods.**  "For two dates in different periods the change of `T` is the sum of a change up to the end of the first period, the changes over the full periods between, and a change from the start of the last period on."

`Q` and `Q'` are screens of the two partial periods (`lem_low_life_b`), with `φ₁`, `φ₂` flags; `M` are the prepared changes of the full periods; the `i`-th one contains `D.2 ≥ 1` events and is a sum of as many signed patches.  With `k'' = ∑ D.2` the sum has a screen with at most `φ₁ + 2k'' + φ₂` flags, and `≲ 1 + ℓ + k''` is added to the time. -/
theorem lem_low_life_periods : ∃ c₀ e₀ : ℕ, ∀ (n κ φ₁ φ₂ ρ₁ ρ₂ : ℕ) (x₁ x₂ z₁ z₂ : ℤ) (Q Q' : Screen) (D₀ D₁ : Mat) (M : List RectIndex) (Ds : List (Mat × ℕ)), x₁ ≤ x₂ → x₂ - x₁ ≤ n → z₁ ≤ z₂ → z₂ - z₁ ≤ n →
    Q.Good (full x₁ x₂ z₁ z₂) D₀ κ φ₁ ρ₁ → Q'.Good (full x₁ x₂ z₁ z₂) D₁ κ φ₂ ρ₂ → List.Forall₂ (fun I D => Exact I.testT (full x₁ x₂ z₁ z₂) D.1 κ ∧ Masks (full x₁ x₂ z₁ z₂) D.2 D.1 ∧ 1 ≤ D.2) M Ds →
    let K := c₀ * lg n ^ e₀ * (κ + 1)
    let k'' := (Ds.map Prod.snd).sum
    (lifeScreen Q M Q').Good (full x₁ x₂ z₁ z₂) (fun x z => D₀ x z + (Ds.map fun D => D.1 x z).sum + D₁ x z) K (φ₁ + 2 * k'' + φ₂) (ρ₁ + K * k'' + ρ₂) := by
  obtain ⟨P, hP⟩ := lifeGood
  exact ⟨P.c, P.e, fun n κ φ₁ φ₂ ρ₁ ρ₂ x₁ x₂ z₁ z₂ Q Q' D₀ D₁ M Ds h1 h2 h3 h4 h5 h6 h7 => hP n κ φ₁ φ₂ ρ₁ ρ₂ x₁ x₂ z₁ z₂ Q Q' D₀ D₁ M Ds h1 h2 h3 h4 h5 h6 h7⟩

end RangeLIS.Curve.Text
