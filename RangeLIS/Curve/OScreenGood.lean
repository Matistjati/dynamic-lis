import RangeLIS.Curve.OScreen

/-!
# O4: (21)

**Paper:** `lem:low-life`.

`lowScreenGood`: the two divider lines (19), the three screens of the inputs, and P6 (`rowScreenGood`) with the inputs as the common first factor.  `price21`: the numbers.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve.Pass (Desk Row Twin Twins walkT RowSetting rowScreenT rowScreenGood)
open RangeLIS.PaperText.Below (Ev runEv OkRun OneEach)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {ν : Type}

/-- The opening against itself. -/
theorem open_runs {Z : Low} (h : Z.a ≤ Z.μ) : Runs (fun x => Z.q false x - Z.q false x) Z.a Z.μ [(Z.a, Z.μ, 0)] :=
  ⟨splits_one h fun _ _ _ => sub_self _, List.isChain_singleton _⟩

/-- The prices of P4 and of the first factor put together. -/
theorem screen_price {κ φ κt κt' q p : ℕ} (hκ : κt' = κt + κ + q + 2 * p + 3) : κt' + 1 + (κ + q + 1) * (φ + 1) ≤ (q + 2 * p + 5) * (κt + 1 + (κ + 1) * (φ + 1)) ∧ (κ + q + 1) * (φ + 1) ≤ (q + 1) * ((κ + 1) * (φ + 1)) := by
  have h2 : (κ + q + 1) * (φ + 1) ≤ (q + 1) * ((κ + 1) * (φ + 1)) := by
    calc _ ≤ ((q + 1) * (κ + 1)) * (φ + 1) := Nat.mul_le_mul_right _ (by nlinarith [Nat.zero_le (q * κ)])
      _ = _ := by ring
  refine ⟨?_, h2⟩
  set X := (κ + 1) * (φ + 1) with hX
  have h3 : κ + 1 ≤ X := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h4 : (q + 2 * p + 5) * (κt + 1 + X) = (q + 1) * X + (2 * p + 4) * X + (q + 2 * p + 5) * (κt + 1) := by ring
  have h5 : X ≤ (2 * p + 4) * X := Nat.le_mul_of_pos_left _ (by omega)
  have h6 : κt + 1 + (q + 2 * p + 4) ≤ (q + 2 * p + 5) * (κt + 1) := by nlinarith [Nat.zero_le (κt * (q + 2 * p))]
  omega

/-- The allowance of P6 with the allowance `2 p m` of the first factor. -/
theorem screen_allow {R K F g κt' X' κt X D PG τ q p m : ℕ} (h1 : κt' + 1 + X' ≤ (q + 2 * p + 5) * (κt + 1 + X)) (h2 : X' ≤ (q + 1) * X) (hK : R * (q + 2 * p + 5) ≤ K) :
    R * ((F + 1) * ((g + 1) * (κt' + 1 + X')) + X' * ((g + 1) * (D + 1)) + PG + 0 + (2 * (p * m) + τ)) ≤ K * ((F + 1) * ((g + 1) * (κt + 1 + X)) + X * ((g + 1) * (D + 1)) + PG + τ + m) := by
  set c := q + 2 * p + 5 with hc
  have a1 : (F + 1) * ((g + 1) * (κt' + 1 + X')) ≤ c * ((F + 1) * ((g + 1) * (κt + 1 + X))) := by
    calc _ ≤ (F + 1) * ((g + 1) * (c * (κt + 1 + X))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      _ = _ := by ring
  have a2 : X' * ((g + 1) * (D + 1)) ≤ c * (X * ((g + 1) * (D + 1))) := by
    calc _ ≤ c * X * ((g + 1) * (D + 1)) := Nat.mul_le_mul_right _ (h2.trans (Nat.mul_le_mul_right _ (by omega)))
      _ = _ := by ring
  have a3 : ∀ z, z ≤ c * z := fun z => Nat.le_mul_of_pos_left _ (by omega)
  have a4 : 2 * (p * m) ≤ c * m := by
    calc _ = 2 * p * m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have b1 := a3 PG
  have b2 := a3 τ
  calc _ ≤ R * (c * ((F + 1) * ((g + 1) * (κt + 1 + X))) + c * (X * ((g + 1) * (D + 1))) + c * PG + c * τ + c * m) := Nat.mul_le_mul_left _ (by omega)
    _ = R * c * ((F + 1) * ((g + 1) * (κt + 1 + X)) + X * ((g + 1) * (D + 1)) + PG + τ + m) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hK

/-- Shapes field by field: the profiles of the rows are not looked at. -/
theorem shape_eq {R R' : Row} {k k' : ℕ} (h1 : R.a k = R'.a k') (h2 : R.n₁ = R'.n₁) (h3 : R.e = R'.e) (h4 : R.l = R'.l) : R.shape k = R'.shape k' := by
  unfold Row.shape; rw [h1, h2, h3, h4]

/-- The masks of the exterior difference. -/
theorem since_masks {Y : Between} (h : Y.gap.Ok) : Masks ((Y.since false).row.shape 0) (3 * Y.gap.count) (gap (Twin.of fun s => (Y.since s).row).last) := by
  have m := (Low.near h (le_refl Y.gap.g)).masks
  have e1 : Y.gap.row.F Y.gap.g true = (Y.since true).row.F Y.g true := gap_row Y true Y.g
  have e2 : Y.gap.row.F Y.gap.g false = (Y.since false).row.F Y.g true := gap_row Y false Y.g
  rw [e1, e2] at m
  have e3 : gap (Twin.of fun s => (Y.since s).row).last = fun x j => (Y.since true).row.F Y.g true x j - (Y.since false).row.F Y.g true x j := rfl
  have e4 : Y.gap.row.shape Y.gap.g = (Y.since false).row.shape 0 := shape_eq rfl rfl rfl rfl
  rw [e4] at m
  rw [e3]
  exact m

/-- The first factor needs no note. -/
def noteOf (Note : ℕ → Bool → ℤ → ℤ → ν → Prop) : ℕ → Bool → ℤ → ℤ → ν → Prop
  | 0 => fun _ _ _ _ => True
  | k + 1 => Note (k + 1)

/-- The tests of the factors: the entrance rectangles once, then the raw groups. -/
def testOf (Q : Screen) (raw : ℕ → List (Case ν) → Steps (List Bool)) : ℕ → List (Case ν) → Steps (List Bool)
  | 0 => entranceT Q
  | k + 1 => raw k

/-- A number for the first factor and one for each group. -/
def numOf (m : ℕ) (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 => N k

theorem sum_numOf (m : ℕ) (N : ℕ → ℕ) (g : ℕ) : ∑ k ∈ Finset.range (g + 1), numOf m N k = (∑ k ∈ Finset.range g, N k) + m := Finset.sum_range_succ' _ _

theorem test_note {f : ℕ → Factor} {Note : ℕ → Bool → ℤ → ℤ → ν → Prop} {k : ℕ} {t : List (Case ν) → Steps (List Bool)} {M κ₁ κ₂ σ : ℕ} (hκ : κ₁ ≤ κ₂) (h : TestGood f Note (k + 1) t M κ₁ σ) : TestGood f (noteOf Note) (k + 1) t M κ₂ σ := fun L ok ord => by
  obtain ⟨a1, a2, a3⟩ := h L (fun x hx => ⟨(ok x hx).ends, (ok x hx).low, (ok x hx).high⟩) ord
  exact ⟨a1, a2, a3.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hκ) _)⟩

/-- A larger price for a place. -/
theorem test_dearer {f : ℕ → Factor} {Note : ℕ → Bool → ℤ → ℤ → ν → Prop} {k : ℕ} {t : List (Case ν) → Steps (List Bool)} {M κ₁ κ₂ σ : ℕ} (hκ : κ₁ ≤ κ₂) (h : TestGood f Note k t M κ₁ σ) : TestGood f Note k t M κ₂ σ := fun L ok ord =>
  ⟨(h L ok ord).1, (h L ok ord).2.1, (h L ok ord).2.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hκ) _)⟩

/-- **The hypotheses of P6** for the crossing: `Qs s` the inputs from the opening to the date `s`, `Q` those between the two dates. -/
theorem low_setting [Inhabited ν] {Y : Between} {desk : Bool → ℕ → Desk ν} {old : Entry} {raw : ℕ → List (Case ν) → Steps (List Bool)} {Note : ℕ → Bool → ℤ → ℤ → ν → Prop} {Qs : Bool → Screen} {Q : Screen} {κ φ κt κt' D n d h e e' p : ℕ} {c PG N τ : ℕ → ℕ}
    (hZ : ∀ s, (Y.since s).Ok ∧ 3 * (Y.since s).count ≤ D) (hn : Y.b - Y.a ≤ n) (hd : Y.b - Y.a < 2 ^ d ∧ d ≤ lg n + 1) (hh : Y.μ + Y.b - (Y.a + Y.a) + 1 < 2 ^ h ∧ h ≤ lg n + 1)
    (he : Y.μ - Y.a + 1 ≤ 2 ^ e ∧ e ≤ lg n + 2) (he' : 2 * (Y.μ - Y.a) + 2 * (Y.b - Y.a) + 1 ≤ 2 ^ e' ∧ e' ≤ lg n + 3)
    (hdesk : ∀ k < Y.g, c k ≤ D ∧ ∀ s, (desk s k).Good (Y.since s).row (Note (k + 1) s) k κ φ D (c k) (PG k)) (hold : old.Reads (full Y.a Y.μ Y.a Y.b) ((Y.since false).row.F Y.g false) κ)
    (hraw : ∀ k < Y.g, TestGood (lowFactor Y.gap) Note (k + 1) (raw k) (N k) κt (τ k))
    (gQ : ∀ s, (Qs s).Good ((Y.since s).row.shape 0) ((Y.since s).row.turn 0) p (6 * (Y.since s).count) (p * (Y.since s).count))
    (gG : Q.Good (full Y.a Y.μ Y.a Y.b) (Y.gap.row.turn 0) p (6 * Y.gap.count) (p * Y.gap.count)) (hκt : κt' = κt + κ + lowCrewGood.1.unit n p + 2 * p + 3) :
    RowSetting (fun s => (Y.since s).row) (fun s => lowCrew Y.a Y.b (Qs s) d (desk s)) (noteOf Note) (fun _ => return Y.a) (fun _ => old) (testOf Q raw) (κ + lowCrewGood.1.unit n p) φ κt' D (3 * Y.gap.count) n d h e e' c PG (fun _ => 0)
      (numOf (2 * (6 * Y.gap.count)) N) (numOf (2 * (p * Y.gap.count)) τ) where
  twins := since_twins Y
  rows s := Low.good (hZ s).1 (hZ s).2
  crews s := lowCrewGood.2 ν (Y.since s) (fun k => Note (k + 1) s) κ p φ D n d c PG (Qs s) (desk s) (hZ s).1 (hZ s).2 hd.1 hd.2 hn (gQ s) fun k hk => (hdesk k hk).2 s
  events k hk := (hdesk k hk).1
  plain _ _ _ := trivial
  low _ _ _ := ⟨rfl, Nat.zero_le _⟩
  old s i j f := by
    have f' := feas_full'.1 f
    obtain ⟨r1, r2⟩ := hold i j (feas_full.2 ⟨f'.1, f'.2⟩)
    refine ⟨r1.trans ?_, r2.trans (Nat.le_add_right _ _)⟩
    cases s <;> rfl
  tests k hk := by
    rw [since_factor]
    cases k with
    | zero => exact test_dearer (by omega) (entrance_good (Note := noteOf Note) (Z := Y.gap) gG)
    | succ k => exact test_note (by omega) (hraw k (Nat.lt_of_succ_lt_succ hk))
  price := by omega
  masks := since_masks (gap_ok (hZ true).1)
  size := hd
  pairs := hh
  names := he
  axes := he'

/-- The build: two lines, three screens. -/
theorem build_price {A₀ A₁ B₀ B₁ B₂ l₀ l₁ S D u p K : ℕ} (a₀ : A₀ ≤ u * (S + D + 1)) (a₁ : A₁ ≤ u * (S + D + 1)) (h₀ : l₀ ≤ 2 * D + 1) (h₁ : l₁ ≤ 2 * D + 1) (b₀ : B₀ ≤ p * (1 + l₀ + D + 1)) (b₁ : B₁ ≤ p * (1 + l₁ + D + 1)) (b₂ : B₂ ≤ p * (l₀ + l₁ + D + 1))
    (hK : 2 * u + 13 * p ≤ K) : A₀ + (A₁ + (B₀ + (B₁ + (B₂ + 0)))) ≤ K * (S + D + 1) := by
  have c0 : B₀ ≤ p * (4 * (S + D + 1)) := b₀.trans (Nat.mul_le_mul_left _ (by omega))
  have c1 : B₁ ≤ p * (4 * (S + D + 1)) := b₁.trans (Nat.mul_le_mul_left _ (by omega))
  have c2 : B₂ ≤ p * (5 * (S + D + 1)) := b₂.trans (Nat.mul_le_mul_left _ (by omega))
  calc _ ≤ u * (S + D + 1) + u * (S + D + 1) + p * (4 * (S + D + 1)) + p * (4 * (S + D + 1)) + p * (5 * (S + D + 1)) := by omega
    _ = (2 * u + 13 * p) * (S + D + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hK

/-- **(21).** -/
noncomputable def lowScreenGood : {P // LowScreenGood P} := by
  apply Classical.indefiniteDescription
  obtain ⟨P, hP⟩ : Cheap fun n _ => rowScreenGood.1.unit n 0 * (lowCrewGood.1.unit n (inputGood.1.unit n 0) + 2 * inputGood.1.unit n 0 + 5) + (2 * dividerGood.1.unit n 0 + 13 * inputGood.1.unit n 0) := by cheap
  refine ⟨P, fun ν _ Y g' cut' back desk old raw Note' Note κ φ κt D n d h e e' c PG N τ PG' hZ hDn hn hd hh he he' hback hdesk hold hraw => ?_⟩
  have h0 := hP n 0
  beta_reduce at h0
  set p := inputGood.1.unit n 0 with hp
  set q := lowCrewGood.1.unit n p with hq
  have hgap : Y.gap.Ok := gap_ok (hZ true).1
  obtain ⟨o1, o2⟩ : Y.a < Y.μ ∧ Y.μ ≤ Y.b := hgap.order
  have k0 := (hZ false).2.2.2
  have k1 := (hZ true).2.2.2
  have k2 : Y.gap.count ≤ (Y.since true).count := by
    show Y.es₂.countP _ ≤ (Y.es₁ ++ Y.es₂).countP _
    rw [List.countP_append]; exact Nat.le_add_left _ _
  -- the two divider lines
  have dv := fun s => dividerGood.2 ν (Y.since s) g' cut' (back s) Note' κ φ D n d (PG' s) (hZ s).1 (hZ s).2.1 (hZ s).2.2.1 (hback s).1 (hback s).2 (by show Y.μ - Y.a < _; omega) hd.2
  obtain ⟨u0, u1, u2⟩ := dv false
  obtain ⟨v0, v1, v2⟩ := dv true
  -- the screens of the inputs
  have i0 := inputGood.2 (Y.since false) n ((Y.since false).q false) [(Y.a, Y.μ, 0)] _ (hZ false).1 hn (by omega) (open_runs o1.le) u0
  have i1 := inputGood.2 (Y.since true) n ((Y.since true).q false) [(Y.a, Y.μ, 0)] _ (hZ true).1 hn (by omega) (open_runs o1.le) v0
  have i2 := inputGood.2 Y.gap n ((Y.since false).q false) (dividerT d Y.a Y.μ (back false)).val (dividerT d Y.a Y.μ (back true)).val hgap hn (by omega) (by rw [gap_q Y false]; exact u0) (by rw [gap_q Y true]; exact v0)
  have st := low_setting (Y := Y) (desk := desk) (old := old) (raw := raw) (Note := Note) (Qs := fun s => if s then (inputT Y.a Y.μ Y.b [(Y.a, Y.μ, 0)] (dividerT d Y.a Y.μ (back true)).val).val else (inputT Y.a Y.μ Y.b [(Y.a, Y.μ, 0)] (dividerT d Y.a Y.μ (back false)).val).val) (Q := (inputT Y.a Y.μ Y.b (dividerT d Y.a Y.μ (back false)).val (dividerT d Y.a Y.μ (back true)).val).val)
    (p := p) (κt' := κt + κ + q + 2 * p + 3) (fun s => ⟨(hZ s).1, (hZ s).2.2.2⟩) hn hd hh he he' hdesk hold hraw (fun s => by cases s <;> [exact i0.1; exact i1.1]) i2.1 rfl
  have K := (rowScreenGood.2 ν _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st).2
  intro r F X
  constructor
  · have eF : (∑ k ∈ Finset.range ((Y.since false).row.g + 1), numOf (2 * (6 * Y.gap.count)) N k) + 2 * (3 * Y.gap.count) = F := by
      rw [sum_numOf]; show (∑ k ∈ Finset.range Y.g, N k) + 2 * (6 * Y.gap.count) + 2 * (3 * Y.gap.count) = 18 * Y.gap.count + ∑ k ∈ Finset.range Y.g, N k
      ring
    have eτ : ∑ k ∈ Finset.range ((Y.since false).row.g + 1), numOf (2 * (p * Y.gap.count)) τ k = 2 * (p * Y.gap.count) + ∑ k ∈ Finset.range Y.g, τ k := by
      rw [sum_numOf]; exact Nat.add_comm _ _
    beta_reduce at K
    rw [eF, eτ, Finset.sum_const_zero] at K
    obtain ⟨s1, s2⟩ := screen_price (κ := κ) (φ := φ) (κt := κt) (q := q) (p := p) rfl
    refine screen_part (S := (Y.since false).row.shape 0) (D := gap (Twin.of fun s => (Y.since s).row).last) (screen_dearer K ?_ le_rfl (screen_allow s1 s2 (by omega))) fun i j f => ?_
    · exact (Nat.le_mul_of_pos_right _ (by omega)).trans ((Nat.le_add_right _ _).trans h0)
    · obtain ⟨f1, f2, f3⟩ := feas_full.1 f
      refine ⟨feas_full'.2 ⟨f1, by show Y.a ≤ j; omega, f3⟩, ?_⟩
      have e1 := Low.exact hgap true f1 f2
      have e2 := Low.exact hgap false f1 f2
      show Y.gap.T true i j - Y.gap.T false i j = (Y.since true).row.F Y.g true i j - (Y.since false).row.F Y.g true i j
      rw [← gap_row Y true, ← gap_row Y false]
      exact (congrArg₂ (· - ·) e1 e2).symm
  · have sb : ∑ s : Bool, ∑ k ∈ Finset.range g', (X * (D + 1) + PG' s k) = (∑ k ∈ Finset.range g', (X * (D + 1) + PG' true k)) + ∑ k ∈ Finset.range g', (X * (D + 1) + PG' false k) := Fintype.sum_bool _
    rw [sb]
    have u3 : (dividerT d Y.a Y.μ (back false)).cost ≤ dividerGood.1.unit n 0 * ((∑ k ∈ Finset.range g', (X * (D + 1) + PG' false k)) + D + 1) := u2
    have v3 : (dividerT d Y.a Y.μ (back true)).cost ≤ dividerGood.1.unit n 0 * ((∑ k ∈ Finset.range g', (X * (D + 1) + PG' true k)) + D + 1) := v2
    have u4 : (dividerT d Y.a Y.μ (back false)).val.length ≤ 2 * D + 1 := u1
    have v4 : (dividerT d Y.a Y.μ (back true)).val.length ≤ 2 * D + 1 := v1
    have j0 : (inputT Y.a Y.μ Y.b [(Y.a, Y.μ, 0)] (dividerT d Y.a Y.μ (back false)).val).cost ≤ p * (1 + (dividerT d Y.a Y.μ (back false)).val.length + (Y.since false).count + 1) := i0.2
    have j1 : (inputT Y.a Y.μ Y.b [(Y.a, Y.μ, 0)] (dividerT d Y.a Y.μ (back true)).val).cost ≤ p * (1 + (dividerT d Y.a Y.μ (back true)).val.length + (Y.since true).count + 1) := i1.2
    have j2 : (inputT Y.a Y.μ Y.b (dividerT d Y.a Y.μ (back false)).val (dividerT d Y.a Y.μ (back true)).val).cost ≤ p * ((dividerT d Y.a Y.μ (back false)).val.length + (dividerT d Y.a Y.μ (back true)).val.length + Y.gap.count + 1) := i2.2
    exact build_price (u := dividerGood.1.unit n 0) (p := p) (u3.trans (Nat.mul_le_mul_left _ (by omega))) (v3.trans (Nat.mul_le_mul_left _ (by omega))) u4 v4 (j0.trans (Nat.mul_le_mul_left _ (by omega))) (j1.trans (Nat.mul_le_mul_left _ (by omega))) (j2.trans (Nat.mul_le_mul_left _ (by omega))) (by omega)

/-- **(21), the numbers.** -/
theorem price21 : Price21 := by
  intro U X D g g' m κt N τ c PG PR PG' hU hX hm hκ hc hN F
  have n1 : ∑ k ∈ Finset.range g, N k ≤ X * m := by
    calc _ ≤ ∑ k ∈ Finset.range g, X * c k := Finset.sum_le_sum fun k hk => (hN k (Finset.mem_range.1 hk)).1
      _ = X * ∑ k ∈ Finset.range g, c k := by rw [Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ hc
  have hF : F ≤ 19 * X * m := by
    have : m ≤ X * m := Nat.le_mul_of_pos_left _ hX
    have e : 19 * X * m = 19 * (X * m) := by ring
    show 18 * m + _ ≤ _
    omega
  refine ⟨?_, hF⟩
  have t1 : ∑ k ∈ Finset.range g, τ k ≤ U * (X * (m + g)) + U * ∑ k ∈ Finset.range g, PR k := by
    calc _ ≤ ∑ k ∈ Finset.range g, U * (X * (c k + 1) + PR k) := Finset.sum_le_sum fun k hk => (hN k (Finset.mem_range.1 hk)).2
      _ = U * (X * ((∑ k ∈ Finset.range g, c k) + g)) + U * ∑ k ∈ Finset.range g, PR k := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]; simp; ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) _
  have b1 : ∑ s : Bool, ∑ k ∈ Finset.range g', (X * (D + 1) + PG' s k) = 2 * (g' * (X * (D + 1))) + ∑ s : Bool, ∑ k ∈ Finset.range g', PG' s k := by
    rw [Fintype.sum_bool, Fintype.sum_bool]; simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  rw [b1]
  set B := ∑ s : Bool, ∑ k ∈ Finset.range g', PG' s k
  set G := ∑ k ∈ Finset.range g, PG k
  set Tt := ∑ k ∈ Finset.range g, τ k
  set H := ∑ k ∈ Finset.range g, PR k
  set Z := (1 + g + g') * (D + 1) with hZ
  have z1 : D + 1 ≤ Z := Nat.le_mul_of_pos_left _ (by omega)
  have z2 : (g + 1) * (D + 1) ≤ Z := Nat.mul_le_mul_right _ (by omega)
  have z3 : g' * (D + 1) ≤ Z := Nat.mul_le_mul_right _ (by omega)
  have z4 : m + g ≤ Z := by nlinarith [Nat.zero_le (g * D), Nat.zero_le (g' * (D + 1))]
  have uX : 1 ≤ U * X := Nat.mul_pos hU hX
  have xx : X ≤ U * X := Nat.le_mul_of_pos_left _ hU
  -- a compressed list
  have p1 : (F + 1) * ((g + 1) * (κt + 1 + X)) ≤ 40 * (U * X ^ 2 * Z) := by
    have f1 : F + 1 ≤ 20 * X * (D + 1) := by
      have : 19 * X * m ≤ 19 * X * D := Nat.mul_le_mul_left _ hm
      have e : 20 * X * (D + 1) = 19 * X * D + X * D + 20 * X := by ring
      omega
    calc _ ≤ 20 * X * (D + 1) * ((g + 1) * (2 * (U * X))) := Nat.mul_le_mul f1 (Nat.mul_le_mul_left _ (by omega))
      _ = 40 * (U * X ^ 2 * ((g + 1) * (D + 1))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ z2)
  have w1 : ∀ z, z ≤ Z → X * z ≤ U * X ^ 2 * Z := fun z hz => by
    calc X * z ≤ (U * X * X) * Z := Nat.mul_le_mul (xx.trans (Nat.le_mul_of_pos_right _ hX)) hz
      _ = _ := by ring
  have p2 := w1 _ z2
  have p3 : g' * (X * (D + 1)) ≤ U * X ^ 2 * Z := by
    have := w1 _ z3
    calc _ = X * (g' * (D + 1)) := by ring
      _ ≤ _ := this
  have p4 : D + 1 ≤ U * X ^ 2 * Z := (Nat.le_mul_of_pos_left _ hX).trans (w1 _ z1)
  have p5 : U * (X * (m + g)) ≤ U * (U * X ^ 2 * Z) := Nat.mul_le_mul_left _ (w1 _ z4)
  have p5' : U * (X * (m + g)) ≤ U * X ^ 2 * Z := by
    calc _ = U * X * (m + g) := by ring
      _ ≤ (U * X * X) * Z := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hX) z4
      _ = _ := by ring
  have u2 : ∀ z, U * z ≤ U ^ 2 * z := fun z => Nat.mul_le_mul_right _ (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hU)
  have e1 : 100 * U ^ 2 * X ^ 2 * Z = U * (100 * (U * X ^ 2 * Z)) := by ring
  have e2 : U ^ 2 * (G + H + B) = U ^ 2 * G + U ^ 2 * H + U ^ 2 * B := by ring
  have q1 : U * (2 * (g' * (X * (D + 1))) + B + D + 1) + U * ((F + 1) * ((g + 1) * (κt + 1 + X)) + X * ((g + 1) * (D + 1)) + G + Tt + m) ≤ U * (100 * (U * X ^ 2 * Z) + B + G + U * H) := by
    rw [← Nat.mul_add]
    refine Nat.mul_le_mul_left _ ?_
    omega
  rw [e1, e2]
  refine q1.trans ?_
  have e3 : U * (100 * (U * X ^ 2 * Z) + B + G + U * H) = U * (100 * (U * X ^ 2 * Z)) + U * B + U * G + U ^ 2 * H := by ring
  rw [e3]
  have := u2 B
  have := u2 G
  omega

end RangeLIS.Curve.Low
