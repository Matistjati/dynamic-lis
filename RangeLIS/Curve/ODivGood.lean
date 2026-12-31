import RangeLIS.Curve.ODivPieces
import RangeLIS.Curve.PLeg
import RangeLIS.Curve.RIndexGood

/-!
# O2: the divider on demand, the screen of the inputs, the row for P4

**Paper:** `lem:divider`, `lem:row`.

* `dividerGood`: (19), one passage of P3 for each group of the turned row (`legGood`).
* `gapGood`: two dates; at most `2 k + 1` runs, whatever the age of the opening is.
* `inputGood`: (18) for the difference, as a direct comparison of R1 (`rectGood`, `sumGood`) with the event count `3 k`.
* `lowCrewGood`: the initial corrections by the ordered bisection of H1 (`linesT_spec`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve.Pass (Row Desk Crew Leg legT legGood)
open RangeLIS.PaperText.Below (Ev runEv)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

/-! ### (19) -/

theorem lastT_spec : ∀ (W : List (List Piece)) (A : List Piece) (g : ℕ), W.length = g + 1 → (lastT A W).val = W.getD g [] ∧ (lastT A W).cost = g + 2
  | [], _, _, h => by simp at h
  | [B], _, g, h => by
    obtain rfl : g = 0 := by simpa using h
    exact ⟨rfl, rfl⟩
  | B :: C :: W, _, g, h => by
    obtain ⟨g, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by simp at h; omega⟩
    obtain ⟨h1, h2⟩ := lastT_spec (C :: W) B g (by simpa using h)
    refine ⟨?_, ?_⟩
    · show (lastT B (C :: W)).val = _
      rw [h1]; rfl
    · show 1 + (lastT B (C :: W)).cost = _
      rw [h2]; ring

/-- **(19).** -/
noncomputable def dividerGood : {P // DividerGood P} := by
  apply Classical.indefiniteDescription
  obtain ⟨P, hP⟩ : Cheap fun n _ => legGood.1.unit n 0 + 8 := by cheap
  refine ⟨P, fun ν Z g' cut' route Note κ φ D n d PG hZ hT hD hr hdesk hd hn => ?_⟩
  have h0 := hP n 0
  beta_reduce at h0
  have o1 := hZ.order.1
  have bg := (backOk Z g' cut' hZ hT).good hD
  have zero : ∀ x, (Z.back g' cut').row.turn 0 0 x = 0 := fun x => by
    have : ∀ Q : Finset PaperText.Below.Pt, PaperText.Below.ch Q (cut' 0, 0) (cut' 0, x) = 0 := fun Q => PaperText.Below.ch_zero fun h => lt_irrefl _ h.1
    show (PaperText.Below.ch _ (cut' 0, 0) (cut' 0, x) : ℤ) - PaperText.Below.ch _ (cut' 0, 0) (cut' 0, x) = 0
    rw [this, this]; simp
  obtain ⟨l1, l2, l3⟩ := legGood.2 ν ⟨0, 0, Z.μ - Z.a, route, [(0, Z.μ - Z.a, 0)]⟩ (Z.back g' cut').row Note κ φ D n d PG
    ⟨bg, ⟨rfl, fun _ => rfl, rfl, rfl⟩, ⟨splits_one (by simp only; omega) fun i _ _ => zero i, List.isChain_singleton _⟩, hr, hdesk⟩ (by show Z.μ - Z.a - 0 < _; omega) hn
  simp only at l1 l2 l3
  set W := legT d 0 0 (Z.μ - Z.a) route [(0, Z.μ - Z.a, 0)] with eW
  have eg : (Z.back g' cut').row.g = g' := rfl
  rw [eg] at l1 l2 l3
  obtain ⟨m1, m2⟩ := lastT_spec W.val [] g' l1
  obtain ⟨l4, l5⟩ := l2 g' le_rfl
  rw [← m1] at l4 l5
  obtain ⟨t1, t2, t3⟩ := turnRuns_spec (μ := Z.μ) (by omega) l4
  intro r
  have ev : r.val = (turnRunsT Z.μ (lastT [] W.val).val []).val := rfl
  have ec : r.cost = W.cost + ((lastT [] W.val).cost + (turnRunsT Z.μ (lastT [] W.val).val []).cost) := rfl
  rw [ev, ec, m2, t3]
  refine ⟨?_, by rw [t2]; exact l5, ?_⟩
  · rw [show Z.μ - (Z.μ - Z.a) = Z.a by ring, sub_zero] at t1
    refine ⟨splits_congr (fun x x1 x2 => ?_) t1.1, t1.2⟩
    rw [backProfile Z g' cut' hZ hT true x x1 x2, backProfile Z g' cut' hZ hT false x x1 x2]; rfl
  · set Y := ∑ k ∈ Finset.range g', ((κ + 1) * (φ + 1) * (D + 1) + PG k) with eY
    have y1 : g' ≤ Y := by
      calc g' = ∑ k ∈ Finset.range g', 1 := by simp
        _ ≤ Y := Finset.sum_le_sum fun k _ => le_trans (Nat.succ_le_of_lt (by positivity)) (Nat.le_add_right _ _)
    calc _ ≤ legGood.1.unit n 0 * Y + 8 * (Y + D + 1) := by omega
      _ ≤ legGood.1.unit n 0 * (Y + D + 1) + 8 * (Y + D + 1) := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
      _ = (legGood.1.unit n 0 + 8) * (Y + D + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h0

/-! ### Two dates -/

theorem units (Z : Low) (hZ : Z.Ok) : ∃ ws : List (Bool × ℤ × ℤ), ws.length ≤ Z.count ∧ ∀ x, Z.a ≤ x → Z.q true x - Z.q false x = total ws x :=
  divider_units hZ.order.2 Z.es Z.P hZ.one hZ.run

noncomputable def gapGood : {P // GapGood P} := by
  apply Classical.indefiniteDescription
  obtain ⟨P, hP⟩ : Cheap fun _ _ => 3 := by cheap
  refine ⟨P, fun Z q₀ A A' hZ h h' => ?_⟩
  have h0 := hP 0 0
  beta_reduce at h0
  obtain ⟨s1, s2, s3⟩ := minusT_spec (A'.length + A.length) A' A Z.a le_rfl h'.1 h.1
  have s1' : Splits (fun x => Z.q true x - Z.q false x) Z.μ Z.a (minusT A' A).val := splits_congr (fun i _ _ => by ring) s1
  obtain ⟨m1, m2, -⟩ := mergeT_spec _ rfl s1'
  obtain ⟨ws, w1, w2⟩ := units Z hZ
  intro r
  have ev : r.val = (mergeT (minusT A' A).val).val := rfl
  have ec : r.cost = (minusT A' A).cost + (mergeT (minusT A' A).val).cost := rfl
  rw [ev, ec]
  refine ⟨m1, ?_, fun x x1 _ => ?_, ?_⟩
  · have a1 := runs_length hZ.order.1.le m1
    have a2 := vary_congr (f := fun x => Z.q true x - Z.q false x) (g := total ws) (l := Z.a) (h := Z.μ) fun p p1 _ => w2 p p1
    have a3 := vary_total Z.a Z.μ ws
    omega
  · rw [w2 x x1]
    exact (total_le x ws).trans (by exact_mod_cast w1)
  · calc _ ≤ 3 * (A.length + A'.length + 1) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ h0

/-- A screen with larger numbers. -/
theorem screen_dearer {S : Shape} {D : Mat} {Q : Screen} {κ κ' φ φ' ρ ρ' : ℕ} (h : Q.Good S D κ φ ρ) (h1 : κ ≤ κ') (h2 : φ ≤ φ') (h3 : ρ ≤ ρ') : Q.Good S D κ' φ' ρ' where
  points L a b := ⟨(h.points L a b).1, (h.points L a b).2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ h1) h3)⟩
  test L a b := ⟨(h.test L a b).1, (h.test L a b).2.1.trans h2, (h.test L a b).2.2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ h1) h3)⟩

/-- **The screen of the inputs.** -/
noncomputable def inputGood : {P // InputGood P} := by
  apply Classical.indefiniteDescription
  obtain ⟨P, hP⟩ : Cheap fun n _ => gapGood.1.unit 0 0 + 4 + 6 * rectGood.1.unit (5 * n + 2) 0 + 3 * sumGood.1.unit n (rectGood.1.unit (5 * n + 2) 0) + 3 * sumGood.1.unit n 0 := by cheap
  refine ⟨P, fun Z n q₀ A A' hZ hn hc h h' => ?_⟩
  have h0 := hP n 0
  beta_reduce at h0
  obtain ⟨o1, o2⟩ := hZ.order
  obtain ⟨g1, g2, g3, g4⟩ := gapGood.2 Z q₀ A A' hZ h h'
  obtain ⟨r1, r2, r3, r4, r5⟩ := inputRects_spec (a := Z.a) o1.le _ _ le_rfl g1.1
  set D := gapT A A' with eD
  set R := inputRects Z.a Z.μ D.val with eR
  have turn0 : ∀ i x, (full Z.a Z.μ Z.a Z.b).Feas i x → rectSum R.val i x = Z.row.turn 0 i x := fun i x f => by
    obtain ⟨⟨i1, i2⟩, x1, x2⟩ := feas_full.1 f
    have q : ∀ s, Z.row.F 0 s i x = min 0 (Z.q s i - Z.q s x) := fun s => Low.empty_prefix s x1
    have e : Z.row.turn 0 i x = Z.row.F 0 true i x - Z.row.F 0 false i x := rfl
    rw [r4 i x x1 i2, e, q, q]
    have m : ∀ s, ∀ p p', p ≤ p' → Z.q s p' ≤ Z.q s p := fun s => (divider_ok (Z.pts s) (Z.cut 0) (Z.cut Z.g) Z.μ).anti
    rcases le_or_gt i x with c | c
    · rw [ite_eq_left (Or.inl c)]
      have := m true i x c; have := m false i x c; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have := m true x i c.le; have := m false x i c.le; omega
  have sg : ∀ κ (ts : List BoxTest) (Ds : List (Mat × ℕ)), _ := fun κ ts Ds => sumGood.2 n κ Z.a Z.μ Z.a Z.b ts Ds o1.le (by omega) (by omega) hn
  have ev : inputT Z.a Z.μ Z.b A A' = (do let D ← gapT A A'; let R ← inputRects Z.a Z.μ D; match R with | [] => return sumScreen [] | R => do let I ← rectsT Z.a Z.μ Z.a Z.b R; return sumScreen [I.testT]) := rfl
  have pc : D.cost ≤ gapGood.1.unit 0 0 * (A.length + A'.length + Z.count + 1) := g4.trans (Nat.mul_le_mul_left _ (by omega))
  have fin : ∀ z, z ≤ gapGood.1.unit 0 0 + 4 + 6 * rectGood.1.unit (5 * n + 2) 0 → z * (A.length + A'.length + Z.count + 1) ≤ P.unit n 0 * (A.length + A'.length + Z.count + 1) := fun z hz => Nat.mul_le_mul_right _ (by omega)
  have e1 : (4 : ℕ) * (A.length + A'.length + Z.count + 1) = 4 * (A.length + A'.length + Z.count) + 4 := by ring
  have rl : R.val.length ≤ 4 * Z.count + 2 := by omega
  cases hR : R.val with
  | nil =>
    have v : (inputT Z.a Z.μ Z.b A A').val = sumScreen [] := by rw [ev]; simp only [val_bind]; rw [← eD, ← eR, hR]; rfl
    have c : (inputT Z.a Z.μ Z.b A A').cost = D.cost + (R.cost + 0) := by rw [ev]; simp only [cost_bind]; rw [← eD, ← eR, hR]; rfl
    intro r
    rw [show r.val = _ from v, show r.cost = _ from c]
    constructor
    · refine screen_dearer (Screen.Good.congr (sg 0 [] [] List.Forall₂.nil) fun i x f => ?_) (by omega) (by simp [countSum]) (by simp [countSum])
      rw [← turn0 i x f, hR]; rfl
    · refine le_trans ?_ (fin (gapGood.1.unit 0 0 + 4) (by omega))
      rw [Nat.add_mul]; omega
  | cons y R' =>
    have pos : 1 ≤ Z.count := by
      by_contra hc
      have : R.val = [] := r5 fun p hp => by
        obtain ⟨p1, p2⟩ := splits_mem g1.1 p hp
        have a1 := p2 p.1 le_rfl p1.2.1
        have a2 := g3 p.1 p1.1 (p1.2.1.trans p1.2.2)
        rw [show Z.count = 0 by omega, Nat.cast_zero] at a2
        have := abs_nonpos_iff.1 a2
        omega
      rw [hR] at this; exact absurd this (by simp)
    obtain ⟨t1, -, t2⟩ := rectGood.2 n Z.a Z.μ Z.a Z.b R.val o1.le (by omega) (by omega) hn r1
    have pu : rectGood.1.unit (n + R.val.length) 0 ≤ rectGood.1.unit (5 * n + 2) 0 := unit_grow _ (by omega)
    have v : (inputT Z.a Z.μ Z.b A A').val = sumScreen [(rectsT Z.a Z.μ Z.a Z.b R.val).val.testT] := by rw [ev]; simp only [val_bind]; rw [← eD, ← eR, hR]; rfl
    have c : (inputT Z.a Z.μ Z.b A A').cost = D.cost + (R.cost + ((rectsT Z.a Z.μ Z.a Z.b R.val).cost + 0)) := by rw [ev]; simp only [cost_bind]; rw [← eD, ← eR, hR]; rfl
    intro r
    rw [show r.val = _ from v, show r.cost = _ from c]
    have ms : Masks (full Z.a Z.μ Z.a Z.b) (3 * Z.count) (Z.row.turn 0) := (Low.near hZ (Nat.zero_le _)).masks
    have key := sg (rectGood.1.unit (5 * n + 2) 0) [(rectsT Z.a Z.μ Z.a Z.b R.val).val.testT] [(Z.row.turn 0, 3 * Z.count)] (List.Forall₂.cons ⟨fun b hb => by
      obtain ⟨b1, b2⟩ := t2 b hb
      refine ⟨fun c => (b1 c).trans ⟨fun g p j q => ?_, fun g p j q => ?_⟩, b2.trans pu⟩
      · show Z.row.turn 0 p j = c
        rw [← turn0 p j (hb.2 p j q)]; exact g p j q
      · rw [turn0 p j (hb.2 p j q)]; exact g p j q, ms, by omega⟩ List.Forall₂.nil)
    constructor
    · refine screen_dearer (Screen.Good.congr key fun i x f => by simp [matSum]) (by omega) (by simp [countSum]; omega) ?_
      have e2 : countSum [(Z.row.turn 0, 3 * Z.count)] = 3 * Z.count := by simp [countSum]
      rw [e2]
      calc _ = 3 * sumGood.1.unit n (rectGood.1.unit (5 * n + 2) 0) * Z.count := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · have t1' : (rectsT Z.a Z.μ Z.a Z.b R.val).cost ≤ 6 * rectGood.1.unit (5 * n + 2) 0 * (A.length + A'.length + Z.count + 1) := by
        refine t1.trans ((Nat.mul_le_mul pu (show R.val.length + 1 ≤ 6 * (A.length + A'.length + Z.count + 1) by omega)).trans (le_of_eq (by ring)))
      refine le_trans ?_ (fin _ le_rfl)
      rw [Nat.add_mul, Nat.add_mul]; omega

end RangeLIS.Curve.Low
