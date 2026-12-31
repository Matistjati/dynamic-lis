import RangeLIS.Curve.OLifeStatements
import RangeLIS.Curve.OCrew
import RangeLIS.Curve.QRow

/-!
# O4, two dates of one period: parts of the proof of (21)

**Paper:** `lem:low-life`.

* `entrance_good`: "The entrance rectangles (18) are tested **once** at the first factor": both boxes of every place on the screen of the inputs.
* `gap_ok`, `gap_pts`: the crossing between the two requested dates.
* `lowPointsGood`: the values at a date.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.Curve.Pass (Desk Row Twin Twins walkT)
open RangeLIS.PaperText.Below (Ev runEv OkRun OneEach)
open DynLIS.CubeOuter (Price lg)

variable {ν : Type}

/-- A screen on a part of its domain. -/
theorem screen_part {S S' : Shape} {D D' : Mat} {Q : Screen} {κ φ ρ : ℕ} (h : Q.Good S D κ φ ρ) (e : ∀ i j, S'.Feas i j → S.Feas i j ∧ D' i j = D i j) : Q.Good S' D' κ φ ρ where
  points L a b := by
    obtain ⟨h1, h2⟩ := h.points L (fun x hx => (e _ _ (a x hx)).1) b
    exact ⟨h1.trans (List.map_congr_left fun x hx => ((e _ _ (a x hx)).2).symm), h2⟩
  test L a b := by
    obtain ⟨h1, h2, h3⟩ := h.test L (fun b hb => ⟨(a b hb).1, fun i j k => (e i j ((a b hb).2 i j k)).1⟩) b
    refine ⟨?_, h2, h3⟩
    have := forall₂_mem h1
    exact this.imp fun b o ⟨hb, k⟩ c hc i j f => by rw [(e i j ((a b hb).2 i j f)).2]; exact k c hc i j f

/-- The places where one of two tests fails. -/
theorem both_count : ∀ (A B : List (Option ℤ)), (List.zipWith (fun o o' : Option ℤ => o.isSome && o'.isSome) A B).countP (fun t => !t) ≤ A.countP Option.isNone + B.countP Option.isNone
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: A, b :: B => by
    have := both_count A B
    rw [List.zipWith_cons_cons]
    simp only [List.countP_cons]
    cases a <;> cases b <;> simp <;> omega

theorem both_right {α : Type} {p q : α → Option ℤ → Prop} {r : α → Prop} (h : ∀ x a b, p x a → q x b → a.isSome = true → b.isSome = true → r x) : ∀ {L : List α} {A B : List (Option ℤ)}, List.Forall₂ p L A → List.Forall₂ q L B →
    List.Forall₂ (fun x t => t = true → r x) L (List.zipWith (fun o o' : Option ℤ => o.isSome && o'.isSome) A B)
  | [], _, _, .nil, .nil => .nil
  | _ :: _, _, _, .cons a as, .cons b bs => .cons (fun t => by rw [Bool.and_eq_true] at t; exact h _ _ _ a b t.1 t.2) (both_right h as bs)

/-- **The first factor**, "whose entrance rectangles are tested once". -/
theorem entrance_good {Z : Low} {Q : Screen} {Note : ℕ → Bool → ℤ → ℤ → ν → Prop} {κ φ ρ : ℕ} (hQ : Q.Good (full Z.a Z.μ Z.a Z.b) (Z.row.turn 0) κ φ ρ) : TestGood (lowFactor Z) Note 0 (entranceT Q) (2 * φ) (2 * κ + 3) (2 * ρ) := fun L ok ord => by
  have hin : ∀ s, ∀ b ∈ L.map fun x : Case ν => x.box s, b.In (full Z.a Z.μ Z.a Z.b) := fun s b hb => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    obtain ⟨h1, h2, h3⟩ := (ok x hx).ends s
    have h2 : (Z.a ≤ (x.box s).r₁ ∧ (x.box s).r₁ ≤ Z.μ) ∧ Z.a ≤ (x.box s).c₁ ∧ (x.box s).c₁ ≤ Z.b := h2
    have h3 : (Z.a ≤ (x.box s).r₂ ∧ (x.box s).r₂ ≤ Z.μ) ∧ Z.a ≤ (x.box s).c₂ ∧ (x.box s).c₂ ≤ Z.b := h3
    refine ⟨h1, fun p j k => ?_⟩
    unfold Box.Has at k
    exact feas_full.2 ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  have hord : ∀ s, Ordered (L.map fun x : Case ν => x.box s) := fun s => List.pairwise_map.2 (ord.imp fun h => h s)
  obtain ⟨a1, a2, a3⟩ := hQ.test _ (hin false) (hord false)
  obtain ⟨b1, b2, b3⟩ := hQ.test _ (hin true) (hord true)
  set T := Q.test (L.map fun x : Case ν => x.box false) with eT
  set T' := Q.test (L.map fun x : Case ν => x.box true) with eT'
  obtain ⟨z1, z2⟩ := zipT_spec (fun (o o' : Option ℤ) => o.isSome && o'.isSome) T.val T'.val
  have ev : (entranceT Q L).val = List.zipWith (fun (o o' : Option ℤ) => o.isSome && o'.isSome) T.val T'.val := by
    rw [← z1]; simp only [entranceT, val_bind, val_mapL, eT, eT']
  have ec : (entranceT Q L).cost = L.length + 1 + (T.cost + (L.length + 1 + (T'.cost + (zipT (fun (o o' : Option ℤ) => o.isSome && o'.isSome) T.val T'.val).cost))) := by
    simp only [entranceT, val_bind, cost_bind, val_mapL, cost_mapL, eT, eT']
  rw [ev, ec]
  have lT : T.val.length = L.length := by rw [← a1.length_eq, List.length_map]
  rw [List.length_map] at a3 b3
  refine ⟨?_, (both_count _ _).trans (by omega), ?_⟩
  · refine both_right (fun x a b ha hb sa sb => ?_) (List.forall₂_map_left_iff.1 a1) (List.forall₂_map_left_iff.1 b1)
    refine .plain fun d => ?_
    cases d
    · obtain ⟨c, rfl⟩ := Option.isSome_iff_exists.1 sa
      exact ⟨c, fun i j k _ => ha c rfl i j k⟩
    · obtain ⟨c, rfl⟩ := Option.isSome_iff_exists.1 sb
      exact ⟨c, fun i j k _ => hb c rfl i j k⟩
  · have : (2 * κ + 3) * (L.length + 1) = 2 * (κ * (L.length + 1)) + 3 * (L.length + 1) := by ring
    rw [this]; omega

/-! ### The two dates -/

theorem gap_pts (Y : Between) (s : Bool) : Y.gap.pts s = (Y.since s).pts true := by
  cases s
  · rfl
  · exact (RangeLIS.PaperText.Below.runEv_append Y.P Y.es₁ Y.es₂).symm

theorem gap_ok {Y : Between} (h : (Y.since true).Ok) : Y.gap.Ok := by
  have k := RangeLIS.PaperText.Below.okRun_append.1 (show OkRun Y.P (Y.es₁ ++ Y.es₂) from h.run)
  exact ⟨OkRun.one h.one k.1, k.2, h.cuts, h.order⟩

/-- The profile at the date `s`, seen from the opening and from the other date. -/
theorem gap_row (Y : Between) (s : Bool) (k : ℕ) : Y.gap.row.F k s = (Y.since s).row.F k true := by
  show fam (Y.gap.pts s) _ _ _ _ _ = fam ((Y.since s).pts true) _ _ _ _ _
  rw [gap_pts]; rfl

theorem gap_raw (Y : Between) (s : Bool) (k : ℕ) : Y.gap.row.M k s = (Y.since s).row.M k true := by
  show slab (Y.gap.pts s) _ _ = slab ((Y.since s).pts true) _ _
  rw [gap_pts]; rfl

theorem gap_q (Y : Between) (s : Bool) : Y.gap.q s = (Y.since s).q true := by
  show divider (Y.gap.pts s) _ _ _ = divider ((Y.since s).pts true) _ _ _
  rw [gap_pts]; rfl

theorem since_twins (Y : Between) : Twins fun s => (Y.since s).row := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩

/-- The factors of P6 are those of (21). -/
theorem since_factor (Y : Between) : (Twin.of fun s => (Y.since s).row).factor = lowFactor Y.gap := funext fun k => by
  cases k with
  | zero =>
    have e : (fun s => Y.gap.row.F 0 s) = fun s => (Y.since s).row.F 0 true := funext fun s => gap_row Y s 0
    show (⟨_, fun s => (Y.since s).row.F 0 true⟩ : Factor) = ⟨_, fun s => Y.gap.row.F 0 s⟩
    rw [e]; rfl
  | succ k =>
    have e : (fun s => Y.gap.row.M k s) = fun s => (Y.since s).row.M k true := funext fun s => gap_raw Y s k
    show (⟨_, fun s => (Y.since s).row.M k true⟩ : Factor) = ⟨_, fun s => Y.gap.row.M k s⟩
    rw [e]; rfl

/-! ### Values -/

theorem lowPointsGood : LowPointsGood := fun Z old Q κ φ ρ ho hQ L hL ord => by
  obtain ⟨q1, q2⟩ := hQ.points L hL ord
  have t1 : (traverseL (fun x : ℤ × ℤ => old x.1 x.2) L).val = L.map fun x => Z.T false x.1 x.2 := by
    rw [val_traverseL]; exact List.map_congr_left fun x hx => (ho x.1 x.2 (hL x hx)).1
  have t2 := cost_traverseL_le (fun x : ℤ × ℤ => old x.1 x.2) L κ fun x hx => (ho x.1 x.2 (hL x hx)).2
  obtain ⟨z1, z2⟩ := zipT_spec (fun v d : ℤ => v + d) (L.map fun x => Z.T false x.1 x.2) (L.map fun x => Z.T true x.1 x.2 - Z.T false x.1 x.2)
  have ev : (lowPointsT old Q L).val = (zipT (fun v d : ℤ => v + d) (L.map fun x => Z.T false x.1 x.2) (L.map fun x => Z.T true x.1 x.2 - Z.T false x.1 x.2)).val := by
    simp only [lowPointsT, val_bind, t1, q1]
  have ec : (lowPointsT old Q L).cost = (traverseL (fun x : ℤ × ℤ => old x.1 x.2) L).cost + ((Q.points L).cost + (zipT (fun v d : ℤ => v + d) (L.map fun x => Z.T false x.1 x.2) (L.map fun x => Z.T true x.1 x.2 - Z.T false x.1 x.2)).cost) := by
    simp only [lowPointsT, cost_bind, t1, q1]
  constructor
  · rw [ev, z1, List.zipWith_map, List.zipWith_self]
    exact List.map_congr_left fun x _ => by ring
  · rw [ec]
    rw [List.length_map] at z2
    have : (2 * κ + 3) * (L.length + 1) = 2 * (κ * (L.length + 1)) + 3 * (L.length + 1) := by ring
    have : κ * (L.length + 1) = κ * L.length + κ := by ring
    have : (κ + 1) * L.length = κ * L.length + L.length := by ring
    have : L.length * (κ + 1) = κ * L.length + L.length := by ring
    have : L.length * κ = κ * L.length := by ring
    omega

end RangeLIS.Curve.Low
