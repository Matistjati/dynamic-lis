module

public import RangeLIS.BelowHalf.PieceAMask

/-!
# Part 7, the geometry of a small piece: the edit of one layer

A new point changes the legs of a layer on one side only: two marks with changed legs on different sides would be comparable (`Rim.apart`). `one_cover`, `two_cover`: the reports of the
leg index, cut to the term, are the masks of the two legs. **`leg_edit`**: the program finds the side and makes its mask, and the other leg rests.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Ord
open DynLIS.CubeOuter (lg Price Band Jump bump)

variable {σs σl : Type} {q : Spot} {K : Inner σs σl} {V : Keep σs σl} {PL PS PM : Price} {Z Z' : List Point} {z : Point} {up : Bool} {t : Term} {ps : Array Point}

/-- Sites and marks whose leg changes. -/
def maskA (q : Spot) (t : Term) (ps : Array Point) (W : List Point) (z : Point) : ℤ → ℤ → Prop :=
  gridMask W z (fun i => t.l ≤ i ∧ i ≤ t.h) (fun p => 0 ≤ p ∧ p ≤ (ps.size : ℤ) - 1) (fun i => (q.x₀, i)) (mark ps)

/-- Marks and terminals whose leg changes. -/
def maskB (q : Spot) (t : Term) (ps : Array Point) (W : List Point) (z : Point) : ℤ → ℤ → Prop :=
  gridMask W z (fun p => 0 ≤ p ∧ p ≤ (ps.size : ℤ) - 1) (fun j => t.v ≤ j ∧ j ≤ t.w) (mark ps) fun j => (q.x₁, j)

theorem stepA (hr : Rim q t ps) (h : Turns up z Z Z') (hZ : q.Holds Z) (hZ' : q.Holds Z') :
    if up then Ups (q.matA Z t ps) (q.matA Z' t ps) (maskA q t ps (top' up Z Z') z) else Ups (q.matA Z' t ps) (q.matA Z t ps) (maskA q t ps (top' up Z Z') z) :=
  ups_of h (top_holds hZ hZ').sorted (convex_Icc _ _) (convex_Icc _ _) (column_nw _ _) hr.marks.nw

theorem stepB (hr : Rim q t ps) (h : Turns up z Z Z') (hZ : q.Holds Z) (hZ' : q.Holds Z') :
    if up then Ups (q.matB Z t ps) (q.matB Z' t ps) (maskB q t ps (top' up Z Z') z) else Ups (q.matB Z' t ps) (q.matB Z t ps) (maskB q t ps (top' up Z Z') z) :=
  ups_of h (top_holds hZ hZ').sorted (convex_Icc _ _) (convex_Icc _ _) hr.marks.nw (column_nw _ _)

/-- **One leg.** -/
theorem one_side (hr : Rim q t ps) {W : List Point} (hW : Sorted W) {i p p' j : ℤ} (ha : maskA q t ps W z i p) (hb : maskB q t ps W z p' j) : False := by
  have a := (WaveLIS.changed_dom hW ha.2).2
  have b := (WaveLIS.changed_dom hW hb.2).1
  exact hr.apart _ (mark_mem hb.1.1.1 hb.1.1.2).1 _ (mark_mem ha.1.2.1 ha.1.2.2).1 (b.1.trans_le a.1) (b.2.trans_le a.2)

/-- What an event of the leg index says, with the scores of the grid. -/
def Heard (q : Spot) (t : Term) (ps : Array Point) (W : List Point) (z : Point) (os : List (Option Band × Option Jump)) : Prop :=
  os.length = ps.size ∧ ∀ (k : ℕ) (o : Option Band × Option Jump), k < ps.size → os[k]? = some o →
    (∀ i, t.l ≤ i → i ≤ (mark ps k).2 → (WaveLIS.Changed W z (q.x₀, i) (mark ps k) ↔ ∃ b ∈ o.1, b.Row i)) ∧
    ∀ j, (mark ps k).2 ≤ j → j ≤ t.w → (WaveLIS.Changed W z (mark ps k) (q.x₁, j) ↔ ∃ J ∈ o.2, J.At j)

theorem told_of (hr : Rim q t ps) (h : Turns up z Z Z') (hZ : q.Holds Z) (hZ' : q.Holds Z') {k : ℕ} {os : List (Option Band × Option Jump)} (hl : os.length = ps.toList.length)
    (he : ∀ (s : ℕ) (p : Point) (o : Option Band × Option Jump), ps.toList[s]? = some p → os[s]? = some o →
      (∀ i ≤ p.2, (winOf t k).Covers i p.2 → (score (if up then band Z' t.l t.w else band Z t.l t.w) (q.x₀, i) p ≠ score (if up then band Z t.l t.w else band Z' t.l t.w) (q.x₀, i) p ↔
        ∃ b ∈ o.1, b.Row i)) ∧
      ∀ j ≥ p.2, (winOf t k).Covers p.2 j → score (if up then band Z' t.l t.w else band Z t.l t.w) p (q.x₁, j) =
        score (if up then band Z t.l t.w else band Z' t.l t.w) p (q.x₁, j) + bump o.2 j) : Heard q t ps (top' up Z Z') z os := by
  have hW := (top_holds (up := up) hZ hZ').sorted
  obtain ⟨e, -⟩ := edit_low h
  rw [band_top up Z Z', band_low up Z Z'] at he
  refine ⟨by simpa using hl, fun s o hs ho => ?_⟩
  have i1 : (0 : ℤ) ≤ (s : ℤ) := Int.natCast_nonneg s
  have i2 : (s : ℤ) ≤ (ps.size : ℤ) - 1 := by omega
  have m := (mark_mem i1 i2).2
  have r := (hr.inside s i1 i2).2
  rw [Int.toNat_natCast] at m
  obtain ⟨a, b⟩ := he s _ o m ho
  constructor
  · intro i h1 h2
    have := a i h2 ((winOf_covers t k _ _).2 ⟨h1, r.2⟩)
    rw [score_band (p := (q.x₀, i)) h1 r.2, score_band (p := (q.x₀, i)) h1 r.2, e] at this
    rw [changed_iff hW, this]
  · intro j h1 h2
    have := b j h1 ((winOf_covers t k _ _).2 ⟨r.1.le, h2⟩)
    rw [score_band (r := (q.x₁, j)) r.1.le h2, score_band (r := (q.x₁, j)) r.1.le h2, e] at this
    unfold WaveLIS.Changed
    rw [this]; unfold bump
    split_ifs with c
    · exact ⟨fun _ => c, fun _ => by omega⟩
    · exact ⟨fun h => by omega, fun h => absurd h c⟩

/-- The reports about the first legs. -/
theorem one_cover {W : List Point} (hW : Sorted W) {os : List (Option Band × Option Jump)} (ho : Heard q t ps W z os) (i p : ℤ) :
    (∃ r ∈ (rects (fun k o => return rectOne t ps k o) 0 os).val, r.Has i p) ↔ maskA q t ps W z i p := by
  obtain ⟨rs, -, -⟩ := rects_spec (rectOne t ps) os 0
  have at' : ∀ (k : ℕ) (b : Band), (rectOne t ps (0 + k) (some b, none)).elim False (fun r => r.Has i p) ↔ (t.l ≤ i ∧ i ≤ t.h) ∧ p = k ∧ i ≤ (mark ps k).2 ∧ b.Row i := fun k b => by
    obtain ⟨c0, c1, r0, r1⟩ := b
    have e : (ps.getD (0 + k) (0, 0)).2 = (mark ps k).2 := by rw [Nat.zero_add]; rfl
    cases r0 <;> simp only [rectOne, Option.map_some, Option.elim_some, Rect.Has, Band.Row, Option.getD_some, Option.getD_none, Option.mem_def, reduceCtorEq, false_implies, implies_true,
      Option.some.injEq, forall_eq', true_and, and_true, e] <;> omega
  constructor
  · rintro ⟨r, hr, hij⟩
    obtain ⟨⟨k, ⟨b, J⟩, hk, hb⟩, -⟩ := (rs r).1 hr
    cases b with
    | none => cases hb
    | some b =>
      obtain ⟨h1, rfl, h2, h3⟩ := (at' k b).1 (by change (rectOne t ps (0 + k) (some b, J)).elim _ _; rw [hb]; exact hij)
      have hk' : k < ps.size := by rw [← ho.1]; exact (List.getElem?_eq_some_iff.1 hk).1
      exact ⟨⟨h1, by omega, by omega⟩, (((ho.2 k _ hk' hk).1 i h1.1 h2).2 ⟨b, rfl, h3⟩)⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    obtain ⟨d1, d2⟩ := WaveLIS.changed_dom hW h4
    have d3 : i ≤ (mark ps p).2 := (show i < z.2 from d1.2).le.trans d2.2
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h2
    have hk : k < os.length := by rw [ho.1]; omega
    obtain ⟨b, hb, hR⟩ := ((ho.2 k _ (by omega) (List.getElem?_eq_getElem hk)).1 i h1.1 d3).1 h4
    have := (at' k b).2 ⟨h1, rfl, d3, hR⟩
    refine ⟨_, (rs _).2 ⟨⟨k, _, List.getElem?_eq_getElem hk, by simp only [rectOne, Option.mem_def] at hb ⊢; rw [hb]; rfl⟩, ?_⟩, this⟩
    exact ⟨this.1.1.trans_lt this.1.2, this.2.1.trans_lt this.2.2⟩

/-- The reports about the second legs. -/
theorem two_cover {W : List Point} (hW : Sorted W) {os : List (Option Band × Option Jump)} (ho : Heard q t ps W z os) (p j : ℤ) :
    (∃ r ∈ (rects (fun k o => return rectTwo t ps k o) 0 os).val, r.Has p j) ↔ maskB q t ps W z p j := by
  obtain ⟨rs, -, -⟩ := rects_spec (rectTwo t ps) os 0
  have at' : ∀ (k : ℕ) (J : Jump), (rectTwo t ps (0 + k) (none, some J)).elim False (fun r => r.Has p j) ↔ (t.v ≤ j ∧ j ≤ t.w) ∧ p = k ∧ (mark ps k).2 ≤ j ∧ J.At j := fun k J => by
    obtain ⟨c, s⟩ := J
    have e : (ps.getD (0 + k) (0, 0)).2 = (mark ps k).2 := by rw [Nat.zero_add]; rfl
    cases s <;> simp only [rectTwo, Option.map_some, Option.elim_some, Rect.Has, Jump.At, Option.getD_some, Option.getD_none, Option.mem_def, reduceCtorEq, false_implies, implies_true,
      Option.some.injEq, forall_eq', true_and, and_true, e] <;> omega
  constructor
  · rintro ⟨r, hr, hij⟩
    obtain ⟨⟨k, ⟨b, J⟩, hk, hb⟩, -⟩ := (rs r).1 hr
    cases J with
    | none => cases hb
    | some J =>
      obtain ⟨h1, rfl, h2, h3⟩ := (at' k J).1 (by change (rectTwo t ps (0 + k) (b, some J)).elim _ _; rw [hb]; exact hij)
      have hk' : k < ps.size := by rw [← ho.1]; exact (List.getElem?_eq_some_iff.1 hk).1
      exact ⟨⟨⟨by omega, by omega⟩, h1⟩, (((ho.2 k _ hk' hk).2 j h2 h1.2).2 ⟨J, rfl, h3⟩)⟩
  · rintro ⟨⟨⟨h2, h3⟩, h1⟩, h4⟩
    obtain ⟨d1, d2⟩ := WaveLIS.changed_dom hW h4
    have d3 : (mark ps p).2 ≤ j := d1.2.le.trans d2.2
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h2
    have hk : k < os.length := by rw [ho.1]; omega
    obtain ⟨J, hJ, hR⟩ := ((ho.2 k _ (by omega) (List.getElem?_eq_getElem hk)).2 j d3 h1.2).1 h4
    have := (at' k J).2 ⟨h1, rfl, d3, hR⟩
    refine ⟨_, (rs _).2 ⟨⟨k, _, List.getElem?_eq_getElem hk, by simp only [rectTwo, Option.mem_def] at hJ ⊢; rw [hJ]; rfl⟩, ?_⟩, this⟩
    exact ⟨this.1.1.trans_lt this.1.2, this.2.1.trans_lt this.2.2⟩

/-- **The changed leg.** -/
theorem leg_edit (hM : MaskGood PM) (hq : q.Good) (ht : q.Takes t) (hr : Rim q t ps) (h0 : 0 < ps.size) (hn : ps.size ≤ q.n) {κ : ℕ} (hκ : PM.unit q.n 0 ≤ κ) (h : Turns up z Z Z')
    (hZ : q.Holds Z) (hZ' : q.Holds Z') {os : List (Option Band × Option Jump)} (ho : Heard q t ps (top' up Z Z') z os) : let D := legEdit q.n t ps os
    LegTick q t κ up Z Z' ps D.val ∧ D.cost ≤ (PM.unit q.n 0 + 2) * (ps.size + 1) := by
  have _ := hq
  have hW := (top_holds (up := up) hZ hZ').sorted
  have t1 := ht.low; have t2 := ht.top; have t3 := ht.right; have t4 := ht.left; have t5 := ht.mark; have t6 := ht.site
  have SA := stepA hr h hZ hZ'
  have SB := stepB hr h hZ hZ'
  have bA : Box (maskA q t ps (top' up Z Z') z) := by cases up <;> exact SA.box
  have bB : Box (maskB q t ps (top' up Z Z') z) := by cases up <;> exact SB.box
  have cA := one_cover hW ho
  have cB := two_cover hW ho
  obtain ⟨a1, a2, a3⟩ := rects_spec (rectOne t ps) os 0
  obtain ⟨b1, b2, b3⟩ := rects_spec (rectTwo t ps) os 0
  rw [ho.1] at a2 a3 b2 b3
  have gA : ∀ r ∈ (rects (fun k o => return rectOne t ps k o) 0 os).val, r.In t.l t.h 0 ((ps.size : ℤ) - 1) := fun r hr' => by
    obtain ⟨⟨k, ⟨b, J⟩, hk, e⟩, -⟩ := (a1 r).1 hr'
    have hk := (List.getElem?_eq_some_iff.1 hk).1
    rw [ho.1] at hk
    cases b with
    | none => cases e
    | some b => cases e; exact ⟨⟨le_max_left _ _, by simp only; omega⟩, by simp only; omega, by simp only; push_cast; omega⟩
  have gB : ∀ r ∈ (rects (fun k o => return rectTwo t ps k o) 0 os).val, r.In 0 ((ps.size : ℤ) - 1) t.v t.w := fun r hr' => by
    obtain ⟨⟨k, ⟨b, J⟩, hk, e⟩, -⟩ := (b1 r).1 hr'
    have hk := (List.getElem?_eq_some_iff.1 hk).1
    rw [ho.1] at hk
    cases J with
    | none => cases e
    | some J => cases e; exact ⟨⟨by simp only; omega, by simp only; push_cast; omega⟩, by simp only; omega, by simp only; omega⟩
  obtain ⟨m1, m2⟩ := mask_reads hM (by omega) t6 (by omega) (by omega) (by omega) (by omega) gA bA cA hκ
  obtain ⟨m3, m4⟩ := mask_reads hM (n := q.n) (by omega) (by omega) (by omega) (by omega) t5 t2 gB bB cB hκ
  have u : ∀ x ≤ ps.size, PM.unit q.n 0 * (x + 1) ≤ PM.unit q.n 0 * (ps.size + 1) := fun x hx => Nat.mul_le_mul_left _ (by omega)
  have ua := u _ a2
  have ub := u _ b2
  simp only [legEdit, val_bind, cost_bind, a3]
  generalize (rects (fun k o => return rectOne t ps k o) 0 os).val = R at *
  rw [Nat.add_mul]
  cases R with
  | nil =>
    refine ⟨⟨⟨_, m3, SB⟩, rests_of SA (fun _ _ h => h) fun i j hij => ?_⟩, ?_⟩
    · obtain ⟨r, h', -⟩ := (cA i j).2 hij; cases h'
    · simp only [cost_bind, cost_pure, b3]; omega
  | cons r Rs =>
    refine ⟨⟨⟨_, m1, SA⟩, rests_of SB (fun _ _ h => h) fun p j hpj => ?_⟩, by simp only [cost_bind, cost_pure]; omega⟩
    have pos := ((a1 r).1 (by simp)).2
    exact one_side hr hW ((cA r.a r.u).1 ⟨r, by simp, ⟨le_rfl, pos.1⟩, le_rfl, pos.2⟩) hpj

end RangeLIS.BelowHalf.Piece
