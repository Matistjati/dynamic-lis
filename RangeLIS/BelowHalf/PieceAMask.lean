module

public import RangeLIS.BelowHalf.PieceAInv

/-!
# Part 7, the geometry of a small piece: masks of an edit, and the edit of a short index

An edit has a state with the point, `top up Z Z'`, and one without it. In both directions the scores of the first are those of the second, with one more in a mask (`ups_of`, from
part 3). The reports of the imported indices, cut to the orders of the term (`rectOf`), cover exactly this mask (`short_cover`). **`short_edit`**: the edit of a leaf or a low rectangle.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Ord
open DynLIS.CubeOuter (lg Price Grew Band Jump IsBands)
open DynLIS.CubeBlock (Fit)

variable {σs σl : Type} {q : Spot} {K : Inner σs σl} {V : Keep σs σl} {PL PS PM : Price} {Z Z' : List Point} {z : Point} {up : Bool} {t : Term}

/-! ### The state with the point -/

/-- The state with the point. -/
def top' (up : Bool) (Z Z' : List Point) : List Point := if up then Z' else Z

/-- The state without it. -/
def low' (up : Bool) (Z Z' : List Point) : List Point := if up then Z else Z'

theorem edit_low (h : Turns up z Z Z') : low' up Z Z' = (top' up Z Z').erase z ∧ z ∈ top' up Z Z' := by cases up <;> exact ⟨h.2, h.1⟩

theorem top_holds (hZ : q.Holds Z) (hZ' : q.Holds Z') : q.Holds (top' up Z Z') := by cases up <;> assumption

theorem grew_of (h : Turns up z Z Z') (hZ : q.Holds Z) (hZ' : q.Holds Z') (hs : t.Sees z.2) :
    if up then Grew (band Z t.l t.w) (band Z' t.l t.w) z q.x₀ q.x₁ else Grew (band Z' t.l t.w) (band Z t.l t.w) z q.x₀ q.x₁ := by
  cases up with
  | true =>
    obtain ⟨h1, h2⟩ := h
    have := (hZ'.inside z h1).1
    exact ⟨sorted_band hZ'.sorted _ _, mem_band.2 ⟨h1, hs⟩, by rw [h2, band_out hZ'.sorted], this.1, this.2⟩
  | false =>
    obtain ⟨h1, h2⟩ := h
    have := (hZ.inside z h1).1
    exact ⟨sorted_band hZ.sorted _ _, mem_band.2 ⟨h1, hs⟩, by rw [h2, band_out hZ.sorted], this.1, this.2⟩

/-- **An edit is one more in the entries of a mask.** -/
theorem ups_of (h : Turns up z Z Z') (hZ : Sorted (top' up Z Z')) {I J : ℤ → Prop} {s r : ℤ → Point} (hI : Convex I) (hJ : Convex J) (hs : Northwest I s) (hr : Northwest J r) :
    let A := gridMask (top' up Z Z') z I J s r
    if up then Ups (gridMat Z I J s r) (gridMat Z' I J s r) A else Ups (gridMat Z' I J s r) (gridMat Z I J s r) A := by
  have key : ∀ {W W' : List Point}, W' = W.erase z → Sorted W → Ups (gridMat W' I J s r) (gridMat W I J s r) (gridMask W z I J s r) := fun {W W'} e hW => by
    subst e
    have R := gridMat_raised (I := I) (J := J) (s := s) (t := r) hW z
    exact ⟨fun i j a => gridMask_ok hW a, gridMat_box hW z hI hJ hs hr, fun i j a => ((R i j).2 (gridMask_ok hW a)).1 a, fun i j a b => ((R i j).2 a).2 b⟩
  cases up with
  | true => exact key h.2 hZ
  | false => exact key h.2 hZ

/-- Without entries in the mask nothing changes. -/
theorem rests_of {M M' : PMat} {A : ℤ → ℤ → Prop} (h : if up then Ups M M' A else Ups M' M A) (hok : ∀ i j, M.ok i j → M'.ok i j) (h0 : ∀ i j, ¬ A i j) : Rests M M' := fun i j hij => by
  cases up with
  | true => exact h.same i j hij (h0 i j)
  | false => exact (h.same i j (hok i j hij) (h0 i j)).symm

theorem convex_Icc (a b : ℤ) : Convex fun i => a ≤ i ∧ i ≤ b := fun _ _ _ h1 h2 h3 h4 => ⟨h1.1.trans h3, h4.trans h2.2⟩

/-- A mask for all names, from rectangles that cover it. -/
theorem mask_reads (hM : MaskGood PM) {n : ℕ} {R R' L L' : ℤ} {rs : List Rect} {D : ℤ → ℤ → Prop} (h1 : -n ≤ R) (h2 : R ≤ R') (h3 : R' ≤ n) (h4 : -n ≤ L) (h5 : L ≤ L') (h6 : L' ≤ n)
    (hr : ∀ r ∈ rs, r.In R R' L L') (hD : Box D) (hc : ∀ i j, (∃ r ∈ rs, r.Has i j) ↔ D i j) {κ : ℕ} (hκ : PM.unit n 0 ≤ κ) :
    MaskReads n κ (Mask.build n R R' L L' rs).val D ∧ (Mask.build n R R' L L' rs).cost ≤ PM.unit n 0 * (rs.length + 1) := by
  have e : (fun i j => ∃ r ∈ rs, r.Has i j) = D := funext fun i => funext fun j => propext (hc i j)
  obtain ⟨⟨a, b, m1⟩, ⟨a', b', m2⟩, m3⟩ := hM n R R' L L' rs h1 h2 h3 h4 h5 h6 hr (by rw [e]; exact hD)
  have e' : (fun j i => ∃ r ∈ rs, r.Has i j) = fun j i => D i j := funext fun j => funext fun i => propext (hc i j)
  rw [e] at m1; rw [e'] at m2
  exact ⟨⟨⟨_, _, a, b, m1.mono hκ⟩, _, _, a', b', m2.mono hκ⟩, m3⟩

/-! ### Short indices -/

/-- The mask of a term. -/
def maskS (q : Spot) (t : Term) (W : List Point) (z : Point) : ℤ → ℤ → Prop :=
  gridMask W z (fun i => t.l ≤ i ∧ i ≤ t.h) (fun j => t.v ≤ j ∧ j ≤ t.w) (fun i => (q.x₀, i)) fun j => (q.x₁, j)

theorem changed_iff {W : List Point} (hW : Sorted W) (z p r : Point) : WaveLIS.Changed W z p r ↔ score W p r ≠ score (W.erase z) p r := by
  have := WaveLIS.score_erase_le hW z p r
  unfold WaveLIS.Changed; omega

theorem band_top (up : Bool) (Z Z' : List Point) (l w : ℤ) : (if up then band Z' l w else band Z l w) = band (top' up Z Z') l w := by cases up <;> rfl

theorem band_low (up : Bool) (Z Z' : List Point) (l w : ℤ) : (if up then band Z l w else band Z' l w) = band (low' up Z Z') l w := by cases up <;> rfl

/-- The reports, cut to the term, are the mask. -/
theorem short_cover (h : Turns up z Z Z') (hZ : q.Holds Z) (hZ' : q.Holds Z') {bs : List Band}
    (hb : IsBands (winOf t 0) (if up then band Z t.l t.w else band Z' t.l t.w) (if up then band Z' t.l t.w else band Z t.l t.w) q.x₀ q.x₁ bs) (i j : ℤ) :
    (∃ r ∈ (rects (fun k b => return rectOf t z.2 k b) 0 bs).val, r.Has i j) ↔ maskS q t (top' up Z Z') z i j := by
  have hW := (top_holds (up := up) hZ hZ').sorted
  obtain ⟨e, -⟩ := edit_low h
  obtain ⟨rs, -, -⟩ := rects_spec (rectOf t z.2) bs 0
  rw [band_top up Z Z', band_low up Z Z'] at hb
  have ch : t.l ≤ i → j ≤ t.w → i ≤ j → (WaveLIS.Changed (top' up Z Z') z (q.x₀, i) (q.x₁, j) ↔ ∃ b ∈ bs, b.Col j ∧ b.Row i) := fun h1 h2 h3 => by
    rw [changed_iff hW, ← hb.1 i j h3 ((winOf_covers t 0 i j).2 ⟨h1, h2⟩), score_band (p := (q.x₀, i)) (r := (q.x₁, j)) h1 h2, score_band (p := (q.x₀, i)) (r := (q.x₁, j)) h1 h2, e]
  have at' : ∀ b : Band, (rectOf t z.2 0 b).elim False (fun r => r.Has i j) ↔ ((t.l ≤ i ∧ i ≤ t.h) ∧ t.v ≤ j ∧ j ≤ t.w) ∧ (i < z.2 ∧ z.2 ≤ j) ∧ b.Col j ∧ b.Row i := fun b => by
    obtain ⟨c0, c1, r0, r1⟩ := b
    generalize z.2 = y
    cases c1 <;> cases r0 <;> simp only [rectOf, Option.elim_some, Rect.Has, Band.Col, Band.Row, Option.getD_some, Option.getD_none, Option.mem_def, reduceCtorEq, false_implies, implies_true,
      Option.some.injEq, forall_eq', true_and, and_true] <;> omega
  constructor
  · rintro ⟨r, hr, hij⟩
    obtain ⟨⟨k, b, hk, hb'⟩, -⟩ := (rs r).1 hr
    have := (at' b).1 (by change (rectOf t z.2 (0 + k) b).elim _ _; rw [hb']; exact hij)
    exact ⟨this.1, (ch this.1.1.1 this.1.2.2 (by omega)).2 ⟨b, List.mem_of_getElem? hk, this.2.2⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨d1, d2⟩ := WaveLIS.changed_dom hW h2
    have d3 : i < z.2 := d1.2
    have d4 : z.2 ≤ j := d2.2
    obtain ⟨b, hb', hc⟩ := (ch h1.1.1 h1.2.2 (by omega)).1 h2
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hb'
    have := (at' b).2 ⟨h1, ⟨d3, d4⟩, hc⟩
    refine ⟨_, (rs _).2 ⟨⟨k, b, hk, rfl⟩, ?_⟩, this⟩
    exact ⟨this.1.1.trans_lt this.1.2, this.2.1.trans_lt this.2.2⟩

theorem step_of (ht : q.Takes t) (h : Turns up z Z Z') (hZ : q.Holds Z) (hZ' : q.Holds Z') :
    if up then Ups (q.matS Z t) (q.matS Z' t) (maskS q t (top' up Z Z') z) else Ups (q.matS Z' t) (q.matS Z t) (maskS q t (top' up Z Z') z) :=
  have _ := ht
  ups_of h (top_holds hZ hZ').sorted (convex_Icc _ _) (convex_Icc _ _) (column_nw _ _) (column_nw _ _)

/-- **An edit of a leaf or a low rectangle.** -/
theorem short_edit (H : Imported K V PL PS) (hM : MaskGood PM) (hq : q.Good) (ht : q.Takes t) {κ : ℕ} (hκ : PM.unit q.n 0 ≤ κ) (h : Turns up z Z Z') (hZ : q.Holds Z) (hZ' : q.Holds Z')
    (hs : t.Sees z.2) {m age : ℕ} (hage : age < q.T) {T : Sel.Tree} {s : σs} (ho : Own V q t m (band Z t.l t.w) age (.short T) (.short s)) : let r := editTerm K q t z up (.short T) (.short s)
    Own V q t m (band Z' t.l t.w) (age + 1) (.short T) r.val.1 ∧ TermTick q t κ up Z Z' (.short T) r.val.2 ∧
      r.cost ≤ (PS.unit q.n 0 + 1 + PM.unit q.n 0) * (PS.unit q.n 0 * q.T + 1) := by
  obtain ⟨a, a1, a2⟩ := ho
  have hz := ((top_holds (up := up) hZ hZ').inside z (edit_low h).2).2
  have hh := hq.heights
  obtain ⟨-, b2, b3, b4, b5⟩ := (H.shorts q hq.scale.1).2.2 s (winOf t 0) _ a _ z up a2 (by omega) ((winOf_holds t 0 _).2 hs) ⟨by omega, by omega⟩ (grew_of h hZ hZ' hs)
  have cov := short_cover h hZ hZ' b3
  obtain ⟨r1, r2, r3⟩ := rects_spec (rectOf t z.2) ((K.shorts q).event s z up).val.2.2 0
  have S := step_of ht h hZ hZ'
  have box : Box (maskS q t (top' up Z Z') z) := by cases up <;> exact S.box
  have t1 := ht.low; have t2 := ht.top; have t3 := ht.right; have t4 := ht.left; have t5 := ht.mark; have t6 := ht.site
  obtain ⟨m1, m2⟩ := mask_reads hM (n := q.n) (R := t.l) (R' := t.h) (L := t.v) (L' := t.w) (rs := (rects (fun k b => return rectOf t z.2 k b) 0 ((K.shorts q).event s z up).val.2.2).val) (by omega) t6 (by omega)
    (by omega) t5 t2 (fun r hr => by
      obtain ⟨⟨k, b, -, e⟩, -⟩ := (r1 r).1 hr
      cases e
      exact ⟨⟨le_max_left _ _, by simp only; omega⟩, by simp only; omega, by simp only; omega⟩) box cov hκ
  simp only [editTerm, val_bind, val_pure, cost_bind, cost_pure]
  refine ⟨⟨a + 1, by omega, b2⟩, ⟨⟨_, S⟩, _, m1, S⟩, ?_⟩
  have u1 : PM.unit q.n 0 * ((rects (fun k b => return rectOf t z.2 k b) 0 ((K.shorts q).event s z up).val.2.2).val.length + 1) ≤ PM.unit q.n 0 * (PS.unit q.n 0 * q.T + 1) := Nat.mul_le_mul_left _ (by omega)
  have u2 : PS.unit q.n 0 * q.T ≤ PS.unit q.n 0 * (PS.unit q.n 0 * q.T + 1) := by
    rcases Nat.eq_zero_or_pos (PS.unit q.n 0) with h0 | h0
    · rw [h0]; simp
    · exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ h0).trans (Nat.le_succ _))
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

end RangeLIS.BelowHalf.Piece
