import RangeLIS.Curve.ERightMarks

/-!
# E3, first change: one layer of a small high cell in the words of E2

**Paper:** `lem:right`, `lem:pick`.

The pivots are `1 … r` in E2 and `0 … r - 1` in B4.  `hOf`: the heights; `firstOf`, `secondOf`: the two legs for the points `Y`.

* `geo_ok`: "existing divider `max X < μ ≤ min Z`" with `μ = min Z`; the heights of a layer rise.
* **`scores_of`**: increasing differences, from paper 2; the lengths are at most any bound `ℓ` of the longest chain of the span.
* **`change_of`**: an event of the triangle is a `Change` of E2, with the lists that `turnsT` makes.
* **`reads_of`**: the readers of a version of B4.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Few

open Steps WaveLIS
open RangeLIS.BelowHalf (band)
open RangeLIS.BelowHalf.Piece (Spot Rim Turns Keep Imported Ups maskA maskB stepA stepB top' top_holds winOf winOf_covers score_band mark_mem sign)
open RangeLIS.BelowHalf.Ord (PMat)
open RangeLIS.BelowHalf.Meet (Mat Boxed)
open RangeLIS.Curve.Little
open RangeLIS.Curve.Rates (Geo Legs Scores Change Marked legA legC)
open DynLIS.CubeOuter (Price)

variable {σs σl : Type} {q : Site} {t : BelowHalf.Term} {l : Lay} {Y Y' : List Point}

/-- The heights of the pivots `1 … r`. -/
def hOf (l : Lay) : ℤ → ℤ := fun k => (l.pt (k - 1)).2

/-- From the start `x` to the pivot `k`. -/
def firstOf (q : Site) (l : Lay) (Y : List Point) : Mat := fun x k => score Y (q.a, x) (l.pt (k - 1))

/-- From the pivot `k` to the terminal `j`. -/
def secondOf (q : Site) (l : Lay) (Y : List Point) : Mat := fun k j => score Y (l.pt (k - 1)) (q.b, j)

/-- **A layer of a high term**: the marks of paper 2, with rising heights, at least one. -/
structure Layer (q : Site) (t : BelowHalf.Term) (l : Lay) : Prop where
  rim : Rim q.spot t l.ps
  up : ∀ p p' : ℤ, 0 ≤ p → p < p' → p' ≤ (l.ps.size : ℤ) - 1 → (l.pt p).2 < (l.pt p').2
  some : 0 < l.ps.size ∧ l.ps.size ≤ q.n

/-- The place of a high term. -/
structure Room (q : Site) (t : BelowHalf.Term) : Prop where
  X : t.l ≤ t.h ∧ t.h < t.v
  Z : t.v ≤ t.w
  wide : t.w - t.l ≤ q.n

theorem geo_ok (hl : Layer q t l) (ht : Room q t) : (geoOf t l).Ok (hOf l) where
  X := ht.X
  Z := ⟨le_rfl, ht.Z⟩
  up k k' h1 h2 h3 := hl.up (k - 1) (k' - 1) (by omega) (by omega) (by change k' ≤ (l.ps.size : ℤ) at h3; omega)

theorem inside (hl : Layer q t l) {k : ℤ} (h1 : 1 ≤ k) (h2 : k ≤ l.ps.size) : (q.a < (l.pt (k - 1)).1 ∧ (l.pt (k - 1)).1 ≤ q.b) ∧ t.l < (l.pt (k - 1)).2 ∧ (l.pt (k - 1)).2 ≤ t.w :=
  hl.rim.inside (k - 1) (by omega) (by omega)

/-! ### The matrices are those of paper 2 -/

theorem okA_iff (hl : Layer q t l) (x k : ℤ) : (legA (geoOf t l) (hOf l) (firstOf q l Y)).ok x k ↔ (q.spot.matA Y t l.ps).ok x (k - 1) := by
  change ((t.l ≤ x ∧ x ≤ t.h) ∧ (1 ≤ k ∧ k ≤ (l.ps.size : ℤ)) ∧ x ≤ (l.pt (k - 1)).2) ↔ ((t.l ≤ x ∧ x ≤ t.h) ∧ 0 ≤ k - 1 ∧ k - 1 ≤ (l.ps.size : ℤ) - 1) ∧ (q.a ≤ (l.pt (k - 1)).1 ∧ x ≤ (l.pt (k - 1)).2)
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨⟨a, by omega, by omega⟩, (inside hl b.1 b.2).1.1.le, c⟩
  · rintro ⟨⟨a, b, b'⟩, -, c⟩; exact ⟨a, ⟨by omega, by omega⟩, c⟩

theorem okC_iff (hl : Layer q t l) (k j : ℤ) : (legC (geoOf t l) (hOf l) (secondOf q l Y)).ok k j ↔ (q.spot.matB Y t l.ps).ok (k - 1) j := by
  change ((1 ≤ k ∧ k ≤ (l.ps.size : ℤ)) ∧ (t.v ≤ j ∧ j ≤ t.w) ∧ (l.pt (k - 1)).2 ≤ j) ↔ ((0 ≤ k - 1 ∧ k - 1 ≤ (l.ps.size : ℤ) - 1) ∧ t.v ≤ j ∧ j ≤ t.w) ∧ ((l.pt (k - 1)).1 ≤ q.b ∧ (l.pt (k - 1)).2 ≤ j)
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨⟨⟨by omega, by omega⟩, b⟩, (inside hl a.1 a.2).1.2, c⟩
  · rintro ⟨⟨a, b⟩, -, c⟩; exact ⟨⟨by omega, by omega⟩, b, c⟩

theorem incA (hl : Layer q t l) (hY : Sorted Y) : (legA (geoOf t l) (hOf l) (firstOf q l Y)).Inc := fun i s j k h1 h2 a b => by
  have G := RangeLIS.BelowHalf.Ord.gridMat_inc (I := fun i => t.l ≤ i ∧ i ≤ t.h) (J := fun p => 0 ≤ p ∧ p ≤ (l.ps.size : ℤ) - 1) (s := fun i => (q.a, i)) (t := l.pt) hY (RangeLIS.BelowHalf.Ord.column_nw _ _) hl.rim.marks.nw
  rw [okA_iff hl] at a b ⊢
  rw [okA_iff hl]
  exact G h1 (show j - 1 ≤ k - 1 by omega) a b

theorem incC (hl : Layer q t l) (hY : Sorted Y) : (legC (geoOf t l) (hOf l) (secondOf q l Y)).Inc := fun i s j k h1 h2 a b => by
  have G := RangeLIS.BelowHalf.Ord.gridMat_inc (I := fun p => 0 ≤ p ∧ p ≤ (l.ps.size : ℤ) - 1) (J := fun j => t.v ≤ j ∧ j ≤ t.w) (s := l.pt) (t := fun j => (q.b, j)) hY hl.rim.marks.nw (RangeLIS.BelowHalf.Ord.column_nw _ _)
  rw [okC_iff hl] at a b ⊢
  rw [okC_iff hl]
  exact G (show i - 1 ≤ s - 1 by omega) h2 a b

/-- A score between two vertices of the span is at most its longest chain. -/
theorem score_lis {p r : Point} (h1 : t.l ≤ p.2) (h2 : r.2 ≤ t.w) : 0 ≤ score Y p r ∧ score Y p r ≤ DynLIS.lis ((band Y t.l t.w).map Prod.snd) := by
  rw [← score_band (Z := Y) h1 h2]
  refine ⟨Int.natCast_nonneg _, ?_⟩
  unfold score
  exact_mod_cast DynLIS.lis_mono (List.filter_sublist.map _)

/-- **The scores of a layer at a date.** -/
theorem scores_of (hl : Layer q t l) (ht : Room q t) (hY : Sorted Y) {ℓ : ℕ} (hℓ : DynLIS.lis ((band Y t.l t.w).map Prod.snd) ≤ ℓ) : Scores (geoOf t l) (hOf l) (firstOf q l Y) (secondOf q l Y) ℓ where
  incA := incA hl hY
  incC := incC hl hY
  lenA x k h := by
    have i := inside hl h.2.1.1 h.2.1.2
    have := score_lis (Y := Y) (p := (q.a, x)) (r := l.pt (k - 1)) h.1.1 i.2.2
    exact ⟨this.1, this.2.trans (by exact_mod_cast hℓ)⟩
  lenC k j h := by
    have i := inside hl h.1.1 h.1.2
    have := score_lis (Y := Y) (p := l.pt (k - 1)) (r := (q.b, j)) i.2.1.le h.2.1.2
    exact ⟨this.1, this.2.trans (by exact_mod_cast hℓ)⟩

/-! ### One event -/

/-- **What `turnsT` hears of an event** from `Y` to `Y'`: the lists of the version after it. -/
structure Turned (q : Site) (t : BelowHalf.Term) (l : Lay) (up : Bool) (z : Point) (Y Y' : List Point) (VA VC : List Shift) : Prop where
  turn : Turns up z Y Y'
  one : Told l.ps.size VA fun p x => maskA q.spot t l.ps (top' up Y Y') z x p
  two : Told l.ps.size VC fun p j => maskB q.spot t l.ps (top' up Y Y') z p j

/-- The mask of an event, in either direction. -/
theorem ups_step {M M' : PMat} {A : ℤ → ℤ → Prop} {up : Bool} (hok : ∀ x j, M'.ok x j ↔ M.ok x j) (h : if up then Ups M M' A else Ups M' M A) : (∀ x j, A x j → M.ok x j) ∧ RangeLIS.BelowHalf.Ord.Box A ∧
    ∀ x j, M.ok x j → (A x j → M'.val x j = M.val x j + sign up) ∧ (¬ A x j → M'.val x j = M.val x j) := by
  cases up with
  | true => exact ⟨h.ok, h.box, fun x j o => ⟨h.gain x j, h.same x j o⟩⟩
  | false =>
    have h : Ups M' M A := h
    refine ⟨fun x j a => (hok x j).1 (h.ok x j a), h.box, fun x j o => ⟨fun a => ?_, fun a => (h.same x j ((hok x j).2 o) a).symm⟩⟩
    have := h.gain x j a
    change _ = M.val x j + -1
    omega

/-- **An event.** -/
theorem change_of (hl : Layer q t l) {up : Bool} {z : Point} {VA VC : List Shift} (h : Turned q t l up z Y Y' VA VC) (hY : q.spot.Holds Y) (hY' : q.spot.Holds Y') :
    Change (geoOf t l) (hOf l) (firstOf q l Y) (secondOf q l Y) (firstOf q l Y') (secondOf q l Y') (spreadT l.ps.size 0 VA).val (spreadT l.ps.size 0 VC).val := by
  obtain ⟨a1, -, a3⟩ := h.one.marked
  obtain ⟨c1, -, c3⟩ := h.two.marked
  have SA := stepA hl.rim h.turn hY hY'
  have SB := stepB hl.rim h.turn hY hY'
  obtain ⟨A1, A2, A3⟩ := ups_step (M := q.spot.matA Y t l.ps) (M' := q.spot.matA Y' t l.ps) (fun x j => Iff.rfl) SA
  obtain ⟨C1, C2, C3⟩ := ups_step (M := q.spot.matB Y t l.ps) (M' := q.spot.matB Y' t l.ps) (fun x j => Iff.rfl) SB
  refine ⟨⟨a1, c1⟩, fun x k k1 k2 m => (okA_iff hl x k).2 (A1 _ _ ((a3 k x k1 k2).1 m)), fun k j k1 k2 m => (okC_iff hl k j).2 (C1 _ _ ((c3 k j k1 k2).1 m)), ?_, ?_, sign up, sign up, fun x k o => ?_, fun k j o => ?_⟩
  · rintro s s' k k' x y ⟨⟨u1, u2⟩, u3⟩ ⟨⟨v1, v2⟩, v3⟩ h1 h2 h3 h4
    have r : 1 ≤ y ∧ y ≤ (l.ps.size : ℤ) := ⟨by omega, h4.trans v2⟩
    exact ⟨r, (a3 y x r.1 r.2).2 (A2 ((a3 k s u1 u2).1 u3) ((a3 k' s' v1 v2).1 v3) h1 h2 (by omega) (by omega))⟩
  · rintro s s' k k' x y ⟨⟨u1, u2⟩, u3⟩ ⟨⟨v1, v2⟩, v3⟩ h1 h2 h3 h4
    have r : 1 ≤ x ∧ x ≤ (l.ps.size : ℤ) := ⟨by omega, h2.trans v2⟩
    exact ⟨r, (c3 x y r.1 r.2).2 (C2 ((c3 s k u1 u2).1 u3) ((c3 s' k' v1 v2).1 v3) (by omega) (by omega) h3 h4)⟩
  · have := A3 x (k - 1) ((okA_iff hl x k).1 o)
    rw [a3 k x o.2.1.1 o.2.1.2]; exact this
  · have := C3 (k - 1) j ((okC_iff hl k j).1 o)
    rw [c3 k j o.1.1 o.1.2]; exact this

/-! ### The readers -/

theorem reads_of {K : Kit σs σl} {V : Keep σs σl} {PL PS : Price} (hK : Imported K V PL PS) (hq : 1 ≤ q.S) (hl : Layer q t l) (ht : Room q t) {st : σl} {k a : ℕ}
    (h : V.legs q.spot st (winOf t k) (band Y t.l t.w) l.ps.toList a) : (legsOf K q l st).Reads (geoOf t l) (hOf l) (firstOf q l Y) (secondOf q l Y) (PL.unit q.n 0 + 1) := by
  have R := (hK.legs q.spot hq).1 _ _ _ _ _ h
  have X := ht.X
  refine ⟨fun k h1 h2 => ⟨rfl, by simp [legsOf, Lay.htT]⟩, fun x k o => ?_, fun k j o => ?_⟩
  · obtain ⟨⟨o1, o2⟩, ⟨o3, o4⟩, o5⟩ := o
    change t.l ≤ x at o1; change k ≤ (l.ps.size : ℤ) at o4
    have m := (mark_mem (ps := l.ps) (p := k - 1) (by omega) (by omega)).2
    have i := (inside hl o3 o4).2
    have := (R _ _ m).1 x o5 ((winOf_covers t _ _ _).2 ⟨o1, i.2⟩)
    refine ⟨this.1.trans (score_band (p := (q.a, x)) (r := l.pt (k - 1)) o1 i.2), this.2.trans (Nat.le_succ _)⟩
  · obtain ⟨⟨o3, o4⟩, ⟨o1, o2⟩, o5⟩ := o
    change j ≤ t.w at o2; change k ≤ (l.ps.size : ℤ) at o4
    have m := (mark_mem (ps := l.ps) (p := k - 1) (by omega) (by omega)).2
    have i := (inside hl o3 o4).2
    have := (R _ _ m).2 j o5 ((winOf_covers t _ _ _).2 ⟨i.1.le, o2⟩)
    refine ⟨this.1.trans (score_band (p := l.pt (k - 1)) (r := (q.b, j)) i.1.le o2), this.2.trans (Nat.le_succ _)⟩

end RangeLIS.Curve.Few
