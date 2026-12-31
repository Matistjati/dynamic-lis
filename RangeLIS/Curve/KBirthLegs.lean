import RangeLIS.Curve.KBirthFlank

/-!
# D4, the birth of a high cell: the two legs of a layer

**Paper:** `lem:high-step`.

"Use one paper 2, static scores, construction on the actual span at birth in each orientation."

* `leg_two`: the second leg, in the orientation of the cell: names `0 … r-1`.
* `leg_one`: the first leg, in the turned grid: names `-(r-1) … 0`, points and vertices in the opposite order.
* `read_two`, `read_one`: the scores of the two places are those of the span.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point score)
open RangeLIS.PaperText.Below (bits turnPt turnV mem_turn turnPt_turnPt ch_turn)
open RangeLIS.Curve.Low (scores ptsAt_not)

variable {A : Maker} {W : Truth} {B : ℕ} {I : Place} {q : Plot} {N : Num} {v : ℕ} {P : List Point}

/-- **The pivots of one layer at the birth**, in the span. -/
structure Picked (W : Truth) (I : Place) (q : Plot) (P : List Point) : Prop where
  some : 0 < P.length
  chain : P.Pairwise fun p r => r.1 < p.1 ∧ p.2 < r.2
  inside : ∀ c ∈ P, c ∈ (home I q).pop W q.D

theorem two_home (hS : Site W I N q v) : placeTwo q.fx q.dom q.D = home I q := by rw [hS.fix]; rfl

theorem home_ok (hS : Site W I N q v) : (home I q).Ok W := by
  have h1 := hS.place; have h2 := hS.dates; have h3 := hS.box
  have s := h1.slab; have l := h1.labels
  exact ⟨s, ⟨by show 0 ≤ q.dom.r₁; omega, by show q.dom.r₁ ≤ q.dom.c₂; omega, by show q.dom.c₂ ≤ W.n; omega⟩, h2.2.1.trans h2.2.2⟩

/-- The box of a point of the span. -/
theorem mem_home {t : ℕ} {c : Point} (h : c ∈ (home I q).pop W t) : (I.a < c.1 ∧ c.1 ≤ I.b) ∧ q.dom.r₁ < c.2 ∧ c.2 ≤ q.dom.c₂ := (Finset.mem_filter.1 h).2

theorem leg_two (hS : Site W I N q v) (hP : Picked W I q P) : Leg W (placeTwo q.fx q.dom q.D) 0 ((P.length : ℤ) - 1) P q.pts (legsReadT q.fx.I.a q.fx.I.b q.dom.r₁ q.dom.c₂ q.pts P).val.C := by
  have e := two_home hS
  have some := hP.some
  refine ⟨by rw [e]; exact home_ok hS, by rw [e]; exact hS.list.1, hS.list.2.1, by omega, hP.chain, fun c hc => ?_, rfl⟩
  have := mem_home (hP.inside c hc)
  rw [e]
  show (I.a ≤ c.1 ∧ c.1 ≤ I.b) ∧ q.dom.r₁ ≤ c.2 ∧ c.2 ≤ q.dom.c₂
  omega

/-- The points and vertices of the turned grid. -/
def backP (W : Truth) (Z : List Point) : List Point := Z.reverse.map (turnPt W.X W.n)
def backV (W : Truth) (P : List Point) : List Point := P.reverse.map (turnV W.X W.n)

theorem one_ok (hS : Site W I N q v) : (placeOne q.fx q.dom q.D).Ok W := by
  have h := home_ok hS
  have s : 0 ≤ I.a ∧ I.a ≤ I.b ∧ I.b ≤ W.X := h.slab
  have l : 0 ≤ q.dom.r₁ ∧ q.dom.r₁ ≤ q.dom.c₂ ∧ q.dom.c₂ ≤ W.n := h.labels
  rw [hS.fix]
  exact ⟨⟨by show 0 ≤ (W.X : ℤ) - I.b; omega, by show (W.X : ℤ) - I.b ≤ W.X - I.a; omega, by show (W.X : ℤ) - I.a ≤ W.X; omega⟩,
    ⟨by show 0 ≤ (W.n : ℤ) - q.dom.c₂; omega, by show (W.n : ℤ) - q.dom.c₂ ≤ W.n - q.dom.r₁; omega, by show (W.n : ℤ) - q.dom.r₁ ≤ W.n; omega⟩, h.birth⟩

theorem one_mem (hS : Site W I N q v) (t : ℕ) (c : Point) : turnPt W.X W.n c ∈ (placeOne q.fx q.dom q.D).pop W t ↔ c ∈ (home I q).pop W t := by
  rw [hS.fix, Place.pop, Place.pop, Finset.mem_filter, Finset.mem_filter]
  show turnPt W.X W.n c ∈ PaperText.Below.ptsAt W.X W.n W.P W.es (!I.g) t ∧ ((W.X : ℤ) - I.b < W.X + 1 - c.1 ∧ (W.X : ℤ) + 1 - c.1 ≤ W.X - I.a) ∧ (W.n : ℤ) - q.dom.c₂ < W.n + 1 - c.2 ∧ (W.n : ℤ) + 1 - c.2 ≤ W.n - q.dom.r₁ ↔
    c ∈ PaperText.Below.ptsAt W.X W.n W.P W.es I.g t ∧ (I.a < c.1 ∧ c.1 ≤ I.b) ∧ q.dom.r₁ < c.2 ∧ c.2 ≤ q.dom.c₂
  rw [ptsAt_not, mem_turn]
  refine and_congr_right fun _ => ?_
  constructor <;> rintro ⟨⟨a, b⟩, c, d⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

theorem leg_one (hS : Site W I N q v) (hP : Picked W I q P) :
    Leg W (placeOne q.fx q.dom q.D) (-((P.length : ℤ) - 1)) 0 (backV W P) (backP W q.pts) (legsReadT q.fx.I.a q.fx.I.b q.dom.r₁ q.dom.c₂ q.pts P).val.A := by
  have some := hP.some
  have ln : (backV W P).length = P.length := by simp [backV]
  have ea : (placeOne q.fx q.dom q.D).a = W.X - I.b ∧ (placeOne q.fx q.dom q.D).b = W.X - I.a ∧ (placeOne q.fx q.dom q.D).d = W.n - q.dom.c₂ ∧ (placeOne q.fx q.dom q.D).e = W.n - q.dom.r₁ := by rw [hS.fix]; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨e1, e2, e3, e4⟩ := ea
  have ei : q.fx.I = I := by rw [hS.fix]
  refine ⟨one_ok hS, fun c => ?_, ?_, ⟨by omega, by rw [ln]; omega⟩, ?_, fun c hc => ?_, ?_⟩
  · unfold backP
    rw [List.mem_map]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact (one_mem hS _ d).2 ((hS.list.1 d).1 (List.mem_reverse.1 hd))
    · intro hc
      refine ⟨turnPt W.X W.n c, List.mem_reverse.2 ((hS.list.1 _).2 ((one_mem hS q.D _).1 ?_)), turnPt_turnPt c⟩
      rw [turnPt_turnPt]; exact hc
  · unfold backP
    refine List.pairwise_map.2 (List.pairwise_reverse.2 (hS.list.2.1.imp fun {a b} h => ?_))
    show (W.X : ℤ) + 1 - b.1 < W.X + 1 - a.1; omega
  · unfold backV
    refine List.pairwise_map.2 (List.pairwise_reverse.2 (hP.chain.imp fun {a b} h => ?_))
    show (W.X : ℤ) - a.1 < W.X - b.1 ∧ (W.n : ℤ) - b.2 < W.n - a.2; omega
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    have := mem_home (hP.inside d (List.mem_reverse.1 hd))
    rw [e1, e2, e3, e4]
    show ((W.X : ℤ) - I.b ≤ W.X - d.1 ∧ (W.X : ℤ) - d.1 ≤ W.X - I.a) ∧ (W.n : ℤ) - q.dom.c₂ ≤ W.n - d.2 ∧ (W.n : ℤ) - d.2 ≤ W.n - q.dom.r₁
    omega
  · have es : side (placeOne q.fx q.dom q.D) = (2 * (q.fx.I.b - q.fx.I.a) + 2 * (q.dom.c₂ - q.dom.r₁) + 2).toNat := by unfold side; rw [e1, e2, e3, e4, ei]; congr 1; ring
    have ep : (backP W q.pts).map (even (placeOne q.fx q.dom q.D)) = q.pts.reverse.map fun c : Point => ((2 * (q.fx.I.b - c.1) + 2, 2 * (q.dom.c₂ - c.2) + 2) : Point) := by
      unfold backP; rw [List.map_map]
      refine List.map_congr_left fun c _ => ?_
      show ((2 * ((W.X : ℤ) + 1 - c.1 - (placeOne q.fx q.dom q.D).a), 2 * ((W.n : ℤ) + 1 - c.2 - (placeOne q.fx q.dom q.D).d)) : Point) = _
      rw [e1, e3, ei]; ext <;> dsimp only <;> ring
    have ev : (backV W P).map (odd (placeOne q.fx q.dom q.D)) = P.reverse.map fun c : Point => ((2 * (q.fx.I.b - c.1) + 1, 2 * (q.dom.c₂ - c.2) + 1) : Point) := by
      unfold backV; rw [List.map_map]
      refine List.map_congr_left fun c _ => ?_
      show ((2 * ((W.X : ℤ) - c.1 - (placeOne q.fx q.dom q.D).a) + 1, 2 * ((W.n : ℤ) - c.2 - (placeOne q.fx q.dom q.D).d) + 1) : Point) = _
      rw [e1, e3, ei]; ext <;> dsimp only <;> ring
    rw [es, ep, ev]
    simp only [legsReadT, val_bind, val_mapL, val_pure, (revT_spec _ _).1, List.append_nil]

/-- The vertices of the first leg. -/
theorem back_pt {p : ℤ} (h1 : 0 ≤ p) (h2 : p ≤ (P.length : ℤ) - 1) : Leg.pt (backV W P) (-((P.length : ℤ) - 1)) (-p) = turnV W.X W.n (Leg.pt P 0 p) := by
  unfold Leg.pt backV
  have k : p.toNat < P.length := by omega
  have k' : (-p - -((P.length : ℤ) - 1)).toNat = P.length - 1 - p.toNat := by omega
  rw [k']
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, sub_zero]
  rw [List.getElem?_reverse (by omega), show P.length - 1 - (P.length - 1 - p.toNat) = p.toNat by omega, List.getElem?_eq_getElem k]
  rfl

/-- **The scores of the second leg** are those of the span. -/
theorem read_two (hS : Site W I N q v) (hW : W.Ok B) {F : Flank A} (hJ : F.J = placeTwo q.fx q.dom q.D) {i x : ℤ} {u : Point} (hu : F.at_ i = u) (h : I.a ≤ u.1 ∧ q.dom.r₁ ≤ u.2) (hx : x ≤ q.dom.c₂) :
    F.kept W F.J.D₀ F.J.b i x = score q.pts u (I.b, x) := by
  unfold Flank.kept scores
  rw [hu, hJ, two_home hS]
  exact (born_score (J := home I q) hW hS.list.2.1 hS.list.1 h ⟨le_rfl, hx⟩).symm

/-- **The scores of the first leg** are those of the span. -/
theorem read_one (hS : Site W I N q v) (hW : W.Ok B) {F : Flank A} (hJ : F.J = placeOne q.fx q.dom q.D) {i x : ℤ} {u : Point} (hu : F.at_ i = turnV W.X W.n u) (h : u.1 ≤ I.b ∧ u.2 ≤ q.dom.c₂) (hx : q.dom.r₁ ≤ x) :
    F.kept W F.J.D₀ F.J.b i (W.n - x) = score q.pts (I.a, x) u := by
  unfold Flank.kept scores
  rw [hu, hJ, hS.fix]
  show ((PaperText.Below.ch (PaperText.Below.ptsAt W.X W.n W.P W.es (!I.g) q.D) (turnV W.X W.n u) (turnV W.X W.n (I.a, x)) : ℕ) : ℤ) = _
  rw [ptsAt_not, ch_turn]
  exact (born_score (J := home I q) (t := q.D) hW hS.list.2.1 hS.list.1 (u := (I.a, x)) (v := u) ⟨le_rfl, hx⟩ h).symm

end RangeLIS.Curve.Ind.Tall
