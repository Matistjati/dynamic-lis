import RangeLIS.Short.CrossChair
import RangeLIS.Short.ClaimsCross

/-!
# Short proof: what a crossing unit gives to its parts

**Paper:** `sec:sizes`: "both with the slab of the group and the heights `[x₁,z₂]` of the rectangle"; "one in the turned grid for the first legs".

| part | given |
|---|---|
| low rectangle | `lowG` |
| second legs of a layer: the pivots are the sources | `sndG` |
| first legs: the turned slab, the pivots in reversed order | `fstG` |

`low_fits`, `snd_fits`, `fst_fits`: all of these are right at the birth of the unit (`Given.Fits`).
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.PaperText.Below (Ev turnPt)
open RangeLIS.BelowHalf.Sel (Marks)
open RangeLIS.Curve (revT)
open RangeLIS.Curve.Low (turnPtsT)
open RangeLIS.Curve.Ind (Truth Place Seed)
open Pass (Term)

variable {W : Truth} {r : Life} {E : Env} {t : Term} {ps : List PaperText.Below.Pt}

/-- The slab of the unit and the heights of a rectangle. -/
def boxPlace (I : Place) (t : Term) : Place := ⟨I.g, I.a, I.b, t.X₀, t.C₁, I.D₀⟩

def lowG (G : Given) (t : Term) : Given := ⟨G.N, G.sd, boxPlace G.I t, G.Z.filter fun q => decide (t.X₀ < q.2 ∧ q.2 ≤ t.C₁), [], 0, G.x, t.C₀⟩
def sndG (G : Given) (t : Term) (ps : List PaperText.Below.Pt) : Given := { lowG G t with src := ps, i₀ := 1 }
def fstG (G : Given) (t : Term) (ps : List PaperText.Below.Pt) : Given :=
  { lowG G t with
    I := ⟨!G.I.g, G.sd.X - G.I.b, G.sd.X - G.I.a, G.sd.n - t.C₁, G.sd.n - t.X₀, G.I.D₀⟩
    Z := ((lowG G t).Z.map (turnPt G.sd.X G.sd.n)).reverse
    src := ps.reverse.map fun p => ((G.sd.X : ℤ) - p.1, (G.sd.n : ℤ) - p.2)
    i₀ := 1 }

theorem cellGivenT_val (G : Given) (t : Term) : (cellGivenT G t).val = lowG G t := rfl

/-- A part at its birth. -/
def newChair (B : SMaker) (G : Given) : Chair B := ⟨G, (B.birth G).val, 0⟩

theorem layerT_val (B : SMaker) (G : Given) (t : Term) (ps : List PaperText.Below.Pt) : (layerT B (lowG G t) ps).val = ⟨ps.toArray, newChair B (fstG G t ps), newChair B (sndG G t ps)⟩ := by
  unfold layerT fstG sndG newChair chairT
  simp only [val_bind, val_pure, val_mapL, (Curve.revT_spec _ _).1, (Curve.Low.turnPts_spec _ _ _ _).1, List.append_nil]
  rfl

/-! ### Pivots as sources -/

theorem bare_get {i : ℕ} (h : i < ps.length) : (bare ps).mk' (i + 1 : ℤ) = ps[i] := by
  have h3 : ((i : ℤ) + 1 - 1).toNat < ps.toArray.size := by rw [List.size_toArray]; omega
  show ps.toArray.getD ((i : ℤ) + 1 - 1).toNat (0, 0) = ps[i]
  unfold Array.getD
  rw [dif_pos h3]
  simp

/-- The pivots of one layer, in the words of `Life.Right.srcs`. -/
theorem pivots_srcs {a b : ℤ} (m : Marks a b 1 (bare ps).W (bare ps).mk') (up : ps.Pairwise fun p q => p.2 < q.2) :
    (∀ p ∈ ps, a ≤ p.1 ∧ p.1 ≤ b) ∧ ps.Pairwise fun p q => p.2 < q.2 ∧ q.1 ≤ p.1 := by
  have w : (bare ps).W = (ps.length : ℤ) := by show (ps.toArray.size : ℤ) = _; rw [List.size_toArray]
  constructor
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    have := m.col (i + 1) (by omega) (by rw [w]; omega)
    rwa [bare_get hi] at this
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have h1 := List.pairwise_iff_getElem.1 up i j hi hj hij
    have h2 := m.nw (i + 1) (j + 1) ⟨by omega, by rw [w]; omega⟩ ⟨by omega, by rw [w]; omega⟩ (by omega)
    rw [bare_get hi, bare_get hj] at h2
    exact ⟨h1, h2.1⟩

/-! ### Right at the birth -/

/-- What is used of a rectangle. -/
structure InUnitBox (r : Life) (t : Term) : Prop where
  lo : r.G.I.d ≤ t.X₀
  x : t.X₀ ≤ t.X₁
  mid : t.X₁ < t.C₀
  c : t.C₀ ≤ t.C₁
  hi : t.C₁ ≤ r.G.I.e

theorem Cell.Ok.inBox {c : Cell} {ω : ℕ} (h : c.Ok W r ω) : InUnitBox r c.box := by
  obtain ⟨⟨a1, a2, a3⟩, a4, a5, a6⟩ := h.box
  exact ⟨a1, a2, by omega, a5, a6⟩

theorem box_place (h : r.G.I.Ok W) (b : InUnitBox r t) : (boxPlace r.G.I t).Ok W := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  have := h.labels
  exact ⟨h.slab, ⟨by show 0 ≤ t.X₀; omega, by show t.X₀ ≤ t.C₁; omega, by show t.C₁ ≤ _; omega⟩, h.birth⟩

theorem box_list (h : r.Ok W E) (b : InUnitBox r t) : (lowG r.G t).Z = ptsOf W (boxPlace r.G.I t) r.G.I.D₀ := by
  show r.G.Z.filter _ = _
  rw [h.right.list]; exact Clock.pts_sub h.truth b.lo b.hi _

theorem low_fits (h : r.Ok W E) (b : InUnitBox r t) : (lowG r.G t).Fits W r.G.I.D₀ r.G where
  nums := rfl
  seed := h.right.seed
  born := rfl
  place := box_place h.right.place b
  list := box_list h b
  srcs := ⟨fun v hv => absurd hv List.not_mem_nil, List.Pairwise.nil⟩
  few := Nat.zero_le _
  sub v hv := by
    unfold toward at hv
    have e : (lowG r.G t).I.g = r.G.I.g := rfl
    simp only [e, ite_true] at hv
    split_ifs at hv with c
    · obtain ⟨c1, c2, c3, c4⟩ := c
      exact ⟨c1, c2, lt_of_le_of_lt b.lo c3, le_trans c4 b.hi⟩
    · cases hv

theorem snd_fits (h : r.Ok W E) (b : InUnitBox r t) (few : 2 * r.G.N.g * ps.length ≤ r.G.N.S) (m : Marks r.G.I.a r.G.I.b 1 (bare ps).W (bare ps).mk') (up : ps.Pairwise fun p q => p.2 < q.2)
    (inside : ∀ p ∈ ps, t.X₀ < p.2 ∧ p.2 ≤ t.C₁) : (sndG r.G t ps).Fits W r.G.I.D₀ r.G :=
  { low_fits h b with
    srcs := by
      obtain ⟨p1, p2⟩ := pivots_srcs m up
      exact ⟨fun v hv => ⟨p1 v hv, (inside v hv).1.le, (inside v hv).2⟩, p2⟩
    few := few }

theorem fst_place (h : r.Ok W E) : (fstG r.G t ps).I = (boxPlace r.G.I t).turn W := by
  unfold fstG Place.turn boxPlace; rw [h.right.seed]; rfl

/-- The points of the turned place, in the order of their slots there. -/
theorem turned_list {b : ℕ} (hW : W.Ok b) (J : Place) (D : ℕ) : ((ptsOf W J D).map (turnPt W.X W.n)).reverse = ptsOf W (J.turn W) D := by
  refine Clock.rise_eq ?_ (Clock.pts_rise hW) fun c => ?_
  · rw [List.pairwise_reverse, List.pairwise_map]
    refine (Clock.pts_rise hW).imp fun {p q} hpq => ?_
    show (W.X : ℤ) + 1 - q.1 < W.X + 1 - p.1
    omega
  · rw [List.mem_reverse, List.mem_map, Clock.mem_pts, mem_turned]
    constructor
    · rintro ⟨c', hc, rfl⟩
      exact PaperText.Below.mem_turn.2 (Clock.mem_pts.1 hc)
    · intro hc
      exact ⟨turnPt W.X W.n c, Clock.mem_pts.2 (PaperText.Below.mem_turn.1 (by rwa [PaperText.Below.turnPt_turnPt])), PaperText.Below.turnPt_turnPt c⟩

theorem fst_fits (h : r.Ok W E) (b : InUnitBox r t) (few : 2 * r.G.N.g * ps.length ≤ r.G.N.S) (m : Marks r.G.I.a r.G.I.b 1 (bare ps).W (bare ps).mk') (up : ps.Pairwise fun p q => p.2 < q.2)
    (inside : ∀ p ∈ ps, t.X₀ < p.2 ∧ p.2 ≤ t.C₁) : (fstG r.G t ps).Fits W r.G.I.D₀ r.G where
  nums := rfl
  seed := h.right.seed
  born := rfl
  place := by
    rw [fst_place h]
    have p := box_place h.right.place b
    have p1 := p.slab; have p2 := p.labels
    exact ⟨⟨by show 0 ≤ (W.X : ℤ) - _; omega, by show (W.X : ℤ) - _ ≤ W.X - _; omega, by show (W.X : ℤ) - _ ≤ W.X; omega⟩,
      ⟨by show 0 ≤ (W.n : ℤ) - _; omega, by show (W.n : ℤ) - _ ≤ W.n - _; omega, by show (W.n : ℤ) - _ ≤ W.n; omega⟩, p.birth⟩
  list := by
    rw [fst_place h, ← turned_list h.truth, ← box_list h b]
    show ((lowG r.G t).Z.map (turnPt r.G.sd.X r.G.sd.n)).reverse = _
    rw [h.right.seed]; rfl
  srcs := by
    obtain ⟨p1, p2⟩ := pivots_srcs m up
    constructor
    · intro v hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
      rw [List.mem_reverse] at hp
      have q1 := p1 p hp; have q2 := inside p hp
      unfold fstG
      dsimp only
      omega
    · show (ps.reverse.map _).Pairwise _
      rw [List.pairwise_map, List.pairwise_reverse]
      exact p2.imp fun {p q} hpq => by dsimp only; omega
  few := by show 2 * r.G.N.g * (ps.reverse.map _).length ≤ _; rw [List.length_map, List.length_reverse]; exact few
  sub v hv := by
    unfold toward at hv
    have e : ¬ (fstG r.G t ps).I.g = r.G.I.g := by show ¬ (!r.G.I.g) = r.G.I.g; cases r.G.I.g <;> decide
    simp only [e, ite_false] at hv
    split_ifs at hv with c
    · obtain ⟨c1, c2, c3, c4⟩ := c
      have sd := h.right.seed
      have X : (r.G.sd.X : ℤ) = W.X := by rw [sd]; rfl
      have n : (r.G.sd.n : ℤ) = W.n := by rw [sd]; rfl
      have c1 : (r.G.sd.X : ℤ) - r.G.I.b < W.X + 1 - v.c.1 := c1
      have c2 : (W.X : ℤ) + 1 - v.c.1 ≤ r.G.sd.X - r.G.I.a := c2
      have c3 : (r.G.sd.n : ℤ) - t.C₁ < W.n + 1 - v.c.2 := c3
      have c4 : (W.n : ℤ) + 1 - v.c.2 ≤ r.G.sd.n - t.X₀ := c4
      have := b.lo; have := b.hi
      exact ⟨by omega, by omega, by omega, by omega⟩
    · cases hv

end RangeLIS.Short
