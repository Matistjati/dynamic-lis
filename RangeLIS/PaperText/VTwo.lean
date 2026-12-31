import RangeLIS.PaperText.VRow
import RangeLIS.PaperText.LPair

/-!
# The two routes of a layer, for the division of `VTree.lean`

Text: a section of an earlier version of the text.  "The second legs are the profiles at `X` of a route with the range `[x_1,z_2]`, with the pivots as sources and with the division of `lem:tiling`. For the first legs we take the same route in the turned grid. Its range is `[n-z_2,n-x_1]`."  "The two routes have divisions of their own."
`pairV` builds both, `twoEvV` is one event; it also returns the intervals of change that `Route` finds, for the selector.
`pairV_birth`: `Õ(m + (k + r) S)`; `pairV_event`: `Õ(S)` with the account; `pairV_read`: both profiles of each pivot are right and are read in `Õ(1)`.
-/

namespace RangeLIS.PaperText.Below.All
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Start back back_spec turnS turnS_spec)
open RangeLIS.BelowHalf.Piece (PieceInv PieceGood PieceOps)
open DynLIS.CubeOuter (lg Price)

section programs
variable {ρ γ τ ν σ : Type}

/-- Both routes, from the pivots `vs` ("listed by increasing heights") and the points `Z` of the rectangle (by slots).  `Y` is the last height of the grid. -/
def pairV (K : Kit ρ γ τ ν) (W : Start σ ρ) (f k S : ℕ) (Y lo hi X : ℤ) (vs : List Pt) (Z : List Pt) : Steps (TPair ρ γ ν) := do
  let r ← sideV K W f k S lo hi X vs Z
  let us ← mapL (turnV X Y) vs
  let us ← back us []
  let Z' ← turnS X Y Z
  let b ← sideV K W f k S (Y - hi) (Y - lo) X us Z'
  return ⟨r, b⟩

/-- One event in both routes, with the intervals in which the profiles of the pivots change: for the second legs by increasing heights, for the (turned) first legs by decreasing heights. -/
def twoEvV (K : Kit ρ γ τ ν) (S : ℕ) (Y lo hi X : ℤ) (p : TPair ρ γ ν) (z : Pt) (up : Bool) : Steps (TPair ρ γ ν × List Wave × List Wave) := do
  let f ← eventT K S lo hi p.fwd z up
  let b ← eventT K S (Y - hi) (Y - lo) p.bwd (turnPt X Y z) up
  return (⟨f.1, b.1⟩, f.2.1, b.2.1)

end programs

variable {Q f k S n : ℕ} {χ : Fin Q → ℕ} {lo hi X Y : ℤ} {vs : List Pt} {P : Finset Pt} {es : List Ev} {e : Ev} {φ : ℕ} {Pr : Price} {ι γ τ ν : Type} {O : PieceOps ι γ τ ν} {V : PieceInv ι γ τ ν}

/-- **The turned pivots satisfy all conditions, too**: "The turned pivots are again an antichain". -/
theorem RowV.turned (h : RowV f k S n lo hi X vs) (h1 : hi ≤ Y) (h2 : Y ≤ n) : RowV f k S n (Y - hi) (Y - lo) X (vs.map (turnV X Y)).reverse where
  scale := h.scale
  size := h.size
  width := h.width
  levels := h.levels
  main := h.main
  range := by have := h.range; omega
  few := by rw [List.length_reverse, List.length_map]; exact h.few
  order := by
    rw [List.pairwise_reverse, List.pairwise_map]
    exact h.order.imp fun {p q} h => by change X - p.1 < X - q.1 ∧ Y - q.2 < Y - p.2; omega
  slot p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
    have := h.slot q hq
    change 0 ≤ X - q.1 ∧ X - q.1 ≤ X; omega
  inside p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
    have := h.inside q hq
    change Y - hi ≤ Y - q.2 ∧ Y - q.2 ≤ Y - lo; omega

/-- The state belongs to the two routes of a layer, born at the points `P`, after the events `es`. -/
def TwoAtV (V : PieceInv ι γ τ ν) (Pr : Price) (χ : Fin Q → ℕ) (f k S n : ℕ) (Y lo hi X : ℤ) (vs : List Pt) (P : Finset Pt) (es : List Ev) (p : TPair Twin (VerO ι γ) (NmO ν)) (φ : ℕ) : Prop :=
  ∃ φ₁ φ₂, φ = φ₁ + φ₂ ∧ RowAtV V Pr χ f k S n lo hi X vs P es p.fwd φ₁ ∧ RowAtV V Pr χ f k S n (Y - hi) (Y - lo) X (vs.map (turnV X Y)).reverse (turn X Y P) (es.map (Ev.turn X Y)) p.bwd φ₂

/-- "since the birth of the route all high rectangles of the pieces are good at all dates while they are in use" (`lem:route`), for both routes. -/
def TwoGoodV (χ : Fin Q → ℕ) (f k S : ℕ) (Y lo hi X : ℤ) (vs : List Pt) (P : Finset Pt) (es : List Ev) : Prop :=
  (rowV f k S lo hi X vs).AllGood χ ((rowV f k S lo hi X vs).start P) es ∧
  (rowV f k S (Y - hi) (Y - lo) X (vs.map (turnV X Y)).reverse).AllGood χ ((rowV f k S (Y - hi) (Y - lo) X (vs.map (turnV X Y)).reverse).start (turn X Y P)) (es.map (Ev.turn X Y))

/-- **Birth of both routes**: `Õ(m + (k + r) S)`. -/
theorem pairV_birth (hV : PieceGood O V Pr) (h : RowV f k S n lo hi X vs) (h1 : hi ≤ Y) (h2 : Y ≤ n) (hP : OneEach P) (hs : ∀ c ∈ P, 1 ≤ c.1 ∧ c.1 ≤ X)
    (g : TwoGoodV χ f k S Y lo hi X vs P []) : let Z := pl (P.filter fun c => lo < c.2 ∧ c.2 ≤ hi); let q := pairV (kitO O n S χ) (staticT n) f k S Y lo hi X vs Z
    TwoAtV V Pr χ f k S n Y lo hi X vs P [] q.val 0 ∧ q.cost ≤ 52 * kitPrice Pr n Q * (f + 2) ^ 2 * (Z.length + (k + vs.length + 1) * S) := by
  intro Z q
  have wn := h.width.2.2
  obtain ⟨a1, a2⟩ := rowV_birth hV h hP (fun c hc => by have := hs c hc; omega) g.1
  obtain ⟨b1, b2⟩ := rowV_birth hV (h.turned h1 h2) (turn_one hP) (turn_slots hs wn) g.2
  obtain ⟨r1, r2⟩ := back_spec (vs.map (turnV X Y)) []
  obtain ⟨t1, t2⟩ := turnS_spec X Y Z
  rw [List.append_nil] at r1
  have eZ : BelowHalf.turn X Y Z = (rowV f k S (Y - hi) (Y - lo) X (vs.map (turnV X Y)).reverse).points (turn X Y P) := points_turn hP
  have lZ : (BelowHalf.turn X Y Z).length = Z.length := by unfold BelowHalf.turn; rw [List.length_reverse, List.length_map]
  rw [← eZ] at b1 b2
  rw [lZ, List.length_reverse, List.length_map] at b2
  change RowAtV V Pr χ f k S n lo hi X vs P [] (sideV (kitO O n S χ) (staticT n) f k S lo hi X vs Z).val 0 at a1
  change (sideV (kitO O n S χ) (staticT n) f k S lo hi X vs Z).cost ≤ 25 * kitPrice Pr n Q * (f + 2) ^ 2 * (Z.length + (k + vs.length + 1) * S) at a2
  refine ⟨⟨0, 0, rfl, ?_, ?_⟩, ?_⟩
  · simp only [q, pairV, val_bind, val_pure]; exact a1
  · simp only [q, pairV, val_bind, val_pure, val_mapL, r1, t1]; exact b1
  · simp only [q, pairV, cost_bind, cost_pure, val_mapL, cost_mapL, r1, r2, t1, t2, List.length_map]
    have k1 : 3 ≤ kitPrice Pr n Q := by unfold kitPrice; omega
    have w : k + vs.length + 1 ≤ (k + vs.length + 1) * S := Nat.le_mul_of_pos_right _ h.scale
    set W := Z.length + (k + vs.length + 1) * S with hW
    have F4 : 2 ^ 2 ≤ (f + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have m1 : 24 * W ≤ 2 * kitPrice Pr n Q * (f + 2) ^ 2 * W := Nat.mul_le_mul_right _ (by nlinarith)
    have m2 : 52 * kitPrice Pr n Q * (f + 2) ^ 2 * W = 25 * kitPrice Pr n Q * (f + 2) ^ 2 * W + 25 * kitPrice Pr n Q * (f + 2) ^ 2 * W + 2 * kitPrice Pr n Q * (f + 2) ^ 2 * W := by ring
    omega

/-- What an event in the range says about the two profiles of a pivot: the intervals in which they change by `±1`. -/
structure WaveOk (P P' : Finset Pt) (X Y lo hi : ℤ) (v : Pt) (w u : Wave) : Prop where
  second : ∀ z, v.2 ≤ z → z ≤ hi → (ch P' v (X, z) : ℤ) = ch P v (X, z) + w.at z
  first : ∀ x, lo ≤ x → x ≤ v.2 → (ch P' (0, x) v : ℤ) = ch P (0, x) v + u.at (Y - x)

/-- **One event in the range, in both routes**, with the account: `Õ(S)`, and the intervals of change for each pivot. -/
theorem pairV_event (hV : PieceGood O V Pr) (h : RowV f k S n lo hi X vs) (h1 : hi ≤ Y) (h2 : Y ≤ n) (hP : OneEach P) (hs : ∀ c ∈ P, 1 ≤ c.1 ∧ c.1 ≤ X)
    (ok : OkRun P (es ++ [e])) (g : TwoGoodV χ f k S Y lo hi X vs P (es ++ [e])) (hX : 1 ≤ e.c.1 ∧ e.c.1 ≤ X) (hr : lo < e.c.2 ∧ e.c.2 ≤ hi)
    {p : TPair Twin (VerO ι γ) (NmO ν)} (hp : TwoAtV V Pr χ f k S n Y lo hi X vs P es p φ) : let q := twoEvV (kitO O n S χ) S Y lo hi X p e.c e.ins
    (∃ φ', TwoAtV V Pr χ f k S n Y lo hi X vs P (es ++ [e]) q.val.1 φ' ∧ q.cost + φ' ≤ φ + 2600 * kitPrice Pr n Q * (f + 2) ^ 2 * S) ∧
      ∃ ws : List (Wave × Wave), q.val.2.1 = ws.map Prod.fst ∧ q.val.2.2.reverse = ws.map Prod.snd ∧ List.Forall₂ (fun v w => WaveOk (runEv P es) (runEv P (es ++ [e])) X Y lo hi v w.1 w.2) vs ws := by
  intro q
  have wn := h.width.2.2
  obtain ⟨φ₁, φ₂, rfl, a, b⟩ := hp
  have ok' : OkRun (turn X Y P) (es.map (Ev.turn X Y) ++ [e.turn X Y]) := by have := turn_okRun (X := X) (n := Y) ok; rwa [List.map_append] at this
  have g' := g.2
  rw [List.map_append] at g'
  obtain ⟨⟨ψ₁, a1, a2⟩, a3⟩ := rowV_event hV h hP (fun c hc => by have := hs c hc; omega) ok g.1 hX.2 a hr
  obtain ⟨⟨ψ₂, b1, b2⟩, b3⟩ := rowV_event hV (h.turned h1 h2) (turn_one hP) (turn_slots hs wn) ok' g' (by change X + 1 - e.c.1 ≤ X; omega) b
    (by change Y - hi < Y + 1 - e.c.2 ∧ Y + 1 - e.c.2 ≤ Y - lo; omega)
  refine ⟨⟨ψ₁ + ψ₂, ⟨ψ₁, ψ₂, rfl, ?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [q, twoEvV, val_bind, val_pure]; exact a1
  · rw [List.map_append]; simp only [q, twoEvV, val_bind, val_pure]; exact b1
  · have : q.cost = (eventT (kitO O n S χ) S lo hi p.fwd e.c e.ins).cost + (eventT (kitO O n S χ) S (Y - hi) (Y - lo) p.bwd (e.turn X Y).c (e.turn X Y).ins).cost := by
      simp only [q, twoEvV, cost_bind, cost_pure, Nat.add_zero]; rfl
    rw [this]
    have m : 2600 * kitPrice Pr n Q * (f + 2) ^ 2 * S = 1300 * kitPrice Pr n Q * (f + 2) ^ 2 * S + 1300 * kitPrice Pr n Q * (f + 2) ^ 2 * S := by ring
    omega
  · have e1 : q.val.2.1 = (eventT (kitO O n S χ) S lo hi p.fwd e.c e.ins).val.2.1 := by simp only [q, twoEvV, val_bind, val_pure]
    have e2 : q.val.2.2 = (eventT (kitO O n S χ) S (Y - hi) (Y - lo) p.bwd (e.turn X Y).c (e.turn X Y).ins).val.2.1 := by simp only [q, twoEvV, val_bind, val_pure]; rfl
    rw [e1, e2]
    set A := (eventT (kitO O n S χ) S lo hi p.fwd e.c e.ins).val.2.1
    set B := (eventT (kitO O n S χ) S (Y - hi) (Y - lo) p.bwd (e.turn X Y).c (e.turn X Y).ins).val.2.1
    have b4 := List.forall₂_reverse_iff.2 b3
    rw [List.reverse_reverse, List.forall₂_map_left_iff] at b4
    have l1 := a3.length_eq
    have l2 := b4.length_eq
    refine ⟨A.zip B.reverse, (List.map_fst_zip (by omega)).symm, (List.map_snd_zip (by omega)).symm, List.forall₂_iff_get.2 ⟨by rw [List.length_zip]; omega, fun i i1 i2 => ?_⟩⟩
    have c1 := (List.forall₂_iff_get.1 a3).2 i i1 (by omega)
    have c2 := (List.forall₂_iff_get.1 b4).2 i i1 (by omega)
    simp only [List.get_eq_getElem, List.getElem_zip] at c1 c2 ⊢
    refine ⟨c1, fun x x1 x2 => ?_⟩
    have := c2 (Y - x) (by change Y - (vs[i]).2 ≤ Y - x; omega) (by omega)
    rw [show List.map (Ev.turn X Y) es ++ [e.turn X Y] = (es ++ [e]).map (Ev.turn X Y) by rw [List.map_append]; rfl, ← turn_run, ← turn_run, first_leg_turned, first_leg_turned] at this
    exact this

/-- An event outside of the span changes nothing. -/
theorem pairV_out (hV : PieceGood O V Pr) (h : RowV f k S n lo hi X vs) (h1 : hi ≤ Y) (h2 : Y ≤ n) (hP : OneEach P) (hs : ∀ c ∈ P, 1 ≤ c.1 ∧ c.1 ≤ X)
    (hr : ¬ (lo < e.c.2 ∧ e.c.2 ≤ hi)) (ok : OkRun P (es ++ [e])) (g : TwoGoodV χ f k S Y lo hi X vs P (es ++ [e])) (hX : 1 ≤ e.c.1 ∧ e.c.1 ≤ X)
    {p : TPair Twin (VerO ι γ) (NmO ν)} (hp : TwoAtV V Pr χ f k S n Y lo hi X vs P es p φ) : TwoAtV V Pr χ f k S n Y lo hi X vs P (es ++ [e]) p φ := by
  have wn := h.width.2.2
  obtain ⟨φ₁, φ₂, rfl, a, b⟩ := hp
  have ok' : OkRun (turn X Y P) (es.map (Ev.turn X Y) ++ [e.turn X Y]) := by have := turn_okRun (X := X) (n := Y) ok; rwa [List.map_append] at this
  have g' := g.2
  rw [List.map_append] at g'
  refine ⟨φ₁, φ₂, rfl, rowV_out hV h hP (fun c hc => by have := hs c hc; omega) ok g.1 hX.2 hr a, ?_⟩
  rw [List.map_append]
  exact rowV_out hV (h.turned h1 h2) (turn_one hP) (turn_slots hs wn) ok' g' (by change X + 1 - e.c.1 ≤ X; omega) (by change ¬ (Y - hi < Y + 1 - e.c.2 ∧ Y + 1 - e.c.2 ≤ Y - lo); omega) b

/-- **Both profiles of each pivot** are right and are read in `Õ(1)`: `PivotSim`, for the list `zipT p.fwd.lines (back p.bwd.lines)`. -/
theorem pairV_read (hV : PieceGood O V Pr) (h : RowV f k S n lo hi X vs) (h1 : hi ≤ Y) (h2 : Y ≤ n) {p : TPair Twin (VerO ι γ) (NmO ν)} (hp : TwoAtV V Pr χ f k S n Y lo hi X vs P es p φ) :
    p.bwd.lines.length = vs.length ∧ List.Forall₂ (PivotSim (kitO O n S χ) (kitPrice Pr n Q) (runEv P es) X Y lo hi) vs (zipT p.fwd.lines p.bwd.lines.reverse).val ∧ (zipT p.fwd.lines p.bwd.lines.reverse).cost = vs.length + 1 := by
  obtain ⟨φ₁, φ₂, -, a, b⟩ := hp
  have a' := rowV_read hV h a
  have b' := rowV_read hV (h.turned h1 h2) b
  have b2 := List.forall₂_reverse_iff.2 b'
  rw [List.reverse_reverse, List.forall₂_map_left_iff, ← turn_run] at b2
  have lb := b'.length_eq
  rw [List.length_reverse, List.length_map] at lb
  obtain ⟨z1, z2⟩ := zipT_spec (C := PivotSim (kitO O n S χ) (kitPrice Pr n Q) (runEv P es) X Y lo hi)
    (fun v f b hf hb => ⟨by rw [hf.1], hb.2, hf.2⟩) a' b2
  exact ⟨lb.symm, z1, z2⟩

end RangeLIS.PaperText.Below.All
