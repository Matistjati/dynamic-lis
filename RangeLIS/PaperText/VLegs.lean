import RangeLIS.PaperText.VTwo
import RangeLIS.PaperText.PSpec

/-!
# The legs of a layer for the selector

The selector (`LayerPick`, `PSpec.lean`) asks for a state of the legs with two counted readers, and for the report of each event.
* `legsT`: after each event the array of the pivots with their two profiles at `X`, from the two routes; `O(k)` steps.  It is new each time and never written again, so the selector can keep the one of its last build (the profiles are the persistent stores of the library).
* `legsV K Y`: the readers: `F s i x` reads the profile of the turned pivot at `Y - x`, `B s i z` the profile of the pivot at `z`.
* `reportT`: from the intervals of change that `Route` returns (`twoEvV`) the report `PickReport`.
* `spanV P lo hi`: the points of the span.  **`legsV_reads`: `PickReads`; `reportT_changed`: `PickChanged`** (exactly the changed arguments).
-/

namespace RangeLIS.PaperText.Below.All
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit Wave back back_spec)
open RangeLIS.BelowHalf.Piece (sign)
open DynLIS.CubeOuter (Band Jump)

section programs
variable {ρ γ τ ν : Type}

/-- The pivots with their two profiles, as an array. -/
def legsT (p : TPair ρ γ ν) : Steps (Array (TPivot ρ)) := do
  let l ← back p.bwd.lines []
  let ts ← zipT p.fwd.lines l
  toArrayL ts

/-- The readers of both legs. -/
def legsV (K : Kit ρ γ τ ν) (Y : ℤ) : PickLegs (Array (TPivot ρ)) where
  F s i x := do
    tick
    match s[i]? with
    | some t => K.rd t.first (Y - x)
    | none => return 0
  B s i z := do
    tick
    match s[i]? with
    | some t => K.rd t.second z
    | none => return 0

/-- The `x` at which the first leg changes: `Y - x` is in the interval of the turned profile. -/
def bandOf (Y : ℤ) (u : Wave) : Option Band := if u.lo ≤ u.hi then some ⟨0, none, some (Y - u.hi), Y - u.lo⟩ else none

/-- The `z` at which the second leg changes. -/
def jumpOf (w : Wave) : Option Jump := if w.lo ≤ w.hi then some ⟨w.lo, some (w.hi + 1)⟩ else none

/-- The report of an event, for all pivots by increasing heights. -/
def reportT (Y : ℤ) : List Wave → List Wave → Steps PickReport
  | w :: ws, u :: us => do
    tick
    let r ← reportT Y ws us
    return (bandOf Y u, jumpOf w) :: r
  | _, _ => do tick; return []

end programs

/-! ### The points of the span -/

/-- The points of the span. -/
def spanV (P : Finset Pt) (lo hi : ℤ) : Finset Pt := P.filter fun c => lo < c.2 ∧ c.2 ≤ hi

/-- The two definitions of `ch` (`EDefs.lean` and `FDefs.lean`) are the same. -/
theorem ch_eq (P : Finset Pt) (u v : Pt) : E.ch P u v = ch P u v := by
  unfold E.ch ch E.len len E.IsCh IsCh btw E.SLt
  rfl

theorem ch_spanV {P : Finset Pt} {lo hi : ℤ} {u v : Pt} (h1 : lo ≤ u.2) (h2 : v.2 ≤ hi) : ch (spanV P lo hi) u v = ch P u v := by
  unfold ch
  congr 1
  ext c
  rw [mem_btw, mem_btw, spanV, mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h1.trans_lt h.2.1.2, (h.2.2.2 : c.2 ≤ v.2).trans h2⟩, h.2⟩⟩

/-- The pivots of a list, numbered from `1`. -/
def pivOf (vs : List Pt) (i : ℤ) : Pt := vs.getD (i - 1).toNat (0, 0)

theorem pivOf_get {vs : List Pt} {i : ℕ} (h : i < vs.length) : pivOf vs (i + 1) = vs[i] := by
  unfold pivOf
  rw [show ((i : ℤ) + 1 - 1).toNat = i by omega, List.getD_eq_getElem _ _ h]

theorem pivList_of (vs : List Pt) : E.pivList vs.length (pivOf vs) = vs := by
  refine List.ext_getElem (by simp [E.pivList]) fun i h1 h2 => ?_
  simp only [E.pivList, List.getElem_map, List.getElem_range]
  exact pivOf_get h2

/-! ### The readers -/

variable {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {κ : ℕ} {P P' : Finset Pt} {X Y lo hi : ℤ} {vs : List Pt} {q : PickBox}

theorem legsT_spec {p : TPair ρ γ ν} {ts : List (TPivot ρ)} (h : (zipT p.fwd.lines p.bwd.lines.reverse).val = ts) (hc : (zipT p.fwd.lines p.bwd.lines.reverse).cost = vs.length + 1)
    (hl : p.bwd.lines.length = vs.length) (ht : ts.length = vs.length) : (legsT p).val = ts.toArray ∧ (legsT p).cost = 3 * vs.length + 3 := by
  obtain ⟨r1, r2⟩ := back_spec p.bwd.lines []
  rw [List.append_nil] at r1
  constructor
  · simp only [legsT, val_bind, r1, h, val_toArrayL]
  · simp only [legsT, cost_bind, r1, r2, h, hc, hl, cost_toArrayL, ht]; omega

/-- **The legs are read right**, in one step more than a profile: `PickReads`. -/
theorem legsV_reads {ts : List (TPivot ρ)} (h : List.Forall₂ (PivotSim K κ P X Y lo hi) vs ts) (hq : q.x1 = lo ∧ q.z2 = hi) (hin : ∀ p ∈ vs, lo ≤ p.2 ∧ p.2 ≤ hi) :
    PickReads (legsV K Y) (κ + 1) q 0 X vs.length (pivOf vs) ts.toArray (spanV P lo hi) := by
  intro i hi'
  have ht : i < ts.length := h.length_eq ▸ hi'
  have s := (List.forall₂_iff_get.1 h).2 i hi' ht
  simp only [List.get_eq_getElem] at s
  have g : ts.toArray[i]? = some ts[i] := by simp [ht]
  have b := hin _ (List.getElem_mem hi')
  rw [pivOf_get hi', hq.1, hq.2]
  refine ⟨fun x x1 x2 => ?_, fun z z1 z2 => ?_⟩
  · obtain ⟨a1, a2⟩ := s.first (Y - x) (by change Y - (vs[i]).2 ≤ Y - x; omega) (by omega)
    rw [first_leg_turned] at a1
    simp only [legsV, val_bind, cost_bind, cost_tick, g]
    exact ⟨by rw [a1, ch_eq, ch_spanV x1 b.2], by omega⟩
  · obtain ⟨a1, a2⟩ := s.second z z1 z2
    simp only [legsV, val_bind, cost_bind, cost_tick, g]
    exact ⟨by rw [a1, ch_eq, ch_spanV b.1 z2], by omega⟩

/-! ### The report -/

theorem reportT_spec (Y : ℤ) : ∀ ws : List (Wave × Wave), (reportT Y (ws.map Prod.fst) (ws.map Prod.snd)).val = ws.map (fun w => (bandOf Y w.2, jumpOf w.1)) ∧
    (reportT Y (ws.map Prod.fst) (ws.map Prod.snd)).cost = ws.length + 1
  | [] => by simp [reportT]
  | w :: ws => by
    obtain ⟨a, b⟩ := reportT_spec Y ws
    simp only [List.map_cons, reportT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, a, b, List.length_cons]
    exact ⟨trivial, by omega⟩

theorem wave_ne (w : Wave) (t : ℤ) : w.at t ≠ 0 ↔ w.lo ≤ t ∧ t ≤ w.hi := by
  unfold Wave.at
  split_ifs with h
  · refine ⟨fun _ => h, fun _ => ?_⟩
    cases w.up <;> simp [sign]
  · exact ⟨fun k => absurd rfl k, fun k => absurd k h⟩

theorem jumpOf_at (w : Wave) (z : ℤ) : (∃ I ∈ jumpOf w, I.At z) ↔ w.lo ≤ z ∧ z ≤ w.hi := by
  unfold jumpOf
  split_ifs with h
  · simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Jump.At]
    exact ⟨fun k => ⟨k.1, by have := k.2 _ rfl; omega⟩, fun k => ⟨k.1, fun b hb => by rw [← hb]; omega⟩⟩
  · simp only [Option.mem_def, reduceCtorEq, false_and, exists_false, false_iff]; omega

theorem bandOf_row (Y : ℤ) (u : Wave) (x : ℤ) : (∃ I ∈ bandOf Y u, I.Row x) ↔ u.lo ≤ Y - x ∧ Y - x ≤ u.hi := by
  unfold bandOf
  split_ifs with h
  · simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Band.Row]
    exact ⟨fun k => by have := k.1 _ rfl; omega, fun k => ⟨fun b hb => by rw [← hb]; omega, by omega⟩⟩
  · simp only [Option.mem_def, reduceCtorEq, false_and, exists_false, false_iff]; omega

/-- **The report is right**: it gives exactly the arguments at which a leg changes. -/
theorem reportT_changed {ws : List (Wave × Wave)} (h : List.Forall₂ (fun v w => WaveOk P P' X Y lo hi v w.1 w.2) vs ws) (hq : q.x1 = lo ∧ q.z2 = hi) (hin : ∀ p ∈ vs, lo ≤ p.2 ∧ p.2 ≤ hi) :
    PickChanged q 0 X vs.length (pivOf vs) (ws.map fun w => (bandOf Y w.2, jumpOf w.1)) (spanV P lo hi) (spanV P' lo hi) := by
  intro i hi'
  have ht : i < ws.length := h.length_eq ▸ hi'
  have s := (List.forall₂_iff_get.1 h).2 i hi' ht
  simp only [List.get_eq_getElem] at s
  have b := hin _ (List.getElem_mem hi')
  refine ⟨(bandOf Y ws[i].2, jumpOf ws[i].1), by simp [ht], ?_, ?_⟩
  · intro x x1 x2
    rw [pivOf_get hi'] at x2 ⊢
    rw [hq.1] at x1
    rw [ch_eq, ch_eq, ch_spanV x1 b.2, ch_spanV x1 b.2, bandOf_row, ← wave_ne]
    have := s.first x x1 x2
    constructor
    · intro ne e; rw [e] at this; exact ne (by omega)
    · intro ne e; rw [e] at this; exact ne (by omega)
  · intro z z1 z2
    rw [pivOf_get hi'] at z1 ⊢
    rw [hq.2] at z2
    rw [ch_eq, ch_eq, ch_spanV b.1 z2, ch_spanV b.1 z2, jumpOf_at, ← wave_ne]
    have := s.second z z1 z2
    constructor
    · intro ne e; rw [e] at this; exact ne (by omega)
    · intro ne e; rw [e] at this; exact ne (by omega)

end RangeLIS.PaperText.Below.All
