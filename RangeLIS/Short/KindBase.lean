import RangeLIS.Short.ClaimsCalcDefs
import RangeLIS.Short.ClockPoints
import RangeLIS.Curve.QHLeg
import RangeLIS.Curve.OTextFamily

/-!
# The kinds of calculations, part 1: scores of places

**Paper:** `sec:calculation`, `lem:steep` (a).

| words of the text | here |
|---|---|
| scores of the points of a place are scores of a set of points (`ch`), so parts of a slab, turned grids and events can be treated there | `score_pop` |
| "`T_f` for the extended transfer of group `f` on the range": the points of the group are those of the calculation in its slab | `trans_part`, `leg_part` |
| "All other events change nothing"; `k` events that concern the place are `k` changes of its list of points | `pop_calm`, `dates_own` |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open WaveLIS (Sorted score)
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Meet (Mat Shape Rising)
open RangeLIS.PaperText.Below (ch tr Ev OneEach)

variable {b : ℕ} {W : Truth} {I J : Place} {u D D' : ℕ}

/-- The points of a place: by increasing slots, with different heights (also `pts_ok` in SweepItem, which needs much more). -/
theorem pts_fine (hW : W.Ok b) : Sorted (ptsOf W I u) ∧ ((ptsOf W I u).map Prod.snd).Nodup := by
  have h := Clock.pts_rise (J := I) (D := u) hW
  refine ⟨h, List.pairwise_map.2 (h.imp_of_mem fun {c c'} hc hc' h e => ?_)⟩
  have := Ind.Tall.pop_single hW I u c (Clock.mem_pts.1 hc) c' (Clock.mem_pts.1 hc') (Or.inr e)
  rw [this] at h; omega

/-- **A score of the list of a place is a score of any set of points that has the same points in the rectangle.** -/
theorem score_pop (hW : W.Ok b) {P : Finset PaperText.Below.Pt} (hP : OneEach P) {v w : PaperText.Below.Pt} (h : ∀ c, (v.1 < c.1 ∧ v.2 < c.2) → (c.1 ≤ w.1 ∧ c.2 ≤ w.2) → (c ∈ I.pop W D ↔ c ∈ P)) : score (ptsOf W I D) v w = ch P v w :=
  score_file (pts_fine hW).1 hP.slotInj fun c h1 h2 => Clock.mem_pts.trans (h c h1 ⟨h2.1, h2.2⟩)

theorem score_self' (hW : W.Ok b) (v w : PaperText.Below.Pt) : score (ptsOf W I D) v w = ch (I.pop W D) v w := score_pop hW (Ind.Tall.pop_single hW I D) fun _ _ _ => Iff.rfl

/-- The points of a part of the slab. -/
theorem mem_part (h : J.g = I.g ∧ J.d = I.d ∧ J.e = I.e) (h1 : I.a ≤ J.a) (h2 : J.b ≤ I.b) {c : PaperText.Below.Pt} : c ∈ J.pop W D ↔ c ∈ I.pop W D ∧ J.a < c.1 ∧ c.1 ≤ J.b := by
  rw [Ind.Logs.mem_pop, Ind.Logs.mem_pop]
  have : J.file W D = I.file W D := by unfold Place.file; rw [h.1]
  rw [this, h.2.1, h.2.2]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨⟨a, ⟨by omega, by omega⟩, c⟩, b⟩
  · rintro ⟨⟨a, -, c⟩, b⟩; exact ⟨a, b, c⟩

/-- A score inside of the part is the score of the whole. -/
theorem score_part (hW : W.Ok b) (h : J.g = I.g ∧ J.d = I.d ∧ J.e = I.e) (h1 : I.a ≤ J.a) (h2 : J.b ≤ I.b) {v w : PaperText.Below.Pt} (hv : J.a ≤ v.1) (hw : w.1 ≤ J.b) : score (ptsOf W J D) v w = score (ptsOf W I D) v w := by
  rw [score_self' hW v w (I := I)]
  refine score_pop hW (Ind.Tall.pop_single hW I D) fun c c1 c2 => ?_
  rw [mem_part h h1 h2]
  exact and_iff_left ⟨by omega, by omega⟩

/-- The extended legs of sources in the slab of the part. -/
theorem leg_part (hW : W.Ok b) (h : J.g = I.g ∧ J.d = I.d ∧ J.e = I.e) (h1 : I.a ≤ J.a) (h2 : J.b ≤ I.b) {v : ℤ → PaperText.Below.Pt} {i : ℤ} (hv : J.a ≤ (v i).1) {c : ℤ} (hc : c ≤ J.b) (Ω z : ℤ) :
    legSecond (ptsOf W J D) c v Ω i z = legSecond (ptsOf W I D) c v Ω i z := by
  unfold legSecond
  rw [score_part hW h h1 h2 hv hc]

/-- The extended transfer of a part of the slab. -/
theorem trans_part (hW : W.Ok b) (h : J.g = I.g ∧ J.d = I.d ∧ J.e = I.e) (h1 : I.a ≤ J.a) (h2 : J.b ≤ I.b) : transAt W J D = transfer (ptsOf W I D) J.a J.b (Om W.n) := by
  funext x z
  exact leg_part hW h h1 h2 (v := fun x => (J.a, x)) le_rfl le_rfl _ z

/-! ### Events -/

/-- Without an event of the place its points stay. -/
theorem pop_calm (hW : W.Ok b) (h : u ≤ D) (e : I.own W u D = []) : I.pop W D = I.pop W u := by
  induction D, h using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [Place.own_split ht (Nat.le_succ t), List.append_eq_nil_iff] at e
    rcases Ind.Tall.pop_step hW I t with ⟨-, h2⟩ | ⟨v, h1, -⟩
    · rw [h2, ih e.1]
    · rw [e.2] at h1; cases h1

/-- **The events of the place are changes of its list of points.** -/
theorem dates_own (hW : W.Ok b) (h : u ≤ D) : Dates (I.own W u D).length (ptsOf W I u) (ptsOf W I D) := by
  have nd : ∀ t, (ptsOf W I t).Nodup := fun t => ((pts_fine (I := I) (u := t) hW).2).of_map
  induction D, h using Nat.le_induction with
  | base =>
    have : I.own W u u = [] := by
      have : (W.es.take u).drop u = [] := List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
      unfold Place.own PaperText.Below.evsAt; split_ifs <;> simp [this]
    rw [this]
    exact .refl (pts_fine hW).1 (pts_fine hW).2
  | succ t ht ih =>
    rw [Place.own_split ht (Nat.le_succ t), List.length_append]
    rcases Ind.Tall.pop_step hW I t with ⟨h1, h2⟩ | ⟨v, h1, h2⟩
    · have : ptsOf W I (t + 1) = ptsOf W I t := by unfold ptsOf; rw [h2]
      rw [h1, this]; exact ih
    · rw [h1]
      split_ifs at h2
      · refine .came v.c ih (pts_fine hW).1 (pts_fine hW).2 (Clock.rise_eq (Clock.pts_rise hW) ((Clock.pts_rise hW).sublist List.erase_sublist) fun c => ?_)
        rw [(nd _).mem_erase_iff, Clock.mem_pts, Clock.mem_pts, h2.2, Finset.mem_insert]
        constructor
        · intro hc; exact ⟨fun e => h2.1 (e ▸ hc), Or.inr hc⟩
        · rintro ⟨h3, h4⟩; exact h4.resolve_left h3
      · have : ptsOf W I (t + 1) = (ptsOf W I t).erase v.c := Clock.rise_eq (Clock.pts_rise hW) ((Clock.pts_rise hW).sublist List.erase_sublist) fun c => by
          rw [(nd _).mem_erase_iff, Clock.mem_pts, Clock.mem_pts, h2.2, Finset.mem_erase]
        rw [this]
        exact .gone v.c ih

/-- A path between matrices that are the same on the shape; at least one step. -/
theorem Path.both {S : Shape} {k : ℕ} {M M' N N' : Mat} (hS : ∀ i i', S.Row i → S.Row i' → i ≤ i' → S.adm i ≤ S.adm i') (h : Path S k M M') (hk : 1 ≤ k) (e : ∀ p j, S.Feas p j → N p j = M p j) (e' : ∀ p j, S.Feas p j → N' p j = M' p j) : Path S k N N' := by
  cases h with
  | refl _ => omega
  | step p o r =>
    obtain ⟨L, q, l⟩ := Low.Path.start hS p e
    exact .step q (Low.OneStep.congr o l e') (Low.rising_congr r e' hS)

end RangeLIS.Short
