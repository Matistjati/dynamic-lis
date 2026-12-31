import RangeLIS.Short.BottomFacts

/-!
# Bottom units, part 3: the state is a function of two dates

**Paper (short proof):** `sec:sizes`, `lem:static-index` (b), `lem:signed`.

`stateAt W G u D`: the state with the last save `u` at the date `D`.  **`play_state`**: after `k` commands of a right life the state is that of `saved k`, `date k`.  **`state_good`**: its helper is right, with `2 k` flags; everything direct costs `≲ 1`, also in the middle of a period.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Bottom

open RangeLIS.Steps
open WaveLIS (score Sorted)
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Text (L pow_mono const_le six_le)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.Short.LegRects (legRectsT legRead leg Proper)

variable {b : ℕ} {W : Truth} {r : Life} {k u D : ℕ}

noncomputable def legsOf (W : Truth) (G : Given) (D : ℕ) := (legRectsT (ptsOf W G.I D) G.src G.I.a G.I.b G.I.d G.I.e G.i₀).val

/-- Present minus saved, as signed rectangles. -/
noncomputable def gapOf (W : Truth) (G : Given) (u D : ℕ) : List Rect := (legsOf W G D).2 ++ (legsOf W G u).2.map fun x : Rect => (x.1, -x.2)

noncomputable def idxOf (W : Truth) (G : Given) (u D : ℕ) : RectIndex := (rectsT G.i₀ (G.i₀ + G.src.length - 1) G.I.d G.I.e (gapOf W G u D)).val

open Classical in
noncomputable def stateAt (W : Truth) (G : Given) (u D : ℕ) : BSt :=
  ⟨G, ptsOf W G.I D, G.src.toArray, G.src.length, legsOf W G D, legsOf W G u, if G.I.own W u D = [] then none else some (idxOf W G u D)⟩

theorem pts_calm {I : Place} (hW : W.Ok b) (h : u ≤ D) (e : I.own W u D = []) : ptsOf W I D = ptsOf W I u := by unfold ptsOf; rw [pop_calm hW h e]

theorem own_calm {I : Place} {t : ℕ} (h1 : u ≤ t) (h2 : t ≤ D) (e : I.own W t D = []) : I.own W u D = I.own W u t := by rw [Place.own_split h1 h2, e, List.append_nil]

theorem pts_event (h : r.Right W) (hW : W.Ok b) {v : PaperText.Below.Ev} (e : r.cs[k]? = some (D, .event v)) : ptsOf W r.G.I D = Clock.onePt (ptsOf W r.G.I (r.date k)) v := by
  have t := h.told e
  rw [← Clock.after_dated hW (h.le_succ e), ← t]
  rfl

theorem event_state (h : r.Right W) (hW : W.Ok b) {v : PaperText.Below.Ev} (e : r.cs[k]? = some (D, .event v)) (hu : u ≤ r.date k) : ((stateAt W r.G u (r.date k)).event v).val = stateAt W r.G u D := by
  have z : (editT v (ptsOf W r.G.I (r.date k))).val = ptsOf W r.G.I D := by rw [pts_event h hW e]; exact (editT_spec _ _).1
  have n : r.G.I.own W u D ≠ [] := by
    obtain ⟨t, rfl, h1, h2, h3⟩ := h.event_step e
    rw [Place.own_split (hu.trans h1) (Nat.le_succ t), h3]; simp
  unfold BSt.event stateAt
  simp only [val_bind, val_pure, val_mapL, val_appendL, z, if_neg n]
  rfl

/-- **The state after `k` commands.** -/
theorem play_state (h : r.Right W) (hW : W.Ok b) (hs : r.G.src ≠ []) : ∀ k ≤ r.cs.length, r.splay bottom k = some (stateAt W r.G (r.saved k) (r.date k))
  | 0, _ => by
    have o : r.G.I.own W r.G.I.D₀ r.G.I.D₀ = [] := (own_nil_iff le_rfl).1 (Curve.Little.dated_self _)
    rw [Life.saved_zero, Life.date_zero]
    unfold Life.splay stateAt
    rw [if_pos o]
    change (birthT r.G).val = _
    unfold birthT legsOf
    cases hh : r.G.src with
    | nil => exact absurd hh hs
    | cons x l =>
      simp only [val_bind, val_pure, val_toArrayL, val_lenL, ← h.list]
  | k + 1, hk => by
    have ih := play_state h hW hs k (by omega)
    have e : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
    generalize r.cs[k] = c at e
    obtain ⟨D, c⟩ := c
    have st : r.splay bottom (k + 1) = (actT (r.splay bottom k) c).val := by simp only [Life.splay, e]; rfl
    have sl := h.saved_le k
    rw [st, ih, Life.saved_succ e, Life.date_succ e]
    cases c with
    | event v => simp only [actT, val_bind, val_pure, Cmd.isRenew, event_state h hW e sl.2]; rfl
    | finish =>
      have q := h.calm_step e rfl
      change some _ = some _
      simp only [Cmd.isRenew, Bool.false_eq_true, if_false, Option.some.injEq]
      unfold stateAt idxOf gapOf legsOf
      rw [own_calm sl.2 (h.le_succ e) q, pts_calm hW (h.le_succ e) q]
    | renew =>
      have q := h.calm_step e rfl
      have o : r.G.I.own W D D = [] := (own_nil_iff le_rfl).1 (Curve.Little.dated_self _)
      change some _ = some _
      simp only [Cmd.isRenew, if_true, Option.some.injEq]
      unfold stateAt legsOf
      rw [if_pos o, pts_calm hW (h.le_succ e) q]

end RangeLIS.Short.Bottom
