import RangeLIS.Curve.ETopTruth
import RangeLIS.PaperText.GFileRun

/-!
# The whole structure, part 7: all answers of a run on a good tape are right

**Paper:** a statement of the longer text (`thm:main`), `sec:epochs`.

`Ready`: what the numbers must give for one history (`ETopReady.lean` proves it from `rates`).  `Sim`: the state after `s` operations of the true history; `sim_start`, `sim_assign`; **`play_right`**: all answers of the first `t` operations are right.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Top

open Steps
open DynLIS.CubeOuter (lg)
open RangeLIS.Gap (slotN)
open RangeLIS.BelowHalf (Phase Legal FileInv assignS buildS fileRun filePhases)
open RangeLIS.PaperText.E (Op Adversary arr arrAfter lisT AllRight)
open RangeLIS.PaperText.Below (bits Omega num World)
open RangeLIS.PaperText.Below.TextFile (FileT thin assignT assignT_eq buildT_eq)
open RangeLIS.PaperText.Below.Whole
open RangeLIS.Curve.Ind

/-- **What the numbers give**: room, the budget for `m` assignments with at most `q` events each, and right answers within the limit of a query. -/
structure Ready (A : Maker) (cap : Caps) (W : Truth) (b N q : ℕ) : Prop where
  room : Room A cap W b N
  budget : ∀ D m, D ≤ m * q → D / cap.E ≤ N → totalC A W cap.E D ≤ cap.V + m * cap.U
  query : ∀ D m, D / cap.E ≤ N → ∀ F : Frame A, Tracks cap W F D m → ∀ x j : ℤ, 0 ≤ x → x ≤ j → j ≤ (W.n : ℤ) → ((readT F x j).val : ℤ) = (rootPlace W 0).score W D x j

section
variable {n : ℕ} (hn : 1 ≤ n) (A : ℕ → ℤ) {adv : Adversary} (valid : ∀ seen, (adv seen).In n)

include hn in
theorem low_in (as : Asg n) : ∀ a ∈ as.1.map PaperText.E.low, a.1 < (arr n A).length := fun a ha => by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  rw [PaperText.E.length_arr]; simp only [PaperText.E.low]; have := as.2 b hb; omega

include hn in
theorem inv_at (as : Asg n) : FileInv (arr n (arrAfter A as.1)) (fileAt n A as.1) := by
  rw [PaperText.E.arr_run as.1 A fun a ha => (as.2 a ha).1]; exact (BelowHalf.file_run (arr n A) _ (low_in hn A as)).1

/-- The number of events after `s` operations is that of the file. -/
theorem events_phases : ∀ s, ((world n A).events (advOf adv valid) s).length = (filePhases (buildS (arr n A)).val (((world n A).hist (advOf adv valid) s).1.1.map PaperText.E.low)).length
  | 0 => rfl
  | s + 1 => by
    rw [World.events, World.hist, List.length_append, events_phases s]
    generalize (world n A).hist (advOf adv valid) s = H
    cases e : advOf adv valid H.2 with
    | mk o k =>
      cases o with
      | report l r => rfl
      | assign p y =>
        show _ + (evsOf n A H.1.1 (.assign p y)).length = (filePhases _ ((H.1.1 ++ [(p, y)]).map PaperText.E.low)).length
        rw [List.map_append, List.map_singleton, BelowHalf.filePhases_append, List.length_append]
        unfold evsOf; rw [List.length_map, filePhases, filePhases, List.append_nil]; rfl

include hn in
/-- "`O(log² n)` events, amortized". -/
theorem events_count (s : ℕ) : ((world n A).events (advOf adv valid) s).length ≤ ((world n A).hist (advOf adv valid) s).1.1.length * (20 * lg n ^ 2) := by
  have h := BelowHalf.file_phases (arr n A) _ (low_in hn A ((world n A).hist (advOf adv valid) s).1)
  rw [List.length_map, PaperText.E.length_arr] at h
  rw [events_phases]; exact h

/-! ### The state of a run -/

variable {M : Maker} {B : ℕ} {cap : Caps} {t b N : ℕ} {χ : Omega (Sample.draws b n) (bits n)}

/-- **The state after `s` operations of the true history.** -/
structure Sim (cap : Caps) (t b : ℕ) (χ : Omega (Sample.draws b n) (bits n)) (σ : (curveService M B cap).State) (a : ℕ → ℤ) (seen : List (Option ℕ)) (s : ℕ) : Prop where
  file : σ.1 = thin (fileAt n A ((world n A).hist (advOf adv valid) s).1.1)
  arr : a = arrAfter A ((world n A).hist (advOf adv valid) s).1.1
  seen : seen = ((world n A).hist (advOf adv valid) s).2.reverse
  mirror : σ.2.mirror.toList = (fileAt n A ((world n A).hist (advOf adv valid) s).1.1).slots
  tracks : Tracks cap (truthOf hn A valid t cap.E b χ) σ.2 ((world n A).events (advOf adv valid) s).length ((world n A).hist (advOf adv valid) s).1.1.length

theorem sim_start (R : Room M cap (truthOf hn A valid t cap.E b χ) b N) {w : List Bool} (hw : (drawT b n w).val = List.ofFn (num χ)) :
    Sim (M := M) (B := b) hn A valid cap t b χ ((curveService M b cap).start w (arr n A)).val A [] 0 := by
  obtain ⟨G, hG⟩ : ∃ G, G = (PaperText.Below.TextFile.buildT (arr n A)).val := ⟨_, rfl⟩
  have e : G = thin (buildS (arr n A)).val := hG.trans (buildT_eq (arr n A)).1
  have k : G.keys.size = n := by rw [e]; exact (BelowHalf.size_keys _).trans PaperText.E.length_arr
  have own : G.own.toList = (buildS (arr n A)).val.slots := by rw [e]; rfl
  have sz : G.own.size = slotN n := by rw [← Array.length_toList, own]; exact (file_facts hn A).1.2.2
  have v : ((curveService M b cap).start w (arr n A)).val.2 = (startT M b cap w n G.own).val := by
    show (startT M b cap w (PaperText.Below.TextFile.buildT (arr n A)).val.keys.size (PaperText.Below.TextFile.buildT (arr n A)).val.own).val = _
    rw [← hG, k]
  have g := start_good R (w := w) (B := b) (own := G.own) hw sz (by rw [own]; exact shown_start hn A)
  exact ⟨hG.symm.trans e, rfl, rfl, by rw [v, start_mirror]; exact own, by rw [v]; exact g⟩

/-- **One assignment.** -/
theorem sim_assign (R : Ready M cap (truthOf hn A valid t cap.E b χ) b N (20 * lg n ^ 2)) (hN : ((world n A).events (advOf adv valid) t).length / cap.E ≤ N)
    {σ : (curveService M B cap).State} {a : ℕ → ℤ} {seen : List (Option ℕ)} {s : ℕ} (hs : s + 1 ≤ t) (h : Sim hn A valid cap t b χ σ a seen s) {p : ℕ} {y : ℤ} (e : adv seen = .assign p y) :
    Sim hn A valid cap t b χ ((curveService M B cap).assign σ (p - 1) y).val (Function.update a p y) (none :: seen) (s + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have k := valid seen
  rw [e] at k
  have hp : p - 1 < (arr n (arrAfter A ((world n A).hist (advOf adv valid) s).1.1)).length := by rw [PaperText.E.length_arr]; have := k.1; have := k.2; omega
  have inv := inv_at hn A ((world n A).hist (advOf adv valid) s).1
  have eo : advOf adv valid ((world n A).hist (advOf adv valid) s).2 = ⟨.assign p y, k⟩ := Subtype.ext (by show adv _ = _; rw [← h3, e])
  have hist : (world n A).hist (advOf adv valid) (s + 1) = (⟨((world n A).hist (advOf adv valid) s).1.1 ++ [(p, y)], ((world n A).next ((world n A).hist (advOf adv valid) s).1 ⟨.assign p y, k⟩).2⟩, ((world n A).hist (advOf adv valid) s).2 ++ [none]) := by
    rw [World.hist, eo]; rfl
  have evs : (world n A).events (advOf adv valid) (s + 1) = (world n A).events (advOf adv valid) s ++ (assignS (fileAt n A ((world n A).hist (advOf adv valid) s).1.1) (p - 1) y).val.2.map fun z => toEv (PaperText.E.ev z) := by
    rw [World.events, eo]; rfl
  obtain ⟨-, legal, aft⟩ := BelowHalf.assignS_spec inv hp y
  rw [PaperText.E.length_arr] at legal
  have at1 := (assignT_eq inv hp y).1
  rw [← h1] at at1
  have len : ((world n A).events (advOf adv valid) (s + 1)).length = ((world n A).events (advOf adv valid) s).length + (assignS (fileAt n A ((world n A).hist (advOf adv valid) s).1.1) (p - 1) y).val.2.length := by
    rw [evs, List.length_append, List.length_map]
  have cnt := events_count hn A valid (s + 1)
  have hD : ((world n A).events (advOf adv valid) (s + 1)).length / cap.E ≤ N := by
    obtain ⟨r, hr⟩ := events_prefix (world n A) (advOf adv valid) hs
    refine (Nat.div_le_div_right ?_).trans hN
    rw [hr, List.length_append]; exact Nat.le_add_right _ _
  have as1 : ((world n A).hist (advOf adv valid) (s + 1)).1.1.length = ((world n A).hist (advOf adv valid) s).1.1.length + 1 := by
    rw [hist, List.length_append]; rfl
  have vs : ((curveService M B cap).assign σ (p - 1) y).val = ((assignT σ.1 (p - 1) y).val.1, (pushesT σ.2.pay (assignT σ.1 (p - 1) y).val.2).val) := rfl
  have pm : σ.2.pay.mirror = σ.2.mirror := rfl
  obtain ⟨rest, hr⟩ := events_prefix (world n A) (pad hn adv valid t) (show s + 1 ≤ t + cap.E by omega)
  rw [pad_events hn A valid t (s + 1) hs, evs] at hr
  have g := pushes_good R.room (assignS (fileAt n A ((world n A).hist (advOf adv valid) s).1.1) (p - 1) y).val.2 h5.pay (by rw [pm, h4]; exact legal)
    ⟨rest, by show List.drop _ ((world n A).events (pad hn adv valid t) (t + cap.E)) = _; rw [hr, List.append_assoc, List.drop_left]⟩ (by rw [← len]; exact hD)
    (by rw [← len]; exact R.budget _ _ (by rw [← as1]; exact cnt) hD)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [vs, at1, hist, fileAt_snoc]
  · rw [hist, h2]; unfold arrAfter; rw [List.foldl_append]; rfl
  · rw [hist, h3, List.reverse_append]; rfl
  · rw [vs, at1]; dsimp only; rw [pushes_mirror, pm, h4, aft, hist, fileAt_snoc]
  · rw [vs, at1, len, as1]; exact g

/-- **All answers are right**, from every state of the true history on. -/
theorem play_right (R : Ready M cap (truthOf hn A valid t cap.E b χ) b N (20 * lg n ^ 2)) (hN : ((world n A).events (advOf adv valid) t).length / cap.E ≤ N) :
    ∀ (m s : ℕ) {σ : (curveService M B cap).State} {a : ℕ → ℤ} {seen : List (Option ℕ)}, s + m = t → Sim hn A valid cap t b χ σ a seen s →
      AllRight (PaperText.E.play (curveService M B cap) adv m σ a seen)
  | 0, _, _, _, _, _, _ => fun _ h => by cases h
  | m + 1, s, σ, a, seen, hs, h => by
    have k := valid seen
    cases e : adv seen with
    | assign p y =>
      have i := play_right R hN m (s + 1) (by omega) (sim_assign hn A valid R hN (by omega) h e)
      simp only [PaperText.E.play, e]
      intro x hx l r hx'
      rcases List.mem_cons.1 hx with rfl | hx
      · cases hx'
      · exact i x hx l r hx'
    | report l r =>
      rw [e] at k
      obtain ⟨k1, k2, k3⟩ := k
      have hD : ((world n A).events (advOf adv valid) s).length / cap.E ≤ N := by
        obtain ⟨r, hr⟩ := events_prefix (world n A) (advOf adv valid) (show s ≤ t by omega)
        refine (Nat.div_le_div_right ?_).trans hN
        rw [hr, List.length_append]; exact Nat.le_add_right _ _
      have eo : advOf adv valid ((world n A).hist (advOf adv valid) s).2 = ⟨.report l r, k1, k2, k3⟩ := Subtype.ext (by show adv _ = _; rw [← h.seen, e])
      have right : ((curveService M B cap).ask σ (l - 1) (r - 1)).val = lisT a l r := by
        have q := R.query _ _ hD σ.2 h.tracks ((l : ℤ) - 1) r (by omega) (by omega) (by show (r : ℤ) ≤ (n : ℤ); omega)
        rw [score_lis hn A valid (show s ≤ t by omega) k1 k3, ← h.arr] at q
        have v : ((curveService M B cap).ask σ (l - 1) (r - 1)).val = (if r - 1 < l - 1 then (return 0 : Steps ℕ) else readT σ.2 ((l - 1 : ℕ) : ℤ) (((r - 1 : ℕ) : ℤ) + 1)).val := rfl
        rw [v, if_neg (by omega), show ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 by omega, show ((r - 1 : ℕ) : ℤ) + 1 = r by omega]
        exact_mod_cast q
      have hist : (world n A).hist (advOf adv valid) (s + 1) = (((world n A).hist (advOf adv valid) s).1, ((world n A).hist (advOf adv valid) s).2 ++ [some (lisT a l r)]) := by
        rw [World.hist, eo, h.arr]; rfl
      have evs : (world n A).events (advOf adv valid) (s + 1) = (world n A).events (advOf adv valid) s := by rw [World.events, eo]; exact List.append_nil _
      have i := play_right R hN m (s + 1) (by omega) (σ := σ) (a := a) (seen := some (lisT a l r) :: seen)
        ⟨by rw [hist]; exact h.file, by rw [hist]; exact h.arr, by rw [hist, h.seen, List.reverse_append]; rfl, by rw [hist]; exact h.mirror, by rw [hist, evs]; exact h.tracks⟩
      simp only [PaperText.E.play, e, right]
      intro x hx l' r' hx'
      rcases List.mem_cons.1 hx with rfl | hx
      · cases hx'; rfl
      · exact i x hx l' r' hx'

end

end RangeLIS.Curve.Top
