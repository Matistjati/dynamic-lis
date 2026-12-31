import RangeLIS.Short.UnitSole

/-!
# Short proof, units, part 4: the program of a unit does what the clock says

**Paper:** the procedures *Event* and *Save* of `sec:periods`.

`upOf A P τ`: the unit of the program for the unit `P` of the clock, after the save `τ`: its states are the plays of the lives of `P`.  **`event_val`**, **`finish_val`**, **`renew_val`**, **`points_val`**: each program leads from `upOf` to `upOf`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)
open RangeLIS.Curve (revT revT_spec)
open Fixed (nowT now_own)

variable {b u τ D D' : ℕ} {W : Truth} {G : Given} {A : Makers} {P : Part} {v : Ev}
variable {fin : Prop}

/-! ### States as folds -/

/-- The state after all commands. -/
def run (M : GMaker) (G : Given) (cs : List (ℕ × Cmd)) : M.State := cs.foldl (fun s c => (M.act s c.1 c.2).val.1) (M.birth G).val

theorem run_push (M : GMaker) (G : Given) (cs : List (ℕ × Cmd)) (c : ℕ × Cmd) : run M G (cs ++ [c]) = (M.act (run M G cs) c.1 c.2).val.1 := by unfold run; simp

theorem run_play (M : GMaker) (G : Given) (now : ℕ) (cs : List (ℕ × Cmd)) : (⟨G, cs, now⟩ : Life).gplay M cs.length = run M G cs := by
  induction cs using List.reverseRecOn with
  | nil => rfl
  | append_singleton cs c ih => rw [List.length_append, List.length_singleton, gplay_snoc M G now now, ih, run_push]

theorem tell_val (M : GMaker) : ∀ (l : List (ℕ × Ev)) (s : M.State), (UPart.tellT M s l).val = (told l).foldl (fun s c => (M.act s c.1 c.2).val.1) s
  | [], _ => rfl
  | v :: l, s => tell_val M l _

theorem tell_run (M : GMaker) (G : Given) (l : List (ℕ × Ev)) : (UPart.tellT M (M.birth G).val l).val = run M G (told l) := tell_val M l _

/-! ### The unit -/

/-- **The unit of the program.** -/
def upOf (A : Makers) (P : Part) (τ : ℕ) : UPart A := match P.sus with
  | none => ⟨P.kind, P.G, false, P.G.Z, ((evs P.cs).filter fun v => decide (v.1 ≤ τ)).reverse, ((evs P.cs).filter fun v => decide (τ < v.1)).reverse, P.age, P.k, P.kind, run (A.maker P.kind) P.G P.cs⟩
  | some f => ⟨P.kind, P.G, true, f.G.Z, [], (evs f.cs).reverse, P.age, P.k, UPart.fixOf P.kind, run (A.maker (UPart.fixOf P.kind)) f.G f.cs⟩

theorem upOf_none (h : P.sus = none) : upOf A P τ = ⟨P.kind, P.G, false, P.G.Z, ((evs P.cs).filter fun v => decide (v.1 ≤ τ)).reverse, ((evs P.cs).filter fun v => decide (τ < v.1)).reverse, P.age, P.k, P.kind, run (A.maker P.kind) P.G P.cs⟩ := by
  unfold upOf; rw [h]
theorem upOf_some {f : Fix} (h : P.sus = some f) : upOf A P τ = ⟨P.kind, P.G, true, f.G.Z, [], (evs f.cs).reverse, P.age, P.k, UPart.fixOf P.kind, run (A.maker (UPart.fixOf P.kind)) f.G f.cs⟩ := by
  unfold upOf; rw [h]

theorem upOf_same : (upOf A P τ).G = P.G ∧ (upOf A P τ).kind = P.kind ∧ (upOf A P τ).k = P.k ∧ (upOf A P τ).sus = P.sus.isSome ∧ (upOf A P τ).age = P.age := by
  cases h : P.sus with
  | none => rw [upOf_none h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | some f => rw [upOf_some h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem dated_snd (I : Place) (h : u ≤ D) : (I.dated W u D).map Prod.snd = I.own W u D := by
  induction D, h using Nat.le_induction with
  | base => rw [Place.dated_birth, Place.own_self]; rfl
  | succ t ht ih => rw [Place.dated_succ I ht, List.map_append, ih, List.map_map, Place.own_split ht (Nat.le_succ t)]; congr 1; exact List.map_id _

/-- The events of a unit that is not suspended, before and after the last save. -/
theorem cut_events {T : ℕ} (h : (⟨P.G, P.cs, T⟩ : Life).Right W) (h1 : P.G.I.D₀ ≤ τ) (h2 : τ ≤ T) :
    (evs P.cs).filter (fun v => decide (v.1 ≤ τ)) = P.G.I.dated W P.G.I.D₀ τ ∧ (evs P.cs).filter (fun v => decide (τ < v.1)) = P.G.I.dated W τ T := by
  have e : evs P.cs = P.G.I.dated W P.G.I.D₀ τ ++ P.G.I.dated W τ T := by rw [Right.evs h]; exact Place.dated_cut h1 h2
  constructor
  · rw [e, List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil]
    · intro v hv; have := (Place.dated_in hv).1; simp; omega
    · intro v hv; have := (Place.dated_in hv).2; simp; omega
  · rw [e, List.filter_append, List.filter_eq_nil_iff.2, List.filter_eq_self.2, List.nil_append]
    · intro v hv; have := (Place.dated_in hv).1; simp; omega
    · intro v hv; have := (Place.dated_in hv).2; simp; omega

/-- *Suspend*. -/
theorem suspend_val (hW : W.Ok b) (hs : P.sus = none) (h : (⟨P.G, P.cs, D⟩ : Life).Right W) (h1 : P.G.I.D₀ ≤ τ) (h2 : τ ≤ D) : ((upOf A P τ).suspendT τ).val = upOf A (P.suspend τ D) τ := by
  obtain ⟨c1, c2⟩ := cut_events (P := P) h h1 h2
  have hZ : (nowT P.G.Z (((evs P.cs).filter fun v => decide (v.1 ≤ τ)).reverse.map Prod.snd)).val = after P.G.Z ((evs P.cs).filter fun v => decide (v.1 ≤ τ)) := by
    rw [c1, List.map_reverse, dated_snd _ h1, h.list, now_own hW h1, after_dated hW h1]
  rw [upOf_none hs, upOf_some (P := P.suspend τ D) rfl]
  unfold UPart.suspendT
  simp only [val_bind, val_mapL, val_pure, (revT_spec _ _).1, hZ, List.reverse_reverse, List.append_nil, tell_run, evs_told]
  rfl

theorem sole_fst (U : UPart A) : (U.soleT τ).val.1 = (U.suspendT τ).val := rfl

theorem evs_event {cs : List (ℕ × Cmd)} : evs (cs ++ [(D, .event v)]) = evs cs ++ [(D, v)] := by rw [evs_push]; rfl

/-- The unit after the command for the programs that work now. -/
theorem event_val (hW : W.Ok b) (h : Fit u W G τ D False P) (h1 : D < D') (h2 : D' ≤ W.es.length) (hv : P.G.I.dated W D D' = [(D', v)]) :
    ((upOf A P τ).eventT (paper u) τ D' v).val.1 = upOf A (P.event (paper u) τ D' v) τ := by
  have hτ : τ < D' := lt_of_le_of_lt h.birth.2.2 h1
  cases hs : P.sus with
  | some f =>
    have e : P.event (paper u) τ D' v = { P with k := P.k + 1, sus := some { f with cs := f.cs ++ [(D', .event v)] } } := by unfold Part.event; rw [hs]
    rw [e, upOf_some hs, upOf_some (P := { P with k := P.k + 1, sus := some { f with cs := f.cs ++ [(D', .event v)] } }) rfl]
    unfold UPart.eventT UPart.actT
    simp only [val_bind, val_pure, Bool.true_eq_false, false_and, if_false, if_true, evs_event, List.reverse_append, List.reverse_singleton, List.singleton_append, run_push]
    rfl
  | none =>
    obtain ⟨V, hV⟩ : ∃ V : Part, V = { P with cs := P.cs ++ [(D', .event v)], k := P.k + 1 } := ⟨_, rfl⟩
    have e : P.event (paper u) τ D' v = if (paper u).expire V.age V.G.x then V.suspend τ D' else V := by rw [hV]; unfold Part.event; simp only [hs]
    have ne : ¬ Ended P.cs := fun q => ((h.young hs).2.2.1 q).1
    have r : (⟨V.G, V.cs, D'⟩ : Life).Right W := by
      have := h.right; unfold Part.stop at this; rw [hs] at this
      rw [hV]
      exact Right.push this h1.le h2 rfl hv (fun q => (ne q).elim) (fun q => by cases q) (fun q => by cases q)
    have hVs : V.sus = none := by rw [hV]; exact hs
    have age : V.age = P.age + 1 := by rw [hV]; unfold Part.age; rw [evs_push, List.length_append]; rfl
    have hVG : V.G = P.G := by rw [hV]
    -- the unit after the command
    have key : upOf A V τ = ⟨P.kind, P.G, false, P.G.Z, ((evs P.cs).filter fun v => decide (v.1 ≤ τ)).reverse, (D', v) :: ((evs P.cs).filter fun v => decide (τ < v.1)).reverse, P.age + 1, P.k + 1, P.kind,
        ((A.maker P.kind).act (run (A.maker P.kind) P.G P.cs) D' (.event v)).val.1⟩ := by
      rw [upOf_none hVs, age, hV]
      simp only [evs_event, List.filter_append, run_push]
      have x1 : [(D', v)].filter (fun v => decide (v.1 ≤ τ)) = [] := by simp; omega
      have x2 : [(D', v)].filter (fun v => decide (τ < v.1)) = [(D', v)] := by simp; omega
      rw [x1, x2, List.append_nil, List.reverse_append]; rfl
    have hD : V.G.I.D₀ ≤ τ := by rw [hVG]; exact h.birth.2.1
    rw [e, upOf_none hs]
    unfold UPart.eventT UPart.actT
    simp only [val_bind, true_and, Bool.false_eq_true, if_false, val_ite]
    rw [age, hVG]
    split_ifs with q q' q'
    · rw [← suspend_val hW hVs r hD hτ.le, key, sole_fst]; rfl
    · exact absurd q q'
    · exact absurd q' q
    · rw [key]; rfl

/-- `finish` for the structure in its place. -/
theorem finish_fix (Q : Part) (f : Fix) (hs : Q.sus = some f) : ((upOf A Q τ).actT D .finish).val.1 = upOf A { Q with sus := some { f with cs := f.cs ++ [(D, .finish)] } } τ := by
  rw [upOf_some hs, upOf_some (P := { Q with sus := some { f with cs := f.cs ++ [(D, .finish)] } }) rfl]
  unfold UPart.actT
  simp only [val_bind, val_pure, evs_push, run_push]
  simp [Cmd.event?]
  rfl

theorem finish_val (hW : W.Ok b) (h : Fit u W G τ D False P) (hk : P.k ≠ 0) : ((upOf A P τ).finishT (paper u) τ D).val.1 = upOf A (P.finish (paper u) τ D) τ := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := upOf_same (A := A) (P := P) (τ := τ)
  cases hs : P.sus with
  | some f =>
    have e : P.finish (paper u) τ D = { P with sus := some { f with cs := f.cs ++ [(D, .finish)] } } := by unfold Part.finish; simp [hs]
    rw [e, ← finish_fix P f hs]
    unfold UPart.finishT
    rw [val_bind, ite_eq_right (by rw [g4, hs]; rintro ⟨q, -⟩; cases q)]
  | none =>
    have r : (⟨P.G, P.cs, D⟩ : Life).Right W := by have := h.right; unfold Part.stop at this; rwa [hs] at this
    by_cases ht : (paper u).tired P.age P.G.x
    · obtain ⟨f, hf⟩ : ∃ f, (P.suspend τ D).sus = some f := ⟨_, rfl⟩
      have e : P.finish (paper u) τ D = { P.suspend τ D with sus := some { f with cs := f.cs ++ [(D, .finish)] } } := by
        unfold Part.finish; rw [ite_eq_left ⟨by rw [hs]; rfl, ht⟩]; dsimp only; rw [hf]
      rw [e, ← finish_fix (P.suspend τ D) f hf, ← suspend_val hW hs r h.birth.2.1 h.birth.2.2]
      unfold UPart.finishT
      rw [val_bind, ite_eq_left (by rw [g4, hs, g5, g1]; exact ⟨rfl, ht⟩)]
      rfl
    · have e : P.finish (paper u) τ D = { P with cs := P.cs ++ [(D, .finish)] } := by
        unfold Part.finish; rw [ite_eq_right (by rintro ⟨-, q⟩; exact ht q)]; simp [hs, hk]
      have hVs : ({ P with cs := P.cs ++ [(D, .finish)] } : Part).sus = none := hs
      have ev : evs (P.cs ++ [(D, .finish)]) = evs P.cs := by rw [evs_push]; simp [Cmd.event?]
      unfold UPart.finishT
      rw [val_bind, ite_eq_right (by rw [g5, g1]; exact fun q => ht q.2), e, upOf_none hs, upOf_none hVs]
      unfold UPart.actT
      simp only [val_bind, val_pure, run_push, ev]
      unfold Part.age; rw [ev]

theorem renew_val (h : Fit u W G τ D True P) (hs : P.sus = none) (hk : P.k ≠ 0) : ((upOf A P τ).renewT D).val.1 = upOf A (P.renew D) D := by
  have r : (⟨P.G, P.cs, D⟩ : Life).Right W := by have := h.right; unfold Part.stop at this; rwa [hs] at this
  have e : P.renew D = { P with cs := P.cs ++ [(D, .renew)], k := 0 } := by unfold Part.renew; rw [ite_eq_right hk]
  have ev : evs (P.cs ++ [(D, .renew)]) = evs P.cs := by rw [evs_push]; simp [Cmd.event?]
  have hVs : ({ P with cs := P.cs ++ [(D, .renew)], k := 0 } : Part).sus = none := hs
  obtain ⟨c1, c2⟩ := cut_events (P := P) r h.birth.2.1 h.birth.2.2
  obtain ⟨d1, d2⟩ := cut_events (P := P) r (h.birth.2.1.trans h.birth.2.2) le_rfl
  rw [e, upOf_none hs, upOf_none hVs]
  unfold UPart.renewT UPart.actT
  simp only [val_bind, val_pure, val_appendL, run_push, ev, c1, c2, d1, d2, Place.dated_birth, List.reverse_nil]
  rw [← List.reverse_append, ← Place.dated_cut h.birth.2.1 h.birth.2.2]
  unfold Part.age; rw [ev]

/-- A unit without an event in the period stays as it is. -/
theorem calm_val (h : Fit u W G τ D True P) (hs : P.sus = none) (hk : P.k = 0) : upOf A (P.renew D) D = upOf A P τ := by
  have r : (⟨P.G, P.cs, D⟩ : Life).Right W := by have := h.right; unfold Part.stop at this; rwa [hs] at this
  have e : P.renew D = P := by unfold Part.renew; rw [ite_eq_left hk]
  obtain ⟨c1, c2⟩ := cut_events (P := P) r h.birth.2.1 h.birth.2.2
  obtain ⟨d1, d2⟩ := cut_events (P := P) r (h.birth.2.1.trans h.birth.2.2) le_rfl
  have z : P.G.I.dated W τ D = [] := (own_flat h.birth.2.2).2 (List.length_eq_zero_iff.1 (by rw [← h.k, hk]))
  rw [e, upOf_none hs, upOf_none hs, c1, c2, d1, d2, Place.dated_birth, Place.dated_cut h.birth.2.1 h.birth.2.2, z, List.append_nil]

/-- The points of a suspended unit are those that the clock gives to the new unit. -/
theorem points_val {f : Fix} (hW : W.Ok b) (h : Fit u W G τ D fin P) (hs : P.sus = some f) : ((upOf A P τ).pointsT).val = f.points := by
  obtain ⟨-, o⟩ := h.old f hs
  have le := o.stop.1.trans o.stop.2
  rw [o.points hW, upOf_some hs]
  unfold UPart.pointsT
  simp only [val_bind, val_mapL]
  rw [Right.evs o.right, o.made]
  show (nowT (ptsOf W P.G.I τ) ((P.G.I.dated W τ D).reverse.map Prod.snd)).val = _
  rw [List.map_reverse, dated_snd _ le, now_own hW le]

/-- A new unit. -/
theorem birth_val (κ : Kind) (H : Given) (τ : ℕ) : (UPart.birthT A κ H).val = upOf A ⟨κ, H, [], 0, none⟩ τ := rfl

end RangeLIS.Short.Clock
