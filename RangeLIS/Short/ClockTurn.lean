import RangeLIS.Short.ClockFit

/-!
# Short proof, the clock: *Event* and *Save* for one unit

**Paper:** the procedures *Event* and *Save* of `sec:periods`, `lem:suspend`.

`Fit.event`, `Fit.finish`, `Fit.renew`: a unit stays as `Fit` says.  In `Fit.event` the unit may reach the age `u x` with the last event of a period: it is suspended with the date `τ` of the old save, because the save comes later.  In `Fit.finish` a unit without an event in the period does not become suspended (`finish_calm`), so each suspension has an event that pays for it.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

variable {u b : ℕ} {W : Truth} {G : Given} {τ D D' : ℕ} {fin : Prop} {U : Part} {v : Ev}

theorem count_finish {cs : List (ℕ × Cmd)} {c : ℕ × Cmd} : (cs ++ [c]).countP (fun c => c.2.isFinish) = cs.countP (fun c => c.2.isFinish) + if c.2.isFinish then 1 else 0 := by
  rw [List.countP_append]; simp [List.countP_cons]

/-- *Event*, for a unit that hears it. -/
theorem Fit.event (hW : W.Ok b) (h : Fit u W G τ D False U) (h1 : D < D') (h2 : D' ≤ W.es.length) (hv : U.G.I.dated W D D' = [(D', v)]) :
    Fit u W G τ D' False (U.event (paper u) τ D' v) := by
  have one : (U.G.I.own W D D').length = 1 := by rw [← Place.dated_len h1.le, hv]; rfl
  have hk : U.k + 1 = (U.G.I.own W τ D').length := by rw [Place.own_split h.birth.2.2 h1.le, List.length_append, one, ← h.k]
  cases hs : U.sus with
  | some f =>
    obtain ⟨a, o⟩ := h.old f hs
    have e : U.event (paper u) τ D' v = { U with k := U.k + 1, sus := some { f with cs := f.cs ++ [(D', .event v)] } } := by unfold Part.event; rw [hs]
    have ne : ¬ Ended f.cs := fun q => o.ended.1 q
    have hv' : f.G.I.dated W D D' = [(D', v)] := by rw [o.made]; exact hv
    rw [e]
    refine ⟨h.same, h.inside, ⟨h.birth.1, h.birth.2.1, h.birth.2.2.trans h1.le⟩, hk, ?_, h.saved, fun q => (Option.some_ne_none _ q).elim, fun f' hf' => ?_⟩
    · have := h.right; unfold Part.stop at *; rw [hs] at this; exact this
    · obtain rfl := Option.some.inj hf'
      refine ⟨a, o.age, ⟨o.stop.1, o.stop.2.trans h1.le⟩, o.pos, o.made, Right.push o.right h1.le h2 rfl hv' (fun q => (ne q).elim) (fun q => by cases q) (fun q => by cases q), ⟨fun c hc => ?_, ?_⟩, ?_⟩
      · rcases List.mem_append.1 hc with hc | hc
        · exact o.once.1 c hc
        · rw [List.mem_singleton.1 hc]; intro q; cases q
      · show List.countP _ (f.cs ++ _) ≤ 1 ∧ (_ → List.countP _ (f.cs ++ _) = 0)
        rw [count_finish]; exact ⟨o.once.2.1, o.once.2.2⟩
      · show Ended (f.cs ++ _) ↔ _
        rw [ended_push]; exact ⟨fun q => (by cases q), fun q => q.elim⟩
  | none =>
    obtain ⟨y1, y2, y3, y4⟩ := h.young hs
    have ne : ¬ Ended U.cs := fun q => (y3 q).1
    obtain ⟨V, hV⟩ : ∃ V : Part, V = { U with cs := U.cs ++ [(D', .event v)], k := U.k + 1 } := ⟨_, rfl⟩
    have e : U.event (paper u) τ D' v = if (paper u).expire V.age V.G.x then V.suspend τ D' else V := by rw [hV]; unfold Part.event; simp only [hs]
    have r : (⟨U.G, U.cs ++ [(D', .event v)], D'⟩ : Life).Right W := by
      have := h.right; unfold Part.stop at this; rw [hs] at this
      exact Right.push this h1.le h2 rfl hv (fun q => (ne q).elim) (fun q => by cases q) (fun q => by cases q)
    have age : V.age = U.age + 1 := by rw [hV]; unfold Part.age; rw [evs_push, List.length_append]; rfl
    have hV1 : V.G = U.G ∧ V.cs = U.cs ++ [(D', .event v)] ∧ V.k = U.k + 1 ∧ V.sus = none := by rw [hV]; exact ⟨rfl, rfl, rfl, hs⟩
    obtain ⟨g1, g2, g3, g4⟩ := hV1
    have ne' : ¬ Ended V.cs := by rw [g2, ended_push]; intro q; cases q
    have sv : last V.G V.cs ≤ τ ∧ V.G.I.own W (last V.G V.cs) τ = [] := by rw [g2, last_event, g1]; exact h.saved
    rw [e]
    split_ifs with hx
    · have hx' : V.age = u * V.G.x := by simpa [paper] using hx
      obtain ⟨f, f1, f2, f3⟩ := old_new (u := u) (U := V) (τ := τ) (D := D') hW (by rw [g1, g2]; exact r) (by rw [g1]; exact ⟨h.birth.2.1, h.birth.2.2.trans h1.le⟩) (by rw [g1, ← hk]; omega) ⟨by omega, hx'.le⟩
      refine ⟨by show V.G.N = _ ∧ V.G.sd = _ ∧ V.G.I.g = _ ∧ V.G.I.a = _ ∧ V.G.I.b = _; rw [g1]; exact h.same, by show _ ≤ V.G.I.d ∧ V.G.I.d ≤ V.G.I.e ∧ V.G.I.e ≤ _; rw [g1]; exact h.inside, ⟨h.birth.1.trans (by show _ ≤ V.G.I.D₀; rw [g1]), by show V.G.I.D₀ ≤ _; rw [g1]; exact h.birth.2.1, h.birth.2.2.trans h1.le⟩, by show V.k = (V.G.I.own W τ D').length; rw [g3, g1]; exact hk, ?_, sv, fun q => (by rw [f1] at q; cases q), fun f' hf' => ?_⟩
      · unfold Part.stop; rw [f1]; show (⟨V.G, V.cs, f.stop⟩ : Life).Right W; rw [f2, g1, g2]; exact r
      · rw [f1] at hf'; obtain rfl := Option.some.inj hf'
        exact ⟨ne', ⟨f3.age, f3.stop, f3.pos, f3.made, f3.right, f3.once, f3.ended⟩⟩
    · have hx' : V.age ≠ u * V.G.x := by simpa [paper] using hx
      rw [g1, age] at hx'
      refine ⟨by rw [g1]; exact h.same, by rw [g1]; exact h.inside, by rw [g1]; exact ⟨h.birth.1, h.birth.2.1, h.birth.2.2.trans h1.le⟩, by rw [g3, g1]; exact hk, ?_, sv, fun _ => ?_, fun f' hf' => by rw [g4] at hf'; cases hf'⟩
      · unfold Part.stop; rw [g4]; show (⟨V.G, V.cs, D'⟩ : Life).Right W; rw [g1, g2]; exact r
      · rw [age, g1, g3]
        exact ⟨by omega, fun q => (by rcases q with q | q; exacts [by omega, q.elim]), fun q => (ne' q).elim, fun q => q.elim⟩

/-- "Units without events have nothing to do": line 1 of *Save* does not concern them. -/
theorem finish_calm (h : Fit u W G τ D False U) (hk : U.k = 0) : U.finish (paper u) τ D = U := by
  have hs : U.sus = none := by
    cases hs : U.sus with
    | none => rfl
    | some f =>
      obtain ⟨-, o⟩ := h.old f hs
      have := h.k; rw [hk, Place.own_split o.stop.1 o.stop.2, List.length_append] at this
      have := o.pos; omega
  have y := (h.young hs).2.1 (Or.inl hk)
  have e : ¬ (U.sus.isNone ∧ (paper u).tired U.age U.G.x) := by rintro ⟨-, q⟩; simp only [paper, decide_eq_true_eq] at q; omega
  unfold Part.finish; rw [ite_eq_right e]; simp [hs, hk]

/-- *Save*, lines 1 to 4, for one unit. -/
theorem Fit.finish (hW : W.Ok b) (h : Fit u W G τ D False U) : Fit u W G τ D True (U.finish (paper u) τ D) := by
  rcases Nat.eq_zero_or_pos U.k with hk | hk
  · rw [finish_calm h hk]
    refine ⟨h.same, h.inside, h.birth, h.k, h.right, h.saved, fun hs => ?_, fun f hf => ?_⟩
    · obtain ⟨y1, y2, y3, y4⟩ := h.young hs
      exact ⟨y1, fun _ => y2 (Or.inl hk), fun q => (y3 q).1.elim, fun _ q => by omega⟩
    · obtain ⟨-, o⟩ := h.old f hf
      have := h.k; rw [hk, Place.own_split o.stop.1 o.stop.2, List.length_append] at this
      have := o.pos; omega
  have hk' := hk; rw [h.k] at hk'
  have le : D ≤ W.es.length := by
    cases hs : U.sus with
    | none => have := h.right; unfold Part.stop at this; rw [hs] at this; exact this.span.2
    | some f => exact (h.old f hs).2.right.span.2
  -- a suspended unit gets the command for its structure
  have key : ∀ (V : Part) (f : Fix), V.sus = some f → ¬ Ended V.cs → Old u W τ D False V f → Old u W τ D True { V with sus := some { f with cs := f.cs ++ [(D, .finish)] } } { f with cs := f.cs ++ [(D, .finish)] } := fun V f hf _ o => by
    refine ⟨o.age, o.stop, o.pos, o.made, Right.push o.right le_rfl le rfl (Place.dated_birth _ _) (fun q => (o.ended.1 q).elim) (fun q => by cases q) (fun _ => ?_), ⟨fun c hc => ?_, ?_⟩, ?_⟩
    · have e : last f.G f.cs = τ := by
        unfold last Life.saved
        rw [List.take_length, List.filter_eq_nil_iff.2 fun c hc => by
          have := o.once.1 c hc
          rcases c with ⟨d, c⟩; cases c <;> simp_all [Cmd.isRenew]]
        rw [o.made]; rfl
      rw [e]
      have : f.G.I.own W τ D = V.G.I.own W τ D := by rw [o.made]; rfl
      rw [this, Place.own_split o.stop.1 o.stop.2, List.length_append]; have := o.pos; omega
    · rcases List.mem_append.1 hc with hc | hc
      · exact o.once.1 c hc
      · rw [List.mem_singleton.1 hc]; intro q; cases q
    · show List.countP _ (f.cs ++ _) ≤ 1 ∧ (_ → List.countP _ (f.cs ++ _) = 0)
      rw [count_finish, o.once.2.2 not_false]; exact ⟨le_rfl, fun q => (q trivial).elim⟩
    · show Ended (f.cs ++ _) ↔ _
      rw [ended_push]; simp
  cases hs : U.sus with
  | some f =>
    obtain ⟨a, o⟩ := h.old f hs
    have e : U.finish (paper u) τ D = { U with sus := some { f with cs := f.cs ++ [(D, .finish)] } } := by unfold Part.finish; simp [hs]
    rw [e]
    refine ⟨h.same, h.inside, h.birth, h.k, ?_, h.saved, fun q => (Option.some_ne_none _ q).elim, fun f' hf' => ?_⟩
    · have := h.right; unfold Part.stop at *; rw [hs] at this; exact this
    · obtain rfl := Option.some.inj hf'; exact ⟨a, key U f hs a o⟩
  | none =>
    obtain ⟨y1, y2, y3, y4⟩ := h.young hs
    have ne : ¬ Ended U.cs := fun q => (y3 q).1
    have r : (⟨U.G, U.cs, D⟩ : Life).Right W := by have := h.right; unfold Part.stop at this; rwa [hs] at this
    by_cases ht : u * U.G.x ≤ 2 * U.age
    · obtain ⟨f, f1, f2, f3⟩ := old_new (u := u) (τ := τ) hW r h.birth.2 hk' ⟨ht, y1.le⟩
      have e : U.finish (paper u) τ D = { U.suspend τ D with sus := some { f with cs := f.cs ++ [(D, .finish)] } } := by
        unfold Part.finish; rw [ite_eq_left ⟨by rw [hs]; rfl, by simpa [paper] using ht⟩]; simp only [f1]
      rw [e]
      have f3' : Old u W τ D False (U.suspend τ D) f := ⟨f3.age, f3.stop, f3.pos, f3.made, f3.right, f3.once, f3.ended⟩
      refine ⟨h.same, h.inside, h.birth, h.k, ?_, h.saved, fun q => (Option.some_ne_none _ q).elim, fun f' hf' => ?_⟩
      · show (⟨U.G, U.cs, f.stop⟩ : Life).Right W; rw [f2]; exact r
      · obtain rfl := Option.some.inj hf'; exact ⟨ne, key (U.suspend τ D) f f1 ne f3'⟩
    · have e : U.finish (paper u) τ D = { U with cs := U.cs ++ [(D, .finish)] } := by
        unfold Part.finish; rw [ite_eq_right (by rintro ⟨-, q⟩; exact ht (by simpa [paper] using q))]; simp [hs, hk.ne']
      rw [e]
      have a' : ({ U with cs := U.cs ++ [(D, .finish)] } : Part).age = U.age := by unfold Part.age; rw [evs_push]; simp [Cmd.event?]
      refine ⟨h.same, h.inside, h.birth, h.k, ?_, by show last U.G (U.cs ++ _) ≤ τ ∧ U.G.I.own W (last U.G (U.cs ++ _)) τ = []; rw [last_finish]; exact h.saved, fun _ => ?_, fun f hf => ?_⟩
      · unfold Part.stop; simp only [hs]
        refine Right.push r le_rfl le rfl (Place.dated_birth _ _) (fun q => (ne q).elim) (fun q => by cases q) (fun _ => ?_)
        rw [Place.own_split h.saved.1 h.birth.2.2, List.length_append]; omega
      · rw [a']
        exact ⟨y1, fun _ => by show 2 * U.age < u * U.G.x; omega, fun _ => ⟨trivial, hk⟩, fun _ _ => List.getLast?_concat⟩
      · have hf : U.sus = some f := hf
        rw [hs] at hf; cases hf

/-- *Save*, lines 6 and 7, for a unit that is not suspended: afterwards it has the desk of the new save. -/
theorem Fit.renew (h : Fit u W G τ D True U) (hs : U.sus = none) : Fit u W G D D False (U.renew D) := by
  obtain ⟨y1, y2, y3, y4⟩ := h.young hs
  have r : (⟨U.G, U.cs, D⟩ : Life).Right W := by have := h.right; unfold Part.stop at this; rwa [hs] at this
  have y := y2 (Or.inr trivial)
  have z : U.G.I.own W D D = [] := (own_flat le_rfl).1 (Place.dated_birth _ _)
  have b' : G.I.D₀ ≤ U.G.I.D₀ ∧ U.G.I.D₀ ≤ D ∧ D ≤ D := ⟨h.birth.1, h.birth.2.1.trans h.birth.2.2, le_rfl⟩
  unfold Part.renew
  split_ifs with hk
  · refine ⟨h.same, h.inside, b', by rw [z, hk]; rfl, h.right, ⟨h.saved.1.trans h.birth.2.2, ?_⟩, fun _ => ⟨y1, fun _ => y, fun q => ?_, fun q => q.elim⟩, fun f hf => by rw [hs] at hf; cases hf⟩
    · rw [Place.own_split h.saved.1 h.birth.2.2, h.saved.2, List.nil_append]
      exact List.length_eq_zero_iff.1 (by rw [← h.k, hk])
    · have := (y3 q).2; omega
  · have en := y4 trivial (Nat.pos_of_ne_zero hk)
    have a' : ({ U with cs := U.cs ++ [(D, .renew)], k := 0 } : Part).age = U.age := by unfold Part.age; rw [evs_push]; simp [Cmd.event?]
    have l : last U.G (U.cs ++ [(D, .renew)]) = D := by rw [last_push]; rfl
    refine ⟨h.same, h.inside, b', by rw [z]; rfl, ?_, ?_, fun _ => ?_, fun f hf => ?_⟩
    · unfold Part.stop; simp only [hs]
      exact Right.push r le_rfl r.span.2 rfl (Place.dated_birth _ _) (fun _ => rfl) (fun _ => en) (fun q => by cases q)
    · show last U.G (U.cs ++ _) ≤ D ∧ U.G.I.own W (last U.G (U.cs ++ _)) D = []
      rw [l]; exact ⟨le_rfl, z⟩
    · rw [a']; exact ⟨y1, fun _ => y, fun q => (by cases ended_push.1 q), fun q => q.elim⟩
    · have hf : U.sus = some f := hf
      rw [hs] at hf; cases hf

end RangeLIS.Short.Clock
