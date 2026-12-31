import RangeLIS.Short.ClockRight

/-!
# Short proof, the clock: what is true of one unit at each moment

**Paper:** `sec:periods`, `lem:suspend`.

| words of the text | here |
|---|---|
| "at each date every present calculation has the desk of the last save" | `Fit.saved`: no event has concerned the unit between its own last `renew` and the save `τ` |
| "It is used only until its age is `u x`" | `Fit.young`, `Old.age` |
| "Its age is at least `u x / 2`" | `Old.age` |
| "paid by these `k ≥ 1` events: if there was none, the unit would have been suspended at the save before" | `Old.pos`; the reason is `Fit.young`: with `k = 0` the age is below `u x / 2` |
| "a unit that reaches the age `u x` at this event is already suspended when the save begins, and its date `τ₀` is that of the old save" | `Old.made`, with `τ` until the command `renew` |
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

/-- What is given to the structure for the date `τ`. -/
noncomputable def setBack (W : Truth) (G : Given) (τ : ℕ) : Given := { G with I := { G.I with D₀ := τ }, Z := ptsOf W G.I τ }

/-- **A suspended unit** at the date `D`; `fin`: the save has begun. -/
structure Old (u : ℕ) (W : Truth) (τ D : ℕ) (fin : Prop) (U : Part) (f : Fix) : Prop where
  age : u * U.G.x ≤ 2 * U.age ∧ U.age ≤ u * U.G.x
  stop : τ ≤ f.stop ∧ f.stop ≤ D
  pos : 0 < (U.G.I.own W τ f.stop).length
  made : f.G = setBack W U.G τ
  right : (⟨f.G, f.cs, D⟩ : Life).Right W
  once : (∀ c ∈ f.cs, c.2 ≠ .renew) ∧ (f.cs.countP fun c => c.2.isFinish) ≤ 1 ∧ (¬ fin → (f.cs.countP fun c => c.2.isFinish) = 0)
  ended : Ended f.cs ↔ fin

/-- The date until which the unit itself is told what happens. -/
def Part.stop (U : Part) (D : ℕ) : ℕ := match U.sus with
  | some f => f.stop
  | none => D

/-- **A unit** of the group `G` at the date `D`, after the save `τ`. -/
structure Fit (u : ℕ) (W : Truth) (G : Given) (τ D : ℕ) (fin : Prop) (U : Part) : Prop where
  same : U.G.N = G.N ∧ U.G.sd = G.sd ∧ U.G.I.g = G.I.g ∧ U.G.I.a = G.I.a ∧ U.G.I.b = G.I.b
  inside : G.I.d ≤ U.G.I.d ∧ U.G.I.d ≤ U.G.I.e ∧ U.G.I.e ≤ G.I.e
  birth : G.I.D₀ ≤ U.G.I.D₀ ∧ U.G.I.D₀ ≤ τ ∧ τ ≤ D
  k : U.k = (U.G.I.own W τ D).length
  right : (⟨U.G, U.cs, U.stop D⟩ : Life).Right W
  saved : last U.G U.cs ≤ τ ∧ U.G.I.own W (last U.G U.cs) τ = []
  young : U.sus = none → U.age < u * U.G.x ∧ (U.k = 0 ∨ fin → 2 * U.age < u * U.G.x) ∧ (Ended U.cs → fin ∧ 0 < U.k) ∧ (fin → 0 < U.k → U.cs.getLast? = some (D, .finish))
  old : ∀ f, U.sus = some f → ¬ Ended U.cs ∧ Old u W τ D fin U f

variable {u b : ℕ} {W : Truth} {G : Given} {τ D D' : ℕ} {fin : Prop} {U : Part} {v : Ev}

theorem age_eq (h : (⟨U.G, U.cs, D⟩ : Life).Right W) : U.age = (U.G.I.own W U.G.I.D₀ D).length := by
  unfold Part.age; rw [Right.evs h]; exact Place.dated_len h.span.1

/-- A new unit. -/
theorem fit_new (hu : 1 ≤ u) (κ : Kind) {H : Given} (same : H.N = G.N ∧ H.sd = G.sd ∧ H.I.g = G.I.g ∧ H.I.a = G.I.a ∧ H.I.b = G.I.b)
    (inside : G.I.d ≤ H.I.d ∧ H.I.d ≤ H.I.e ∧ H.I.e ≤ G.I.e) (hD : H.I.D₀ = D) (h0 : G.I.D₀ ≤ D) (h1 : D ≤ W.es.length) (hx : 1 ≤ H.x) (hs : H.sd = W.seed) (hp : G.I.Ok W)
    (hl : H.Z = ptsOf W H.I D)
    (hq : (∀ v ∈ H.src, (H.I.a ≤ v.1 ∧ v.1 ≤ H.I.b) ∧ H.I.d ≤ v.2 ∧ v.2 ≤ H.I.e) ∧ H.src.Pairwise fun v v' => v.2 < v'.2 ∧ v'.1 ≤ v.1)
    (hw : 2 * H.N.g * H.src.length ≤ H.N.S) : Fit u W G D D False ⟨κ, H, [], 0, none⟩ where
  same := same
  inside := inside
  birth := ⟨by rw [hD]; exact h0, hD.le, le_rfl⟩
  k := ((List.length_eq_zero_iff.2 ((own_flat le_rfl).1 (Place.dated_birth H.I D)))).symm
  right := by
    have hp' : H.I.Ok W := ⟨by rw [same.2.2.2.1, same.2.2.2.2]; exact hp.slab, ⟨hp.labels.1.trans inside.1, inside.2.1, inside.2.2.trans hp.labels.2.2⟩, by rw [hD]; exact h1⟩
    have := right_told (now := D) hs hp' (by rw [hD]; exact hl) hq hw hD.le h1
    rwa [hD, Place.dated_birth] at this
  saved := by
    show last H [] ≤ D ∧ H.I.own W (last H []) D = []
    rw [last_nil, hD]; exact ⟨le_rfl, (own_flat le_rfl).1 (Place.dated_birth H.I D)⟩
  young _ := by
    have : 0 < u * H.x := Nat.mul_pos hu hx
    exact ⟨this, fun _ => this, fun h => (not_ended_nil h).elim, fun h => h.elim⟩
  old f h := by cases h

/-- **Nothing concerns the unit** until the date `D'`. -/
theorem Fit.wait (h : Fit u W G τ D False U) (h1 : D ≤ D') (h2 : D' ≤ W.es.length) (h3 : U.G.I.own W D D' = []) : Fit u W G τ D' False U where
  same := h.same
  inside := h.inside
  birth := ⟨h.birth.1, h.birth.2.1, h.birth.2.2.trans h1⟩
  k := by rw [Place.own_split h.birth.2.2 h1, h3, List.append_nil]; exact h.k
  right := by
    have := h.right
    unfold Part.stop at *
    cases hs : U.sus with
    | none => rw [hs] at this; exact Right.wait this h1 h2 ((own_flat h1).2 h3)
    | some f => rw [hs] at this; exact this
  saved := h.saved
  young hs := ⟨(h.young hs).1, (h.young hs).2.1, (h.young hs).2.2.1, fun q => q.elim⟩
  old f hf := by
    obtain ⟨a, o⟩ := h.old f hf
    refine ⟨a, o.age, ⟨o.stop.1, o.stop.2.trans h1⟩, o.pos, o.made, Right.wait o.right h1 h2 ?_, o.once, o.ended⟩
    rw [o.made]; exact (own_flat h1).2 h3

/-- The structure of lem:fixed at the moment of a suspension. -/
theorem old_new (hW : W.Ok b) (h : (⟨U.G, U.cs, D⟩ : Life).Right W) (hτ : U.G.I.D₀ ≤ τ ∧ τ ≤ D) (hn : 0 < (U.G.I.own W τ D).length) (ha : u * U.G.x ≤ 2 * U.age ∧ U.age ≤ u * U.G.x) :
    ∃ f, (U.suspend τ D).sus = some f ∧ f.stop = D ∧ Old u W τ D False U f := by
  have e : evs U.cs = U.G.I.dated W U.G.I.D₀ τ ++ U.G.I.dated W τ D := by rw [Right.evs h]; exact Place.dated_cut hτ.1 hτ.2
  have e1 : (evs U.cs).filter (fun v => decide (v.1 ≤ τ)) = U.G.I.dated W U.G.I.D₀ τ := by
    rw [e, List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil]
    · intro v hv; have := (Place.dated_in hv).1; simp; omega
    · intro v hv; have := (Place.dated_in hv).2; simp; omega
  have e2 : (evs U.cs).filter (fun v => decide (τ < v.1)) = U.G.I.dated W τ D := by
    rw [e, List.filter_append, List.filter_eq_nil_iff.2, List.filter_eq_self.2, List.nil_append]
    · intro v hv; have := (Place.dated_in hv).1; simp; omega
    · intro v hv; have := (Place.dated_in hv).2; simp; omega
  have hG : ({ U.G with I := { U.G.I with D₀ := τ }, Z := after U.G.Z ((evs U.cs).filter fun v => decide (v.1 ≤ τ)) } : Given) = setBack W U.G τ := by
    unfold setBack; rw [e1, h.list, after_dated hW hτ.1]
  refine ⟨_, rfl, rfl, ha, ⟨hτ.2, le_rfl⟩, hn, hG, ?_, ?_, ?_⟩
  · rw [hG, e2]
    exact right_told (G := setBack W U.G τ) h.seed ⟨h.place.slab, h.place.labels, hτ.2.trans h.span.2⟩ rfl h.srcs h.few hτ.2 h.span.2
  · refine ⟨fun c hc => ?_, ?_⟩
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hc; intro h; cases h
    · have : ∀ vs, (told vs).countP (fun c => c.2.isFinish) = 0 := fun vs => by
        rw [List.countP_eq_zero]; intro c hc; obtain ⟨v, -, rfl⟩ := List.mem_map.1 hc; simp [Cmd.isFinish]
      exact ⟨by rw [this]; omega, fun _ => this _⟩
  · exact ⟨fun h => (told_not_ended _ h).elim, fun h => h.elim⟩

theorem last_event {cs : List (ℕ × Cmd)} : last U.G (cs ++ [(D, .event v)]) = last U.G cs := by rw [last_push]; rfl
theorem last_finish {cs : List (ℕ × Cmd)} : last U.G (cs ++ [(D, .finish)]) = last U.G cs := by rw [last_push]; rfl

end RangeLIS.Short.Clock
