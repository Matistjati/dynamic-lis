import RangeLIS.Short.CalcWay

/-!
# Short proof, thm:calc: a pair between two paths, and the questions

**Paper:** `sec:calc-helper`, "*Points*".

* `MidOk`: a pair with two right neighbours; `low_high`, `mid_step`: "For one depth the intervals at a cut form an ordered list.  For, the names that have a profile at this cut are a suffix of the order. So if a middle pair has one, then so have all solved pairs above it."
* `quest_ok`: a question about an interval or a point between the neighbours is right; `quest_before`: the list is ordered.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Calcul

open RangeLIS.Curve (Piece Screen)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Store (Splits)

/-- The environment of the program in the situation `At`. -/
def envOf {τ : Type} (T : Trio τ) (n : ℕ) (C : Calc) (W : Truth) (K : Desk τ) (X : Parts) (u D dep : ℕ) : Env τ := ⟨T, n, C.toCalcData, C.I.d, C.I.e, K, X, (C.I.own W u D).length, dep⟩

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {T : Trio τ} {dep : ℕ}

variable (C W X D) in
/-- **A right pair to solve**, after `ψ` rounds. -/
structure MidOk (ψ : ℕ) (m : Mid) : Prop where
  name : C.fst C.t ≤ m.i ∧ m.i ≤ C.i₁
  fin : C.I.d ≤ m.z ∧ m.z ≤ C.I.e
  lo : ∀ w ∈ m.lo, WayOk C W X D w ∧ w.i ≤ m.i ∧ w.z ≤ m.z
  up : ∀ w ∈ m.up, WayOk C W X D w ∧ m.i ≤ w.i ∧ m.z ≤ w.z
  loss : Loss C W X D ψ m.lo m.up

/-- The order of the pairs of one depth. -/
def Mid.Before (m m' : Mid) : Prop := (m.i ≤ m'.i ∧ m.z ≤ m'.z) ∧ ∃ v ∈ m.up, ∃ w ∈ m'.lo, v.i ≤ w.i ∧ v.z ≤ w.z

theorem loAt_eq {m : Mid} {c : ℕ} {r : Rep} (h : m.loAt c = some r) : ∃ w ∈ m.lo, w.at_ c = some r := by
  unfold Mid.loAt at h; obtain ⟨w, h1, h2⟩ := Option.bind_eq_some_iff.1 h; exact ⟨w, h1, h2⟩
theorem upAt_eq {m : Mid} {c : ℕ} {r : Rep} (h : m.upAt c = some r) : ∃ w ∈ m.up, w.at_ c = some r := by
  unfold Mid.upAt at h; obtain ⟨w, h1, h2⟩ := Option.bind_eq_some_iff.1 h; exact ⟨w, h1, h2⟩

local notation "EE" => envOf T n C W K X u D dep

theorem low_end {m : Mid} : m.low EE C.t = m.z := if_pos rfl
theorem high_end {m : Mid} : m.high EE C.t = m.z := if_pos rfl
theorem low_cut {m : Mid} {c : ℕ} (hc : c < C.t) : m.low EE c = siteLo C (m.loAt c) := if_neg (show ¬ c = C.t by omega)
theorem high_cut {m : Mid} {c : ℕ} (hc : c < C.t) : m.high EE c = siteHi C (m.upAt c) := if_neg (show ¬ c = C.t by omega)

variable {ψ : ℕ} {m m' : Mid}

/-- The lower neighbour's path is not above the interval. -/
theorem lo_le (h : MidOk C W X D ψ m) {w : Way} (hw : w ∈ m.lo) {c : ℕ} (hc : c ≤ C.t) (a : C.fst c ≤ w.i) : w.out C.t c ≤ m.low EE c := by
  obtain ⟨w1, w2, w3⟩ := h.lo w hw
  by_cases e : c = C.t
  · subst e; rw [low_end]; unfold Way.out; rw [if_pos rfl]; exact w3
  · obtain ⟨r, e', -⟩ := w1.on c (by omega) a
    rw [low_cut (by omega), (w1.rep (by omega) e').2.2.2.2]
    have : m.loAt c = some r := by unfold Mid.loAt; rw [hw]; exact e'
    rw [this]; exact le_rfl

theorem le_up (h : MidOk C W X D ψ m) {w : Way} (hw : w ∈ m.up) {c : ℕ} (hc : c ≤ C.t) (a : C.fst c ≤ w.i) : m.high EE c ≤ w.out C.t c := by
  obtain ⟨w1, w2, w3⟩ := h.up w hw
  by_cases e : c = C.t
  · subst e; rw [high_end]; unfold Way.out; rw [if_pos rfl]; exact w3
  · obtain ⟨r, e', -⟩ := w1.on c (by omega) a
    rw [high_cut (by omega), (w1.rep (by omega) e').2.2.2.2]
    have : m.upAt c = some r := by unfold Mid.upAt; rw [hw]; exact e'
    rw [this]; exact le_rfl

/-- The solved pair of the lower neighbour in the group `c + 1`. -/
theorem lo_rep (h : MidOk C W X D ψ m) {c : ℕ} (hc : c < C.t) {r : Rep} (hr : r ∈ m.loAt c) : ∃ w ∈ m.lo, C.fst c ≤ w.i ∧ RepOk C W (X.group (c + 1)) D (c + 1) r ∧ r.i = w.i ∧ r.i ≤ m.i ∧ r.z = w.out C.t (c + 1) ∧ w.out C.t c = r.x := by
  obtain ⟨w, hw, e⟩ := loAt_eq hr
  obtain ⟨w1, w2, -⟩ := h.lo w hw
  obtain ⟨a, b, c, d, e⟩ := w1.rep hc e
  exact ⟨w, hw, a, b, c, by omega, d, e⟩
theorem up_rep (h : MidOk C W X D ψ m) {c : ℕ} (hc : c < C.t) {r : Rep} (hr : r ∈ m.upAt c) : ∃ w ∈ m.up, C.fst c ≤ w.i ∧ RepOk C W (X.group (c + 1)) D (c + 1) r ∧ r.i = w.i ∧ m.i ≤ r.i ∧ r.z = w.out C.t (c + 1) ∧ w.out C.t c = r.x := by
  obtain ⟨w, hw, e⟩ := upAt_eq hr
  obtain ⟨w1, w2, -⟩ := h.up w hw
  obtain ⟨a, b, c, d, e⟩ := w1.rep hc e
  exact ⟨w, hw, a, b, c, by omega, d, e⟩

/-- **The interval** at each cut is not empty and lies in the range. -/
theorem low_high (A : At b n ω κ cφ cρ C W K X u D src) (h : MidOk C W X D ψ m) {c : ℕ} (hc : c ≤ C.t) : C.I.d ≤ m.low EE c ∧ m.low EE c ≤ m.high EE c ∧ m.high EE c ≤ C.I.e := by
  by_cases e : c = C.t
  · subst e; rw [low_end, high_end]; exact ⟨h.fin.1, le_rfl, h.fin.2⟩
  have hc : c < C.t := by omega
  rw [low_cut hc, high_cut hc]
  have R := Grp.range_ok A
  cases e1 : m.loAt c with
  | none =>
    cases e2 : m.upAt c with
    | none => exact ⟨le_rfl, R.2.1, le_rfl⟩
    | some r' =>
      obtain ⟨-, -, -, k, -⟩ := up_rep h hc e2
      exact ⟨le_rfl, (rep_site k).1, (rep_site k).2⟩
  | some r =>
    obtain ⟨v, hv, a, k, -, -, -, o⟩ := lo_rep h hc e1
    cases e2 : m.upAt c with
    | none => exact ⟨(rep_site k).1, (rep_site k).2, le_rfl⟩
    | some r' =>
      obtain ⟨w, hw, a', k', -, -, -, o'⟩ := up_rep h hc e2
      refine ⟨(rep_site k).1, ?_, (rep_site k').2⟩
      show r.x ≤ r'.x
      rw [← o, ← o']
      obtain ⟨v1, v2, v3⟩ := h.lo v hv
      obtain ⟨w1, w2, w3⟩ := h.up w hw
      exact way_mono A v1 w1 (by omega) (by omega) (by omega) a

/-- **The intervals of one depth are ordered** at each cut that the first pair has. -/
theorem mid_step (A : At b n ω κ cφ cρ C W K X u D src) (h : MidOk C W X D ψ m) (h' : MidOk C W X D ψ m') (o : m.Before m') {c : ℕ} (hc : c ≤ C.t) (a : C.fst c ≤ m.i) : m.high EE c ≤ m'.low EE c := by
  obtain ⟨-, v, hv, w, hw, o1, o2⟩ := o
  obtain ⟨v1, v2, -⟩ := h.up v hv
  obtain ⟨w1, w2, -⟩ := h'.lo w hw
  exact (le_up h hv hc (by omega)).trans ((way_mono A v1 w1 o1 o2 hc (by omega)).trans (lo_le h' hw hc (by omega)))

/-- **A question between the neighbours is right.** -/
theorem quest_ok (A : At b n ω κ cφ cρ C W K X u D src) (h : MidOk C W X D ψ m) (hψ : 4 * ψ ≤ L W.n ^ 3) {c : ℕ} (hc : c < C.t) (a : C.fst c ≤ m.i) {z₁ z₂ : ℤ} (hz : m.low EE (c + 1) ≤ z₁ ∧ z₁ ≤ z₂ ∧ z₂ ≤ m.high EE (c + 1)) {P : List Piece}
    (hP : Splits (fun x => C.F D c m.i x - C.F u c m.i x) (m.high EE c) (m.low EE c) P) : (⟨m.i, z₁, z₂, m.loAt c, m.upAt c, P⟩ : Quest).Ok C W (X.group (c + 1)) D (c + 1) u := by
  classical
  have B := low_high (T := T) (dep := dep) A h (c := c + 1) (by omega)
  have l1 : ∀ r ∈ m.loAt c, RepOk C W (X.group (c + 1)) D (c + 1) r ∧ r.i ≤ m.i ∧ r.z ≤ z₁ := fun r hr => by
    obtain ⟨w, hw, a', k, k1, k2, k3, -⟩ := lo_rep h hc hr
    refine ⟨k, k2, k3.le.trans ((lo_le h hw (by omega) ((A.calc_.suffix.1 c hc).trans a')).trans hz.1)⟩
  have l2 : ∀ r ∈ m.upAt c, RepOk C W (X.group (c + 1)) D (c + 1) r ∧ m.i ≤ r.i ∧ z₂ ≤ r.z := fun r hr => by
    obtain ⟨w, hw, a', k, k1, k2, k3, -⟩ := up_rep h hc hr
    refine ⟨k, k2, hz.2.2.trans ((le_up h hw (by omega) ((A.calc_.suffix.1 c hc).trans a')).trans k3.ge)⟩
  refine ⟨⟨⟨a, h.name.2⟩, B.1.trans hz.1, hz.2.1, hz.2.2.trans B.2.2⟩, l1, l2, ?_, fun j τ ls e e' hz' => ?_⟩
  · have hP := hP
    rw [low_cut hc, high_cut hc] at hP
    exact hP
  · obtain ⟨z, z1, z2, z3⟩ := hz'
    refine most_ok (h.loss c hc) hψ e e' z3 (fun r hr => (l1 r hr).2.2.trans z1) (fun r hr => z2.trans (l2 r hr).2.2) _ fun x hx => ?_
    exact of_decide_eq_true hx

/-- **The list of questions is ordered.** -/
theorem quest_before (A : At b n ω κ cφ cρ C W K X u D src) (h : MidOk C W X D ψ m) (h' : MidOk C W X D ψ m') (o : m.Before m') {c : ℕ} (hc : c < C.t) (a : C.fst c ≤ m.i) {z₁ z₂ z₁' z₂' : ℤ} (hz : z₂ ≤ m.high EE (c + 1)) (hz' : m'.low EE (c + 1) ≤ z₁')
    (P P' : List Piece) : Quest.Before ⟨m.i, z₁, z₂, m.loAt c, m.upAt c, P⟩ ⟨m'.i, z₁', z₂', m'.loAt c, m'.upAt c, P'⟩ := by
  have a1 := (A.calc_.suffix.1 c hc).trans a
  refine ⟨o.1.1, hz.trans ((mid_step A h h' o (by omega) a1).trans hz'), ?_⟩
  obtain ⟨-, v, hv, w, hw, o1, o2⟩ := o
  obtain ⟨v1, v2, -⟩ := h.up v hv
  obtain ⟨w1, w2, -⟩ := h'.lo w hw
  obtain ⟨r, e, -⟩ := v1.on c hc (by omega)
  obtain ⟨r', e', -⟩ := w1.on c hc (by omega)
  obtain ⟨-, k1, k2, k3, k4⟩ := v1.rep hc e
  obtain ⟨-, k1', k2', k3', k4'⟩ := w1.rep hc e'
  refine ⟨r, ?_, r', ?_, by omega, ?_, ?_⟩
  · show m.upAt c = some r; unfold Mid.upAt; rw [hv]; exact e
  · show m'.loAt c = some r'; unfold Mid.loAt; rw [hw]; exact e'
  · rw [k3, k3']; exact way_mono A v1 w1 o1 o2 (by omega) (by omega)
  · rw [← k4, ← k4']; exact way_mono A v1 w1 o1 o2 (by omega) (by omega)

end

end RangeLIS.Short.Calcul
