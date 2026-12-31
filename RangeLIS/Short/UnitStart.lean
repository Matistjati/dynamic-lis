import RangeLIS.Short.UnitFine

/-!
# Short proof, units, part 17: the starting legs

**Paper:** `sec:sizes`, *Starting units*.  **`start_legs`**.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open Steps
open RangeLIS.Curve.Ind (Place Truth)

variable {b h k u t τ D ω K : ℕ} {W : Truth} {r : Life} {E : Env} {G : Given} {A : Makers} {P : Part} {fin : Prop}

open Classical in
/-- The starting unit, at the dates of the group. -/
theorem legs_at (hW : W.Ok b) (d : Dates W P (P.work D) τ D fin) (hg : ∃ D₀ Z x, (P.work D).G = { G with I := { G.I with D₀ := D₀ }, Z := Z, x := x }) (hk : P.k = (G.I.own W τ D).length) (h1 : 1 ≤ ω) (h2 : 1 ≤ K) {cF cR : ℕ}
    (e1 : cF ≤ G.N.g) (e2 : cR ≤ G.N.g ^ 2) {s : Side}
    (S : let r := P.work D; let m := r.cs.length; let e := (r.G.I.own W (r.saved m) (r.date m)).length
      s.Good (legShape r.G.I r.G.src r.G.i₀) (legsAt W r.G.I r.G.src r.G.i₀ (r.saved m)) (legsAt W r.G.I r.G.src r.G.i₀ (r.date m)) e ω (if r.fin m then ω else K) ((if r.fin m then ω else K * cF) * e) ((if r.fin m then ω else K * K * cR) * e) (r.fin m)) :
    (if P.k = 0 then s.still else s).Good (legShape G.I G.src G.i₀) (legsAt W G.I G.src G.i₀ τ) (legsAt W G.I G.src G.i₀ D) (G.I.own W τ D).length ω (if fin then ω else K) ((if fin then ω else K * G.N.g) * (G.I.own W τ D).length)
      ((if fin then ω else K * K * G.N.g ^ 2) * (G.I.own W τ D).length) fin := by
  obtain ⟨D₀, Z, x, e⟩ := hg
  dsimp only at S
  have p1 := pop_flat hW d.saved.1 d.saved.2
  have p2 := pop_flat hW d.date.2.1 d.date.2.2
  rw [d.same, legs_flat p1, legs_flat p2] at S
  have pl : ∀ t t', (P.work D).G.I.own W t t' = G.I.own W t t' := fun t t' => by rw [e]; rfl
  have lg : ∀ t, legsAt W (P.work D).G.I (P.work D).G.src (P.work D).G.i₀ t = legsAt W G.I G.src G.i₀ t := fun t => by rw [e]; rfl
  have sh : legShape (P.work D).G.I (P.work D).G.src (P.work D).G.i₀ = legShape G.I G.src G.i₀ := by rw [e]; rfl
  have pp : ∀ t, (P.work D).G.I.pop W t = G.I.pop W t := fun t => by rw [e]; rfl
  rw [pl, lg, lg, sh] at S
  by_cases k : P.k = 0
  · rw [ite_eq_left k]
    have o : G.I.own W τ D = [] := List.length_eq_zero_iff.1 (by rw [← hk, k])
    have q := legs_flat (pop_flat hW d.date.1 o) G.src G.i₀
    rw [o] at S ⊢
    exact S.quiet q (by split_ifs <;> assumption)
  · rw [ite_eq_right k]
    simp only [prop_fin (d.fin k)] at S
    refine S.larger le_rfl le_rfl (Nat.mul_le_mul_right _ ?_) (Nat.mul_le_mul_right _ ?_)
    · split_ifs
      · exact le_rfl
      · exact Nat.mul_le_mul_left _ e1
    · split_ifs
      · exact le_rfl
      · exact Nat.mul_le_mul_left _ e2

open Classical in
/-- **The starting legs.** -/
theorem start_legs (hW : W.Ok b) (H : A.Good E ω K h) (h1 : 1 ≤ ω) (h2 : 1 ≤ K) (s : StartOk u W G τ D fin P) (o : (⟨P.does, P.work D⟩ : Job).Ok W (P.work D).G.N) (ok : (P.work D).Ok W E)
    (inner : P.does = .leg ∨ P.does = .cross → (P.work D).G.x = sizeOf (P.work D).G.N.S (P.work D).G.Z.length → (P.work D).Quota W → ∃ h', h = h' + 1 ∧ InUnit h' W (P.work D)) (hg : 1 ≤ G.N.g) :
    (upOf A P t).view.legs.Good (legShape G.I G.src G.i₀) (legsAt W G.I G.src G.i₀ τ) (legsAt W G.I G.src G.i₀ D) (G.I.own W τ D).length ω (if fin then ω else K) ((if fin then ω else K * G.N.g) * (G.I.own W τ D).length)
      ((if fin then ω else K * K * G.N.g ^ 2) * (G.I.own W τ D).length) fin := by
  have g2 : 1 ≤ G.N.g ^ 2 := Nat.one_le_pow _ _ hg
  obtain ⟨D₀, Z, x, e⟩ := s.given
  have gv : ∃ D₀ Z x, (P.work D).G = { G with I := { G.I with D₀ := D₀ }, Z := Z, x := x } := by
    cases hs : P.sus with
    | none => exact ⟨D₀, Z, x, by unfold Part.work; rw [hs]; exact e⟩
    | some f =>
      have made := (s.fit.old f hs).2.made
      exact ⟨τ, ptsOf W P.G.I τ, x, by unfold Part.work; rw [hs]; show f.G = _; rw [made]; unfold setBack; rw [e]⟩
  have hk : P.k = (G.I.own W τ D).length := by rw [s.fit.k, e]; rfl
  have eN : (P.work D).G.N = G.N := by obtain ⟨_, _, _, q⟩ := gv; rw [q]
  have vw : ∀ B : SMaker, A.maker P.does = plainG B → (upOf A P t).view.legs = if P.k = 0 then (B.side ((P.work D).splay B (P.work D).cs.length)).still else B.side ((P.work D).splay B (P.work D).cs.length) := fun B q => by
    have : (P.shows A D).legs = B.side ((P.work D).splay B (P.work D).cs.length) := by unfold Part.shows; rw [q, ← plain_play]; rfl
    rw [upOf_view (D := D)]
    split_ifs
    · show (P.shows A D).legs.still = _; rw [this]
    · exact this
  have kd : P.does = .leg ∨ P.does = .bottom ∨ P.does = .fixLeg := by
    unfold Part.does
    rcases s.kind with ⟨k, -⟩ | ⟨k, -⟩ <;> cases P.sus <;> dsimp only <;> rw [k] <;> simp [UPart.fixOf]
  rcases kd with q | q | q
  · rw [vw A.leg (by rw [q]; rfl)]
    rw [q] at o inner
    obtain ⟨h', e', i⟩ := inner (Or.inl rfl) o.2.2.2.1 o.2.2.2.2
    exact legs_at hW s.fit.dates gv hk h1 h2 (cF := G.N.g) (cR := G.N.g ^ 2) le_rfl le_rfl (by have := (H.inner h' e').2.side W _ ok i _ le_rfl; rw [eN] at this; exact this)
  · rw [vw A.bottom (by rw [q]; rfl)]
    rw [q] at o
    exact legs_at hW s.fit.dates gv hk h1 h2 (cF := 1) (cR := 1) hg g2 (H.bottom.side W _ ok o.2.2 _ le_rfl)
  · rw [vw A.fixLeg (by rw [q]; rfl)]
    rw [q] at o
    exact legs_at hW s.fit.dates gv hk h1 h2 (cF := G.N.g) (cR := G.N.g ^ 2) le_rfl le_rfl (by have := H.fixLeg.side W _ ok o.2.2.1 _ le_rfl; rw [eN] at this; exact this)

end RangeLIS.Short.Clock
