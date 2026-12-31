import RangeLIS.Short.ClockTree

/-!
# Short proof, the clock: new units

**Paper:** `sec:sizes`, *Height trees*, *Lifetimes*; *Save*, lines 5 and 8.

`build_ok`: a new height tree; `Tree.Ok.renew`: the tree after a save, where suspended units are replaced and a leaf unit with more than `S²` points is divided.  Afterwards every unit is told of no event since the new save.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

variable {u b : ℕ} {W : Truth} {G : Given} {τ D : ℕ} {fin : Prop} {U : Part} {d e : ℤ}

theorem one_size (S m : ℕ) : 1 ≤ sizeOf S m := le_max_left _ _

/-- What the group needs from its own life. -/
structure Real (W : Truth) (G : Given) : Prop where
  seed : G.sd = W.seed
  place : G.I.Ok W
  srcs : (∀ v ∈ G.src, (G.I.a ≤ v.1 ∧ v.1 ≤ G.I.b) ∧ G.I.d ≤ v.2 ∧ v.2 ≤ G.I.e) ∧ G.src.Pairwise fun v v' => v.2 < v'.2 ∧ v'.1 ≤ v.1
  few : 2 * G.N.g * G.src.length ≤ G.N.S

/-- A new unit of the height tree. -/
theorem fit_tree (hu : 1 ≤ u) (hr : Real W G) (h0 : G.I.D₀ ≤ D) (h1 : D ≤ W.es.length) (hd : G.I.d ≤ d) (hde : d ≤ e) (he : e ≤ G.I.e) (κ : Kind) {x : ℕ} (hx : 1 ≤ x) (mid : ℤ) {Z : List PaperText.Below.Pt}
    (hZ : Z = ptsOf W (part G.I d e) D) : Fit u W G D D False (treePart G D κ d e x mid Z) :=
  fit_new hu κ (H := (treePart G D κ d e x mid Z).G) ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨hd, hde, he⟩ rfl h0 h1 hx hr.seed hr.place hZ ⟨fun _ h => (List.not_mem_nil h).elim, List.Pairwise.nil⟩ (Nat.zero_le _)

/-- **A new height tree.** -/
theorem build_ok (hW : W.Ok b) (hu : 1 ≤ u) (hr : Real W G) (h0 : G.I.D₀ ≤ D) (h1 : D ≤ W.es.length) : ∀ (f : ℕ) {d e : ℤ} {Z : List PaperText.Below.Pt}, G.I.d ≤ d → d ≤ e → e ≤ G.I.e → e - d ≤ f →
    Z = ptsOf W (part G.I d e) D → (build G D f d e Z).Ok u W G D D False d e
  | 0, d, e, Z, hd, hde, he, hf, hZ => ⟨⟨rfl, rfl⟩, fit_tree hu hr h0 h1 hd hde he _ le_rfl _ hZ, ⟨rfl, rfl, rfl⟩, Or.inr (by push_cast at hf; omega)⟩
  | f + 1, d, e, Z, hd, hde, he, hf, hZ => by
    unfold build
    split_ifs with hc
    · exact ⟨⟨rfl, rfl⟩, fit_tree hu hr h0 h1 hd hde he _ le_rfl _ hZ, ⟨rfl, rfl, rfl⟩, hc⟩
    · obtain ⟨c1, c2⟩ := not_or.1 hc
      push_cast at hf
      refine ⟨⟨rfl, rfl⟩, fit_tree hu hr h0 h1 hd hde he _ (one_size _ _) _ hZ, ⟨rfl, rfl, rfl, rfl⟩, ⟨by omega, ?_⟩, build_ok hW hu hr h0 h1 f hd (by omega) (by omega) (by omega) ?_, build_ok hW hu hr h0 h1 f (by omega) (by omega) he (by omega) ?_⟩
      · rw [hZ, pts_len] at c1
        exact ⟨D, h0, le_rfl, not_le.1 c1⟩
      · rw [hZ]; exact pts_sub (J := part G.I d e) hW le_rfl (by show _ ≤ e; omega) _
      · rw [hZ]; exact pts_sub (J := part G.I d e) hW (by show d ≤ _; omega) le_rfl _

/-- The points of a suspended unit are the true ones. -/
theorem Old.points {f : Fix} (hW : W.Ok b) (h : Old u W τ D fin U f) : f.points = ptsOf W U.G.I D := by
  unfold Fix.points
  rw [Right.evs h.right, show f.G.Z = ptsOf W U.G.I τ by rw [h.made]; rfl]
  have e : f.G.I.dated W f.G.I.D₀ D = U.G.I.dated W τ D := by rw [h.made]; rfl
  show after _ (f.G.I.dated W f.G.I.D₀ D) = _
  rw [e]; exact after_dated hW (h.stop.1.trans h.stop.2)

theorem Part.renew_keep (U : Part) : (U.renew D).G = U.G ∧ (U.renew D).kind = U.kind := by unfold Part.renew; split_ifs <;> exact ⟨rfl, rfl⟩

/-- **The tree after a save.** -/
theorem Tree.Ok.renew (hW : W.Ok b) (hu : 1 ≤ u) (hr : Real W G) (h1 : D ≤ W.es.length) : ∀ {t : Tree} {d e : ℤ}, t.Ok u W G τ D True d e → (t.renew D G).Ok u W G D D False d e := by
  intro t
  induction t with
  | leaf U =>
    rintro d e ⟨r, f, x⟩
    have h0 := f.birth.1.trans (f.birth.2.1.trans f.birth.2.2)
    unfold Tree.renew
    cases hs : U.sus with
    | none =>
      have k := U.renew_keep (D := D)
      exact ⟨by rw [k.1]; exact r, f.renew hs, by rw [k.1, k.2]; exact x.1, by rw [k.1]; exact x.2⟩
    | some q =>
      have o := (f.old q hs).2
      obtain ⟨rfl, rfl⟩ := r
      have i := f.inside
      refine build_ok hW hu hr h0 h1 _ i.1 i.2.1 i.2.2 (by omega) ?_
      rw [o.points hW]; unfold ptsOf Place.pop Place.file part; rw [f.same.2.2.1, f.same.2.2.2.1, f.same.2.2.2.2]
  | cross U lo hi ih ih' =>
    rintro d e ⟨r, f, x, y, a, a'⟩
    have h0 := f.birth.1.trans (f.birth.2.1.trans f.birth.2.2)
    unfold Tree.renew
    refine ⟨?_, ?_, ?_, y, ih a, ih' a'⟩ <;> (unfold recross; cases hs : U.sus with
      | none => ?_
      | some q => ?_)
    · rw [U.renew_keep.1]; exact r
    · exact r
    · exact f.renew hs
    · have o := (f.old q hs).2
      have i := f.inside
      refine fit_tree hu hr h0 h1 i.1 i.2.1 i.2.2 _ (one_size _ _) _ ?_
      rw [o.points hW]; unfold ptsOf Place.pop Place.file part; rw [f.same.2.2.1, f.same.2.2.2.1, f.same.2.2.2.2]
    · rw [U.renew_keep.1, U.renew_keep.2]; exact x
    · exact ⟨rfl, rfl, rfl, x.2.2.2⟩

/-! ### The starting unit -/

/-- **The starting unit**: the slab, the heights and the sources of the group. -/
structure StartOk (u : ℕ) (W : Truth) (G : Given) (τ D : ℕ) (fin : Prop) (U : Part) : Prop where
  fit : Fit u W G τ D fin U
  given : ∃ D₀ Z x, U.G = { G with I := { G.I with D₀ := D₀ }, Z := Z, x := x }
  kind : (U.kind = .bottom ∧ U.G.Z.length ≤ 2 * U.G.N.S ∧ U.G.x = 1) ∨ (U.kind = .leg ∧ 2 * U.G.N.S < U.G.Z.length ∧ U.G.x = sizeOf U.G.N.S U.G.Z.length)

theorem start_ok (hu : 1 ≤ u) (hr : Real W G) (h0 : G.I.D₀ ≤ D) (h1 : D ≤ W.es.length) {Z : List PaperText.Below.Pt} (hZ : Z = ptsOf W G.I D) : StartOk u W G D D False (startOf G D Z) := by
  have i : G.I.d ≤ G.I.d ∧ G.I.d ≤ G.I.e ∧ G.I.e ≤ G.I.e := ⟨le_rfl, hr.place.labels.2.1, le_rfl⟩
  unfold startOf
  split_ifs with hc
  · exact ⟨fit_new hu _ ⟨rfl, rfl, rfl, rfl, rfl⟩ i rfl h0 h1 le_rfl hr.seed hr.place hZ hr.srcs hr.few, ⟨D, Z, 1, rfl⟩, Or.inl ⟨rfl, hc, rfl⟩⟩
  · exact ⟨fit_new hu _ ⟨rfl, rfl, rfl, rfl, rfl⟩ i rfl h0 h1 (one_size _ _) hr.seed hr.place hZ hr.srcs hr.few, ⟨D, Z, _, rfl⟩, Or.inr ⟨rfl, not_le.1 hc, rfl⟩⟩

theorem event_keep (R : Rule) (τ D : ℕ) (v : Ev) (U : Part) : (U.event R τ D v).G = U.G ∧ (U.event R τ D v).kind = U.kind := by
  unfold Part.event; split
  · exact ⟨rfl, rfl⟩
  · dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩

theorem StartOk.event {D' : ℕ} {v : Ev} (hW : W.Ok b) (h : StartOk u W G τ D False U) (h1 : D < D') (h2 : D' ≤ W.es.length) (hv : G.I.dated W D D' = [(D', v)]) : StartOk u W G τ D' False (U.event (paper u) τ D' v) := by
  have k := event_keep (paper u) τ D' v U
  refine ⟨h.fit.event hW h1 h2 ?_, by rw [k.1]; exact h.given, by rw [k.1, k.2]; exact h.kind⟩
  obtain ⟨D₀, Z, x, e⟩ := h.given
  rw [e]; exact hv

theorem StartOk.wait {D' : ℕ} (h : StartOk u W G τ D False U) (h1 : D ≤ D') (h2 : D' ≤ W.es.length) (hv : G.I.dated W D D' = []) : StartOk u W G τ D' False U :=
  ⟨h.fit.wait h1 h2 ((own_flat h1).1 (by rw [h.fit.dated, hv]; rfl)), h.given, h.kind⟩

theorem StartOk.finish (hW : W.Ok b) (h : StartOk u W G τ D False U) : StartOk u W G τ D True (U.finish (paper u) τ D) := by
  have k := finish_keep (paper u) τ D U
  exact ⟨h.fit.finish hW, by rw [k.1]; exact h.given, by rw [k.1, k.2]; exact h.kind⟩

theorem StartOk.renew (hW : W.Ok b) (hu : 1 ≤ u) (hr : Real W G) (h1 : D ≤ W.es.length) (h : StartOk u W G τ D True U) : StartOk u W G D D False (State.restart G D U) := by
  have f := h.fit
  unfold State.restart
  cases hs : U.sus with
  | none => exact ⟨f.renew hs, by rw [U.renew_keep.1]; exact h.given, by rw [U.renew_keep.1, U.renew_keep.2]; exact h.kind⟩
  | some q =>
    refine start_ok hu hr (f.birth.1.trans (f.birth.2.1.trans f.birth.2.2)) h1 ?_
    rw [(f.old q hs).2.points hW]
    obtain ⟨D₀, Z, x, e⟩ := h.given
    rw [e]; rfl

end RangeLIS.Short.Clock
