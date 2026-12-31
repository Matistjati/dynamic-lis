import RangeLIS.PaperText.FReplaySave

/-!
# `LowQuery` is right (a section of an earlier version of the text): one round, and the output behind the last piece
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {P P' : Finset Pt} {a b c l z : ℤ} {φ : ℤ → ℤ} {Q : ℕ} {χ : Fin Q → ℕ}

theorem outF_spec (hz : l ≤ z) : (∃ s, l ≤ s ∧ s ≤ z ∧ φ s + tr P a b s z = outF P a b l φ z) ∧
    ∀ s, l ≤ s → s ≤ z → φ s + tr P a b s z ≤ outF P a b l φ z := by
  have h := maxW_eq_coe.1 (out_coe (P := P) (a := a) (b := b) (ω := φ) hz)
  obtain ⟨⟨s, hs, e⟩, h2⟩ := h
  exact ⟨⟨s, (mem_Icc.1 hs).1, (mem_Icc.1 hs).2, e⟩, fun s h3 h4 => h2 s (mem_Icc.2 ⟨h3, h4⟩)⟩

theorem outF_eq (hz : l ≤ z) {m : ℤ} (h1 : ∃ s, l ≤ s ∧ s ≤ z ∧ φ s + tr P a b s z = m)
    (h2 : ∀ s, l ≤ s → s ≤ z → φ s + tr P a b s z ≤ m) : outF P a b l φ z = m := by
  obtain ⟨⟨s, s1, s2, e⟩, k⟩ := outF_spec (P := P) (a := a) (b := b) (φ := φ) hz
  obtain ⟨t, t1, t2, e'⟩ := h1
  have := h2 s s1 s2
  have := k t t1 t2
  omega

/-- Two slabs one behind the other are one slab, equation (route). -/
theorem outF_comp (hP : OneEach P) (h1 : a ≤ b) (h2 : b ≤ c) (hz : l ≤ z) :
    outF P b c l (outF P a b l φ) z = outF P a c l φ z := by
  obtain ⟨⟨s, s1, s2, e⟩, k⟩ := outF_spec (P := P) (a := a) (b := c) (φ := φ) hz
  refine outF_eq hz ?_ fun t t1 t2 => ?_
  · obtain ⟨t, t1, t2, e'⟩ := ch_tr_split (v := (a, s)) (z := z) hP.slotInj h1 h2 s2
    refine ⟨t, s1.trans t1, t2, le_antisymm ?_ ?_⟩
    · obtain ⟨⟨r, r1, r2, er⟩, -⟩ := outF_spec (P := P) (a := a) (b := b) (φ := φ) (s1.trans t1)
      have := ch_tr_join (v := (a, r)) (s := t) (z := z) hP.slotInj h1 h2 r2 t2
      have := k r r1 (r2.trans t2)
      unfold tr at *; omega
    · have := (outF_spec (P := P) (a := a) (b := b) (φ := φ) (s1.trans t1)).2 s s1 t1
      unfold tr at *; omega
  · obtain ⟨⟨r, r1, r2, er⟩, -⟩ := outF_spec (P := P) (a := a) (b := b) (φ := φ) t1
    have := ch_tr_join (v := (a, r)) (s := t) (z := z) hP.slotInj h1 h2 r2 t2
    have := k r r1 (r2.trans t2)
    unfold tr at *; omega

namespace LowData
variable {D : LowData}

/-- "So we may send `ω_x` through the pieces of the forward route": the output behind the last piece is that of the slab
of all slots. -/
theorem endOut_all (hP : OneEach P) {S : ℕ} {X : ℤ} (R : RouteData 1) (birth : ℤ × ℤ → Finset Pt) (hz : l ≤ z)
    (Ls : List (ℤ × ℤ)) : ∀ (a : ℤ) (φ : ℤ → ℤ), PathOk S X a Ls → Ls ≠ [] →
      endOut P l φ (Ls.map (R.piece birth)) z = outF P a X l φ z := by
  induction Ls with
  | nil => intro _ _ _ h; exact absurd rfl h
  | cons L Ls ih =>
    intro a φ h _
    obtain ⟨e1, h1, -, h2⟩ := h
    subst e1
    have step : endOut P l φ ((L :: Ls).map (R.piece birth)) z =
      endOut P l (outF P L.1 L.2 l φ) (Ls.map (R.piece birth)) z := rfl
    rw [step]
    rcases Ls with _ | ⟨L', Ls⟩
    · have e2 : L.2 = X := h2
      rw [← e2]; rfl
    · rw [ih L.2 _ h2 (List.cons_ne_nil _ _)]
      have := RouteData.pathOk_ge h2 L' List.mem_cons_self
      exact outF_comp hP h1.le (by omega) hz

theorem outputAt_cons (P : Finset Pt) (z : ℤ) (x y : Piece × (ℤ → ℤ)) (C : Chain) :
    D.outputAt χ P z (x :: y :: C) = D.outputAt χ P z (y :: C) := by rw [outputAt]

theorem outputAt_spec (hP : OneEach P) (hz : D.x₁ ≤ z) (hz2 : z ≤ D.z₂) (C : Chain) : ∀ (φ : ℤ → ℤ), C ≠ [] →
    (∀ x ∈ C, Fit χ P D.x₁ D.z₂ x.1) → IsState P D.x₁ D.z₂ φ C →
    D.outputAt χ P z C = ((endOut P D.x₁ φ (C.map Prod.fst) z : ℤ) : WithBot ℤ) := by
  induction C with
  | nil => intro _ h; exact absurd rfl h
  | cons x C ih =>
    intro φ _ hf hs
    obtain ⟨pc, ω⟩ := x
    rcases C with _ | ⟨y, C⟩
    · have f := hf _ List.mem_cons_self
      rw [outputAt, List.map_cons, List.map_nil, endOut, endOut]
      rw [Piece.read_eq f.valid hP f.good f.low (by rw [f.high]; exact hz2), out_coe hz]
      rw [out_congr fun s s1 s2 => by rw [hs.1 s s1 (s2.trans hz2)]]
    · rw [outputAt_cons, ih (outF P pc.a pc.b D.x₁ φ) (List.cons_ne_nil _ _)
        (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hs.2]
      rfl

/-- `artChange` is the change of `ω_x`, Lemma `lem:input-change`. -/
theorem artChange_spec (hμ : D.μ ≤ D.z₂) {I : Finset ℤ} {τ x : ℤ} (hτ : τ = 1 ∨ τ = -1) (hI : Conv I)
    (hIr : ∀ s ∈ I, D.x₁ ≤ s ∧ s ≤ D.μ) (hx : D.x₁ ≤ x) (hxμ : x < D.μ)
    (hq : ∀ s, D.x₁ ≤ s → s ≤ D.z₂ → qf P' D.X D.μ s = chg (qf P D.X D.μ) I τ s) :
    ((D.artChange x I τ).2 = 1 ∨ (D.artChange x I τ).2 = -1) ∧ Conv (D.artChange x I τ).1 ∧
    (∀ s ∈ (D.artChange x I τ).1, D.x₁ ≤ s ∧ s ≤ D.z₂) ∧
    ∀ s, D.x₁ ≤ s → s ≤ D.z₂ → art (qf P' D.X D.μ) x s =
      chg (art (qf P D.X D.μ) x) (D.artChange x I τ).1 (D.artChange x I τ).2 s := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · unfold artChange
    rw [ite_eq_left (.inl rfl)]
    refine ⟨hτ, conv_empty, fun s hs => absurd hs (notMem_empty s), fun s s1 s2 => ?_⟩
    simp only
    rw [chg_empty]; unfold art
    rw [hq s s1 s2, hq x hx (hxμ.le.trans hμ), chg_empty]
  have key := fun s s1 s2 => lem_input_change (P := P) (P' := P') (X := D.X) (μ := D.μ) (x₁ := D.x₁) (z₂ := D.z₂)
    (u := lo I) (v := hi I) (τ := τ) (x := x) (s := s) (lo_le (hi_mem hne))
    (fun s s1 s2 => by rw [bump_eq_chg hI hne]; exact hq s s1 s2) hx (hxμ.le.trans hμ) s1 s2
  have h1 := hIr _ (lo_mem hne)
  have h2 := hIr _ (hi_mem hne)
  unfold artChange
  by_cases c1 : x < lo I
  · rw [ite_eq_left (.inr c1)]
    refine ⟨hτ, conv_empty, fun s hs => absurd hs (notMem_empty s), fun s s1 s2 => ?_⟩
    rw [key s s1 s2, ite_eq_left c1, chg_empty]
  rw [ite_eq_right (by rintro (h | h); exacts [hne.ne_empty h, c1 h])]
  by_cases c2 : x ≤ hi I
  · rw [ite_eq_left c2]
    refine ⟨hτ, fun p hp q hq y y1 y2 => ?_, fun s hs => ?_, fun s s1 s2 => ?_⟩
    · rw [mem_Icc] at *; omega
    · rw [mem_Icc] at hs; omega
    · rw [key s s1 s2, ite_eq_right c1, ite_eq_left c2]
      unfold chg bump; simp only [mem_Icc]
  · rw [ite_eq_right c2]
    refine ⟨?_, hI, fun s hs => ⟨(hIr s hs).1, (hIr s hs).2.trans hμ⟩, fun s s1 s2 => ?_⟩
    · simp only; omega
    · rw [key s s1 s2, ite_eq_right c1, ite_eq_right c2, bump_eq_chg hI hne]

/-- The log from the points `Ps` of the last date of `Save` to the present points `P`: "The changes of `q` and the
tickets in the log are right". -/
def LogOk (D : LowData) (χ : Fin Q → ℕ) (birth : ℤ × ℤ → Finset Pt) :
    Finset Pt → List (Finset ℤ × ℤ × Ticket) → Finset Pt → Prop
  | Ps, [], P => Same D.x₁ D.z₂ Ps P
  | Ps, (I, τ, t) :: log, P => ∃ (e : Ev) (P₁ : Finset Pt), t = e.ticket P₁ ∧ τ = e.sgn ∧ e.Ok P₁ ∧ OneEach P₁ ∧
      Same D.x₁ D.z₂ Ps P₁ ∧ Conv I ∧ (∀ s ∈ I, D.x₁ ≤ s ∧ s ≤ D.μ) ∧
      (∀ s, D.x₁ ≤ s → s ≤ D.z₂ → qf (e.app P₁) D.X D.μ s = chg (qf P₁ D.X D.μ) I τ s) ∧
      D.UseAt χ birth P₁ ∧ D.UseAt χ birth (e.app P₁) ∧ LogOk D χ birth (e.app P₁) log P

theorem ArtState.same {birth : ℤ × ℤ → Finset Pt} {x : ℤ} {vs : List (ℤ → ℤ)} (h : D.ArtState birth P x vs)
    (hs : Same D.x₁ D.z₂ P P') (hμ : D.μ ≤ D.z₂) (hx : D.x₁ ≤ x) : D.ArtState birth P' x vs :=
  ⟨h.1, isState_congr (fun s s1 _ => by unfold art; rw [hs.qf s1 hμ, hs.qf hx hμ])
    (fun _ _ s z s1 _ z2 => hs.tr s1 z2) h.2⟩

/-- "We show that before each round `Σ` is the state for the input `ω_x` *of that date* and the points of that date …
`(old ω_x, old points) → (new ω_x, old points) → (new ω_x, new points)`".  Each round takes at most `2g` piece
operations. -/
theorem replay_spec (hD : D.Ok) {birth : ℤ × ℤ → Finset Pt} {x : ℤ} (hx : D.x₁ ≤ x) (hxμ : x < D.μ) :
    ∀ (log : List (Finset ℤ × ℤ × Ticket)) (Ps : Finset Pt) (vs : List (ℤ → ℤ)), D.ArtState birth Ps x vs →
    D.LogOk χ birth Ps log P → D.ArtState birth P x (D.replay χ birth x vs log).1 ∧
      (D.replay χ birth x vs log).2 ≤ 2 * D.pathF.length * log.length
  | [], Ps, vs, h, hl => ⟨h.same hl hD.ends hx, Nat.zero_le _⟩
  | (I, τ, t) :: log, Ps, vs, h, hl => by
    obtain ⟨e, P₁, rfl, rfl, he, hP₁, hsame, hI, hIr, hq, u1, u2, hl⟩ := hl
    have h := h.same hsame hD.ends hx
    obtain ⟨a1, a2, a3, a4⟩ := artChange_spec hD.ends (sgn_or e) hI hIr hx hxμ hq
    unfold replay
    simp only
    -- the change of `ω_x`, at the old points
    obtain ⟨w1, -, -, -, w5, w6⟩ := wave_spec (χ := χ) hP₁ a1 (u1 vs) a2 a3 h.2
    rw [chain_parts h.1] at w5
    set C₁ := (wave χ D.x₁ P₁ (D.artChange x I e.sgn).2 (D.fwd.chain birth 0 vs) (D.artChange x I e.sgn).1).1
    have w1' : IsState P₁ D.x₁ D.z₂ (art (qf (e.app P₁) D.X D.μ) x) C₁ :=
      isState_congr (fun s s1 s2 => (a4 s s1 s2).symm) (fun _ _ _ _ _ _ _ => rfl) w1
    -- the ticket, which leads to the new points
    have f1 : ∀ P, D.UseAt χ birth P → ∀ y ∈ C₁, Fit χ P D.x₁ D.z₂ y.1 := by
      intro P u y hy
      rw [← chain_of w5] at hy
      exact u _ y hy
    obtain ⟨v1, -, -, -, v5, v6⟩ := event_spec (χ := χ) hP₁ he (X := D.X) (a := 0) (f1 _ u1) (f1 _ u2)
      (by rw [w5]; exact RouteData.adj_of_path _ hD.pathsF) w1'
    rw [w5] at v5 v6
    obtain ⟨r1, r2⟩ := replay_spec hD hx hxμ log (e.app P₁) ((event χ D.x₁ (e.ticket P₁) C₁).1.map Prod.snd)
      ⟨versions_length v5, by rw [chain_of v5]; exact v1⟩ hl
    refine ⟨r1, ?_⟩
    have v6' := v6.trans (List.length_filter_le _ _)
    rw [List.length_map] at v6'
    have w6' : (D.fwd.chain birth 0 vs).length = D.pathF.length := by
      have := congrArg List.length (chain_parts (D := D) (birth := birth) h.1)
      rwa [List.length_map, List.length_map] at this
    rw [w6'] at w6
    rw [List.length_cons, Nat.mul_add, Nat.mul_one]
    have goal : (wave χ D.x₁ P₁ (D.artChange x I e.sgn).2 (D.fwd.chain birth 0 vs) (D.artChange x I e.sgn).1).2.2 +
      (event χ D.x₁ (e.ticket P₁) C₁).2.2 +
      (D.replay χ birth x ((event χ D.x₁ (e.ticket P₁) C₁).1.map Prod.snd) log).2 ≤
        2 * D.pathF.length * log.length + 2 * D.pathF.length := by omega
    exact goal

end LowData
end RangeLIS.PaperText.Below
