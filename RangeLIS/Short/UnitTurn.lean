import RangeLIS.Short.UnitNames

/-!
# Short proof, units, part 7: one command for one unit

**Paper:** `lem:suspend`; procedures *Event* and *Save*.

**`event_turn`**, **`finish_turn`**, **`renew_turn`**: the names that the program of the unit reports are those of its new terms.  A new term is right for the cold start at the last save (`Fresh`); after an event it is ordinary (`New`).
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

variable {b u τ τ' D D' ω K cF cR : ℕ} {W : Truth} {G : Given} {A : Makers} {P : Part} {fin : Prop} {Dom : ℤ → ℤ → Prop} {v : Ev} {M : GMaker} {cs : List (ℕ × Cmd)} {c : ℕ × Cmd}

/-- What is said of a new term. -/
def New (W : Truth) (I : Place) (u : ℕ) (ev : Prop) (σ : TermView) : Prop := Fresh W I u σ ∧ (ev → ∃ s, σ.body = .ord s)

theorem New.still {I : Place} {ev : Prop} {σ : TermView} (h : New W I u ev σ) : New W I u ev σ.still := by
  refine ⟨h.1.still, fun e => ?_⟩
  obtain ⟨s, q⟩ := h.2 e
  obtain ⟨x1, x2, body, x3, x4, x5⟩ := σ
  dsimp only at q; subst q
  exact ⟨_, rfl⟩

/-- A view, or the still view. -/
def OrStill (V V₀ : GView) : Prop := V = V₀ ∨ V = V₀.still

theorem OrStill.term {V V₀ : GView} (h : OrStill V V₀) {i : ℕ} {σ : TermView} (q : (V.term i).val = some σ) : ∃ σ₀, (V₀.term i).val = some σ₀ ∧ (σ = σ₀ ∨ σ = σ₀.still) := by
  rcases h with rfl | rfl
  · exact ⟨σ, q, .inl rfl⟩
  · obtain ⟨σ₀, h1, h2⟩ := GView.still_term.1 q; exact ⟨σ₀, h1, .inr h2⟩
theorem OrStill.term' {V V₀ : GView} (h : OrStill V V₀) {i : ℕ} {σ₀ : TermView} (q : (V₀.term i).val = some σ₀) : ∃ σ, (V.term i).val = some σ ∧ (σ = σ₀ ∨ σ = σ₀.still) := by
  rcases h with rfl | rfl
  · exact ⟨σ₀, q, .inl rfl⟩
  · exact ⟨_, GView.still_term.2 ⟨σ₀, q, rfl⟩, .inr rfl⟩
theorem OrStill.none {V V₀ : GView} (h : OrStill V V₀) {i : ℕ} (q : (V₀.term i).val = none) : (V.term i).val = none := by
  by_contra n
  obtain ⟨σ, w⟩ := Option.ne_none_iff_exists'.1 n
  obtain ⟨σ₀, w', -⟩ := h.term w
  rw [q] at w'; cases w'

theorem up_still : OrStill (upOf A P τ).view (P.shows A D) := by
  rw [upOf_view (D := D)]; split_ifs
  · exact .inr rfl
  · exact .inl rfl

/-- **One more command for the same programs.** -/
theorem act_turn {now : ℕ} {I : Place} (H : Served M W ⟨G, cs ++ [c], now⟩ ω K cF cR Dom) (pl : G.I = { I with D₀ := G.I.D₀ })
    (hp : G.I.pop W ((⟨G, cs ++ [c], now⟩ : Life).saved (cs.length + 1)) = G.I.pop W τ') {ev : Prop} (hev : ev → c.2.event?.isSome) {V V' : GView}
    (h : OrStill V (M.view (run M G cs))) (h' : OrStill V' (M.view (run M G (cs ++ [c])))) :
    let js := (M.act (run M G cs) c.1 c.2).val.2
    js.Nodup ∧ ∀ i σ, (V'.term i).val = some σ → if i ∈ js then New W I τ' ev σ ∧ (V.term i).val = none else ∃ σ₀, (V.term i).val = some σ₀ ∧ Stays σ₀ σ := by
  intro js
  have get : (⟨G, cs ++ [c], now⟩ : Life).cs[cs.length]? = some c := by simp
  have fr := H.fresh _ _ get
  have pr := H.plain cs.length
  have xs : (⟨G, cs ++ [c], now⟩ : Life).gplay M cs.length = run M G cs := by rw [← run_play M G now cs]; exact gplay_append M G now now cs [c] _ le_rfl
  have ys : (⟨G, cs ++ [c], now⟩ : Life).gplay M (cs.length + 1) = run M G (cs ++ [c]) := by
    rw [← run_play M G now (cs ++ [c]), List.length_append]; rfl
  simp only [xs, ys] at fr pr
  refine ⟨fr.1, fun i σ q => ?_⟩
  obtain ⟨σ₀, q0, q1⟩ := h'.term q
  have := fr.2 i σ₀ q0
  by_cases m : i ∈ js
  · rw [ite_eq_left m] at this ⊢
    refine ⟨?_, h.none this.2⟩
    have n : New W I τ' ev σ₀ := by
      refine ⟨?_, fun e => ?_⟩
      · have f := this.1.move hp
        obtain ⟨g, a, b, d, e, D₁⟩ := I
        obtain ⟨N, sd, ⟨g', a', b', d', e', D₂⟩, Z, src, i₀, x, mid⟩ := G
        cases pl
        exact ⟨f.rows, f.points⟩
      · obtain ⟨D', c⟩ := c
        cases c with
        | event v => exact pr D' v get i m σ₀ q0
        | finish => cases hev e
        | renew => cases hev e
    rcases q1 with rfl | rfl
    · exact n
    · exact n.still
  · rw [ite_eq_right m] at this ⊢
    obtain ⟨σ', s1, s2⟩ := this
    obtain ⟨σ₁, t1, t2⟩ := h.term' s1
    exact ⟨σ₁, t1, stays_any s2 t2 q1⟩

/-- **What must be known of a unit at a date**: its programs keep their claims; a suspended unit has the one term 0, new at the last save. -/
structure Fine (A : Makers) (W : Truth) (P : Part) (τ D ω K : ℕ) : Prop where
  served : Served (A.maker P.does) W (P.work D) ω K P.G.N.g (P.G.N.g ^ 2) (domOf P.G)
  src : (P.work D).G.src = []
  sole : ∀ f, P.sus = some f → (P.shows A D).all.val = [0] ∧ ∀ i σ, ((P.shows A D).term i).val = some σ → i = 0 ∧ New W P.G.I τ True σ

theorem Part.shows_none (h : P.sus = none) : P.shows A D = (A.maker P.kind).view (run (A.maker P.kind) P.G P.cs) := by
  unfold Part.shows Part.does Part.work; rw [h]; exact congrArg _ (run_play _ _ _ _)
theorem Part.shows_some {f : Fix} (h : P.sus = some f) : P.shows A D = (A.maker (UPart.fixOf P.kind)).view (run (A.maker (UPart.fixOf P.kind)) f.G f.cs) := by
  unfold Part.shows Part.does Part.work; rw [h]; exact congrArg _ (run_play _ _ _ _)

theorem still_all {V : GView} : V.still.all = V.all := rfl
theorem OrStill.all {V V₀ : GView} (h : OrStill V V₀) : V.all = V₀.all := by rcases h with rfl | rfl <;> rfl

theorem New.weak {I : Place} {ev : Prop} {σ : TermView} (h : New W I u True σ) : New W I u ev σ := ⟨h.1, fun _ => h.2 trivial⟩

theorem up_key (P : Part) (τ : ℕ) : (upOf A P τ).key = (if P.kind = .cross then P.G.mid else P.G.I.d).toNat := by
  unfold UPart.key; rw [(upOf_same (A := A) (P := P) (τ := τ)).1, (upOf_same (A := A) (P := P) (τ := τ)).2.1]

theorem same_key {P P' : Part} {t t' : ℕ} (h : P'.G = P.G ∧ P'.kind = P.kind) : (upOf A P' t').key = (upOf A P t).key ∧ (upOf A P' t').kind = (upOf A P t).kind ∧ (upOf A P' t').G.sd.n = (upOf A P t).G.sd.n := by
  rw [up_key, up_key, (upOf_same (A := A) (P := P) (τ := t)).1, (upOf_same (A := A) (P := P) (τ := t)).2.1, (upOf_same (A := A) (P := P') (τ := t')).1, (upOf_same (A := A) (P := P') (τ := t')).2.1, h.1, h.2]
  exact ⟨rfl, rfl, rfl⟩

/-- A suspended unit, after which all is new. -/
theorem fix_turn {P' : Part} {f : Fix} {ev : Prop} (h : P'.G = P.G ∧ P'.kind = P.kind) (hs : P.sus = none) (hf : P'.sus = some f) (F : Fine A W P' τ D' ω K) : Turn (New W P.G.I τ ev) (upOf A P τ) (upOf A P' τ) [0] := by
  refine ⟨List.nodup_singleton 0, same_key h, fun q => ?_, fun _ i σ q => ?_⟩
  · rw [(upOf_same (A := A) (P := P') (τ := τ)).2.2.2.1, (upOf_same (A := A) (P := P) (τ := τ)).2.2.2.1, hs, hf] at q; cases q
  · obtain ⟨σ₀, q0, q1⟩ := (up_still (D := D')).term q
    obtain ⟨w1, w2⟩ := (F.sole f hf).2 i σ₀ q0
    rw [h.1] at w2
    refine ⟨by rw [w1]; exact List.mem_singleton_self 0, ?_⟩
    rcases q1 with rfl | rfl
    · exact w2.weak
    · exact w2.weak.still

theorem fix_all (Q : Part) {f : Fix} (hf : Q.sus = some f) (F : Fine A W Q τ D' ω K) (t : ℕ) : (upOf A Q t).view.all.val = [0] := by
  rw [(up_still (D := D')).all]; exact (F.sole f hf).1

theorem keep_event (R : Rule) (U : Part) : (U.event R τ D' v).G = U.G ∧ (U.event R τ D' v).kind = U.kind := by
  unfold Part.event; split
  · exact ⟨rfl, rfl⟩
  · dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩

theorem act_names (U : UPart A) (c : Cmd) : (U.actT D c).val.2 = ((A.maker U.κ).act U.s D c).val.2 := rfl

/-- The programs of a unit go on: one more command `c`. -/
theorem go_turn (hW : W.Ok b) {P' : Part} {t : ℕ} {κ : Kind} {H : Given} {cs : List (ℕ × Cmd)} {c : Cmd} {ev : Prop} (hev : ev → c.event?.isSome) (k : P'.G = P.G ∧ P'.kind = P.kind) (dat : Dates W P' (P'.work D') t D' fin) (F : Fine A W P' t D' ω K)
    (e1 : P'.does = κ) (e2 : P'.work D' = ⟨H, cs ++ [(D', c)], D'⟩) (o : OrStill (upOf A P τ).view ((A.maker κ).view (run (A.maker κ) H cs))) (es : P'.sus.isSome = P.sus.isSome) :
    Turn (New W P.G.I t ev) (upOf A P τ) (upOf A P' t) ((A.maker κ).act (run (A.maker κ) H cs) D' c).val.2 := by
  have S := F.served
  rw [e1, e2] at S
  have pl := dat.place
  have sv := dat.saved
  rw [e2, k.1] at pl; rw [e2] at sv
  have sv' : (⟨H, cs ++ [(D', c)], D'⟩ : Life).cs.length = cs.length + 1 := by simp
  rw [sv'] at sv
  have T := act_turn (I := P.G.I) (τ' := t) (ev := ev) S pl (pop_flat hW sv.1 sv.2) hev o (V' := (upOf A P' t).view) (by
    have := up_still (A := A) (P := P') (τ := t) (D := D')
    unfold Part.shows at this; rw [e1, e2] at this
    rw [← run_play (A.maker κ) H D' (cs ++ [(D', c)])]
    exact this)
  refine ⟨T.1, same_key k, fun _ => T.2, fun q => ?_⟩
  rw [(upOf_same (A := A) (P := P') (τ := t)).2.2.2.1, (upOf_same (A := A) (P := P) (τ := τ)).2.2.2.1] at q
  exact (q es).elim

/-- *Event.* -/
theorem event_turn (hW : W.Ok b) (h : Fit u W G τ D False P) (h1 : D < D') (h2 : D' ≤ W.es.length) (hv : P.G.I.dated W D D' = [(D', v)]) (F : Fine A W (P.event (paper u) τ D' v) τ D' ω K) :
    Turn (New W P.G.I τ True) (upOf A P τ) (upOf A (P.event (paper u) τ D' v) τ) ((upOf A P τ).eventT (paper u) τ D' v).val.2 := by
  have val := event_val (A := A) hW h h1 h2 hv
  have k := keep_event (τ := τ) (D' := D') (v := v) (paper u) P
  have dat := (h.event hW h1 h2 hv).dates
  generalize hP' : P.event (paper u) τ D' v = P' at *
  -- the programs go on
  have go : ∀ (κ : Kind) (H : Given) (cs : List (ℕ × Cmd)), P'.does = κ → P'.work D' = ⟨H, cs ++ [(D', .event v)], D'⟩ → OrStill (upOf A P τ).view ((A.maker κ).view (run (A.maker κ) H cs)) → P'.sus.isSome = P.sus.isSome →
      ((upOf A P τ).eventT (paper u) τ D' v).val.2 = ((A.maker κ).act (run (A.maker κ) H cs) D' (.event v)).val.2 → Turn (New W P.G.I τ True) (upOf A P τ) (upOf A P' τ) ((upOf A P τ).eventT (paper u) τ D' v).val.2 := by
    intro κ H cs e1 e2 o es en
    rw [en]
    exact go_turn hW (fun _ => rfl) k dat F e1 e2 o es
  cases hs : P.sus with
  | some f =>
    have e : P' = { P with k := P.k + 1, sus := some { f with cs := f.cs ++ [(D', .event v)] } } := by rw [← hP']; unfold Part.event; rw [hs]
    refine go (UPart.fixOf P.kind) f.G f.cs (by rw [e]; rfl) (by rw [e]; rfl) (by rw [← Part.shows_some (D := D) hs]; exact up_still) (by rw [e, hs]; rfl) ?_
    rw [upOf_some hs]
    unfold UPart.eventT UPart.actT
    simp only [val_bind, val_pure, Bool.true_eq_false, false_and, if_false]
  | none =>
    have e : P' = if (paper u).expire (P.age + 1) P.G.x then (({ P with cs := P.cs ++ [(D', .event v)], k := P.k + 1 } : Part).suspend τ D') else { P with cs := P.cs ++ [(D', .event v)], k := P.k + 1 } := by
      have age : ∀ s, ({ P with cs := P.cs ++ [(D', .event v)], k := P.k + 1, sus := s } : Part).age = P.age + 1 := fun s => by unfold Part.age; rw [evs_push, List.length_append]; rfl
      rw [← hP']; unfold Part.event; simp only [hs]; rw [age]
    obtain ⟨g1, g2, g3, g4, g5⟩ := upOf_same (A := A) (P := P) (τ := τ)
    by_cases q : (paper u).expire (P.age + 1) P.G.x = true
    · rw [ite_eq_left q] at e
      obtain ⟨f, hf⟩ : ∃ f, P'.sus = some f := by rw [e]; exact ⟨_, rfl⟩
      have en : ((upOf A P τ).eventT (paper u) τ D' v).val.2 = [0] := by
        rw [← fix_all P' hf F τ, ← val]
        unfold UPart.eventT
        rw [val_bind, val_bind, ite_eq_left (by
          show (upOf A P τ).sus = false ∧ (paper u).expire (if (upOf A P τ).sus then (upOf A P τ).age else (upOf A P τ).age + 1) (upOf A P τ).G.x = true
          rw [g4, hs, g5, g1]; exact ⟨rfl, q⟩)]
        rfl
      rw [en]; exact fix_turn k hs hf F
    · rw [ite_eq_right q] at e
      refine go P.kind P.G P.cs (by rw [e]; unfold Part.does; dsimp only; rw [hs]) (by rw [e]; unfold Part.work; dsimp only; rw [hs]) (by rw [← Part.shows_none (D := D) hs]; exact up_still) (by rw [e]) ?_
      rw [upOf_none hs]
      unfold UPart.eventT UPart.actT
      rw [val_bind, val_bind, ite_eq_right (by exact fun w => q w.2)]
      rfl

end RangeLIS.Short.Clock
