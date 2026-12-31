import RangeLIS.Curve.UFFrDefs

/-!
# The fields of `Frame` about the logs: `shows`, `good`, `levels`, `ruled`, `start`, `hold`, `log`

**Paper:** `lem:regions`.

From `Logged` and `LogOk`.  The meaning reads the logs in the last state at the date `now`; `LogOk` speaks of the date of the clock reading: between two dates with one clock reading nothing changes (`own_stay`, `pop_stay`, `score_stay`, `logG_date`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Comp

open RangeLIS.PaperText.Below (Ev bits)

variable {B : ℕ} {W : Truth} {I : Place} {D D' s now : ℕ}

/-! ### Two dates with one clock reading -/

theorem own_stay (h0 : I.D₀ ≤ D) (h : D ≤ D') (e : I.loc W D = I.loc W D') : I.own W D D' = [] := by
  have := Place.loc_add (W := W) h0 h
  exact List.length_eq_zero_iff.1 (by omega)

/-- A point of the place that is there at only one of two dates has come or gone with an event of the place. -/
theorem pop_diff (hW : W.Ok B) (h : D ≤ D') {c : PaperText.Below.Pt} (hc : c ∈ I.pop W D' ↔ c ∉ I.pop W D) : ∃ v ∈ I.own W D D', v.c = c := by
  have r3 : I.file W D' = PaperText.Below.runEv (I.file W D) (PaperText.Below.evsAt W.X W.n W.es I.g D D') := (PaperText.Below.ptsAt_run (X := W.X) (n := W.n) hW.run hW.one I.g h).2.2
  rw [Logs.mem_pop, Logs.mem_pop] at hc
  have box : (I.a < c.1 ∧ c.1 ≤ I.b) ∧ I.d < c.2 ∧ c.2 ≤ I.e := by by_contra q; exact q (hc.2 fun x => q x.2).2
  obtain ⟨v, hv, rfl⟩ := PaperText.Below.runEv_diff _ (I.file W D) c (by rw [← r3]; exact ⟨fun x y => hc.1 ⟨x, box⟩ ⟨y, box⟩, fun x => (hc.2 fun y => x y.1).1⟩)
  exact ⟨v, List.mem_filter.2 ⟨hv, decide_eq_true ⟨box.1.1, box.1.2, box.2⟩⟩, rfl⟩

theorem pop_stay (hW : W.Ok B) (h : D ≤ D') (e : I.own W D D' = []) : I.pop W D' = I.pop W D := by
  ext c
  by_contra q
  obtain ⟨v, hv, -⟩ := pop_diff (I := I) hW h (c := c) (by tauto)
  rw [e] at hv; cases hv

theorem score_pop {D D' : ℕ} (h : I.pop W D' = I.pop W D) {x j : ℤ} (h1 : I.d ≤ x) (h2 : j ≤ I.e) : I.score W D' x j = I.score W D x j := by
  show ((RangeLIS.PaperText.Below.ch _ _ _ : ℕ) : ℤ) = ((RangeLIS.PaperText.Below.ch _ _ _ : ℕ) : ℤ)
  congr 1
  unfold RangeLIS.PaperText.Below.ch RangeLIS.PaperText.Below.btw
  congr 1
  ext c
  rw [Finset.mem_filter, Finset.mem_filter]
  have key := congrArg (c ∈ ·) h
  simp only [Logs.mem_pop, eq_iff_iff] at key
  show c ∈ I.file W D' ∧ (I.a < c.1 ∧ x < c.2) ∧ (c.1 ≤ I.b ∧ c.2 ≤ j) ↔ c ∈ I.file W D ∧ (I.a < c.1 ∧ x < c.2) ∧ (c.1 ≤ I.b ∧ c.2 ≤ j)
  constructor
  · rintro ⟨a, ⟨b, c⟩, d, e⟩; exact ⟨(key.1 ⟨a, ⟨b, d⟩, by omega, by omega⟩).1, ⟨b, c⟩, d, e⟩
  · rintro ⟨a, ⟨b, c⟩, d, e⟩; exact ⟨(key.2 ⟨a, ⟨b, d⟩, by omega, by omega⟩).1, ⟨b, c⟩, d, e⟩

/-- The history of a state of the logs depends only on the clock reading of the present date. -/
theorem logG_date (L : LogKit) (h : I.D₀ ≤ D) (h' : D ≤ D') (e : I.loc W D = I.loc W D') : logG L W I D = logG L W I D' := by
  have o : I.own W I.D₀ D' = I.own W I.D₀ D := by rw [Place.own_split h h', own_stay h h' e, List.append_nil]
  unfold logG; rw [o, e]

/-- The events until a date are the first events of the life. -/
theorem own_take (h : I.D₀ ≤ D) (h' : D ≤ now) : I.own W I.D₀ D = (I.own W I.D₀ now).take (I.loc W D) := by
  rw [Place.own_split h h', show I.loc W D = (I.own W I.D₀ D).length from rfl, List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]

/-- Every point is a point of the birth or has come with an event. -/
theorem pop_told (hW : W.Ok B) (h : I.D₀ ≤ D) : (I.pop W D).image Prod.snd ⊆ (I.pop W I.D₀).image Prod.snd ∪ ((I.own W I.D₀ D).map fun v => v.c.2).toFinset := by
  intro y hy
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
  by_cases q : c ∈ I.pop W I.D₀
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ q)
  · obtain ⟨v, hv, rfl⟩ := pop_diff hW h (c := c) ⟨fun _ => q, fun _ => hc⟩
    exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map_of_mem hv))

/-! ### The fields -/

variable {T : Tools} {N : Num} {A A' : Maker} {r : Script (composeMake T B N A A')} {mk : ℕ → List Gen} {S κ₀ K K₁ k : ℕ}

/-- The history of the meaning, from the logs at the last clock reading. -/
theorem hist_eq {Z : Spec (composeMake T B N A A')} (hr : r.Right Z W S κ₀) (hL : Logged W r K₁ mk) :
    (meaning W r).G = logG (T.log.kit (logAt T N W r mk (r.I.loc W r.now))) W r.I (r.I.date W (r.I.loc W r.now)) := by
  have d := Place.date_spec (W := W) hr.span.1 (le_refl (r.I.loc W r.now))
  show logG (T.log.kit (final W r).logs) W r.I r.now = _
  unfold final
  rw [hL.logs _ _ (upto_all hr), logG_date _ d.1 d.2.1 d.2.2]

/-- **D2 and T4 for the group**, read off `LogOk`. -/
structure Told (W : Truth) (r : Script (composeMake T B N A A')) (K : ℕ) (mk : ℕ → List Gen) : Prop where
  shows : Shows W r.I (meaning W r).G r.now
  good : (meaning W r).G.Good K
  levels : (meaning W r).G.levels ≤ K
  ruled : ∃ Qs, Ruled (meaning W r).G N.S Qs (meaning W r).recs ∧ Qs * Sample.bins W.n ≤ N.S ∧ N.S ≤ K * Qs
  start : (meaning W r).recs 0 = (r.I.pop W r.I.D₀).image Prod.snd
  hold : ∀ s ≤ r.I.loc W r.now, (r.I.pop W (r.I.date W s)).image Prod.snd ⊆ (meaning W r).recs s
  log : ∀ k D, r.Upto k D → (T.log.kit (r.play W.seed k).logs).Good K W r.I (meaning W r) D
  /-- the generations born at `s` are those that the group has made -/
  made : ∀ s ≤ r.I.loc W r.now, ∀ g, g ∈ (meaning W r).G.V s ∧ g.birth = s ↔ g ∈ mk s

theorem shows_of {Z : Spec (composeMake T B N A A')} (hW : W.Ok B) (hr : r.Right Z W S κ₀) : Shows W r.I (meaning W r).G r.now := by
  have g : (meaning W r).G = logG (T.log.kit (final W r).logs) W r.I r.now := rfl
  rw [g]
  refine ⟨⟨rfl, rfl⟩, fun D h1 h2 x j hx _ hj => ?_, fun s h => ?_, fun s h => ⟨?_, ?_, fun h' => ?_⟩⟩
  · have le := Place.loc_mono (W := W) h1 h2
    obtain ⟨d1, d2, d3⟩ := Place.date_spec (W := W) h1 (le_refl (r.I.loc W D))
    show (if r.I.d ≤ x ∧ j ≤ r.I.e then r.I.score W (r.I.date W (min (r.I.loc W D) (r.I.loc W r.now))) x j else 0) = _
    rw [if_pos ⟨hx, hj⟩, min_eq_left le]
    exact (score_pop (pop_stay hW d2 (own_stay d1 d2 d3)) hx hj).symm
  · show (if s + 1 = 0 then r.I.d else ((r.I.own W r.I.D₀ r.now)[s + 1 - 1]?.map fun v => v.c.2).getD r.I.d) = _
    rw [if_neg (Nat.succ_ne_zero s), Nat.add_sub_cancel, List.getElem?_eq_getElem h]; rfl
  · show (_ : Steps _).val = (_ : Steps _).val; rw [min_eq_right h, min_self]
  · funext x j
    show (if r.I.d ≤ x ∧ j ≤ r.I.e then r.I.score W _ x j else 0) = (if r.I.d ≤ x ∧ j ≤ r.I.e then r.I.score W _ x j else 0); rw [min_eq_right h, min_self]
  · show (if s = 0 then r.I.d else ((r.I.own W r.I.D₀ r.now)[s - 1]?.map fun v => v.c.2).getD r.I.d) = _
    rw [if_neg (by omega), List.getElem?_eq_none (by have : r.I.loc W r.now = (r.I.own W r.I.D₀ r.now).length := rfl; omega)]; rfl

/-! ### The date before an event -/

theorem event_before {Z : Spec (composeMake T B N A A')} (hr : r.Right Z W S κ₀) {m : ℕ} {v : Ev} (hm : r.cs[m]? = some (D, .event v)) : ∃ D', D = D' + 1 ∧ r.Upto m D' ∧ r.I.loc W D = r.I.loc W D' + 1 ∧
    (r.I.dated W r.I.D₀ r.now)[r.I.loc W D']? = some (D, v) := by
  obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 hm
  have me : (D, Cmd.event v) ∈ r.cs := List.mem_of_getElem? hm
  have dt : (D, v) ∈ r.I.dated W r.I.D₀ r.now := by rw [← hr.events]; exact List.mem_filterMap.2 ⟨_, me, rfl⟩
  have ins := Place.dated_mem dt
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  refine ⟨D', rfl, ⟨⟨h1.le, by omega, by omega⟩, fun c hc => ?_, fun c hc => ?_⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hc
    have hi' : i < m := by omega
    have o := List.pairwise_iff_getElem.1 hr.order i m (by omega) h1 hi'
    rw [e1] at o
    rcases hx : r.cs[i] with ⟨a, c⟩
    rw [hx] at o
    cases c with
    | event e => have := event_dates hr ((List.getElem?_eq_getElem (by omega)).trans (congrArg some hx)) hm hi'; exact Nat.lt_succ_iff.1 this
    | expose _ => exact Nat.lt_succ_iff.1 (o.2 rfl)
    | open_ _ _ => exact Nat.lt_succ_iff.1 (o.2 rfl)
  · obtain ⟨i, hi, rfl⟩ := List.mem_drop_iff_getElem.1 hc
    have le : D' + 1 ≤ r.cs[m + i].1 := by
      rcases Nat.eq_zero_or_pos i with rfl | q
      · simp only [Nat.add_zero, e1]; exact le_rfl
      · have o := (List.pairwise_iff_getElem.1 hr.order m (m + i) h1 (by omega) (by omega)).1
        rw [e1] at o; exact o
    exact ⟨by omega, fun _ => by omega⟩
  · have hD : r.I.D₀ ≤ D' := by omega
    have s1 := Place.dated_split (I := r.I) (W := W) hD (show D' ≤ r.now by omega)
    have s2 := Place.dated_split (I := r.I) (W := W) (Nat.le_succ D') (show D' + 1 ≤ r.now by omega)
    have one : r.I.dated W D' (D' + 1) = [(D' + 1, v)] := by
      have o := Place.dated_succ (W := W) r.I (le_refl D')
      rw [Place.dated_birth, List.nil_append] at o
      have len := Place.own_one (W := W) (I := r.I) D'
      rw [s1, s2, List.mem_append, List.mem_append] at dt
      have mem : (D' + 1, v) ∈ r.I.dated W D' (D' + 1) := by
        rcases dt with q | q | q
        · have := Place.dated_mem q; dsimp only at this; omega
        · exact q
        · have := Place.dated_mem q; dsimp only at this; omega
      rw [o] at mem ⊢
      match r.I.own W D' (D' + 1), len, mem with
      | [], _, mem => cases mem
      | [w], _, mem => rw [List.map_singleton, List.mem_singleton] at mem; rw [List.map_singleton, ← mem]
    have l0 : (r.I.dated W r.I.D₀ D').length = r.I.loc W D' := by rw [← List.length_map (f := Prod.snd), Place.dated_own hD le_rfl]; rfl
    constructor
    · rw [Place.loc_add hD (Nat.le_succ D'), ← Place.dated_own (Nat.le_succ D') hD, one]; rfl
    · rw [s1, s2, one, ← l0, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl

/-! ### `LogOk` for the group -/

/-- **The price of the logs at an event**, and who closes. -/
def EventTold (W : Truth) (r : Script (composeMake T B N A A')) (K : ℕ) : Prop := ∀ m D v, r.cs[m]? = some (D, .event v) → let s := r.play W.seed m; let X := (T.log.event s.fx D v s.logs).val.2.2.map Prod.fst
  (∀ g ∈ X, g ∈ (meaning W r).G.V (r.I.loc W D - 1) ∧ g ∉ (meaning W r).G.V (r.I.loc W D)) ∧
  logCost W r m ≤ 2 * K * N.S + 2 * K * (X.map fun x => N.S + held (r.I.recs W r.now (r.I.loc W D)) x.dom).sum

/-- The numbers of the group never change. -/
def Fixed' (W : Truth) (r : Script (composeMake T B N A A')) : Prop := ∀ k D, r.Upto k D → (r.play W.seed k).fx = fxNow N W r.I

theorem fixed_of {Z : Spec (composeMake T B N A A')} (hr : r.Right Z W S κ₀) (hG : (meaning W r).G.Good K) (hl : Lived W r) (hd : r.I.d ≤ r.I.e) : Fixed' W r := fun k D hk => by
  obtain ⟨g, hg, -⟩ := hG.owner (r.I.loc W D) (x := r.I.d) (j := r.I.d) le_rfl le_rfl hd
  obtain ⟨P, u, v, shut, h⟩ := hl.at_ k D hk _ le_rfl g hg
  exact h.fx.1

/-- **`LogOk` for the logs of a group.** -/
theorem told_of (hO : LogOk B T.log) : ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K₁ K : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A') (W : Truth) (r : Script (composeMake T B st.N A A')) (mk : ℕ → List Gen),
    Big B b p st κ₀ K₁ K → Setting B p st κ₀ ((sense T B).of st.N Z Z') W r → Lived W r → Logged W r K₁ mk → Told W r K mk ∧ EventTold W r K ∧ Fixed' W r := by
  obtain ⟨b, hO⟩ := hO
  refine ⟨b, fun p st κ₀ K₁ K A A' Z Z' W r mk hB hs hl hL => ?_⟩
  have hr : Script.Right (A := composeMake T B st.N A A') r ((sense T B).of st.N Z Z') W p.S κ₀ := hs.right
  have hW := hs.truth.1
  obtain ⟨-, H⟩ := hO p st κ₀ K₁ K W r.I r.now r.Z mk hB hW hs.truth.2 hr.place hr.span.1 hr.span.2 hr.list
  set n := r.I.loc W r.now with hn
  have dn := Place.date_spec (W := W) hr.span.1 (le_refl (r.I.loc W r.now))
  have eG := hist_eq hr hL
  obtain ⟨⟨⟨g1, g2⟩, ⟨Qs, g3, g4, g5⟩, -⟩, back, -⟩ := H n le_rfl (hL.named n le_rfl)
  have good : (meaning W r).G.Good K := by rw [eG]; exact g1
  have eR : (meaning W r).recs = fun s => r.I.recs W r.now (min s n) := rfl
  have V : ∀ m ≤ n, ∀ s ≤ m, (logG (T.log.kit (logAt T st.N W r mk m)) W r.I (r.I.date W m)).V s = (meaning W r).G.V s := fun m hm s hs => by rw [eG]; exact back m hm s hs
  have fx := fixed_of hr good hl hr.place.labels.2.1
  refine ⟨⟨shows_of hW hr, good, by rw [eG]; exact g2, ⟨Qs, by rw [eG, eR]; exact g3, g4, g5⟩, ?_, fun s hs => ?_, fun k D hk => ?_, fun s hs g => ?_⟩, fun m D v hm => ?_, fx⟩
  · rw [eR]; show r.I.recs W r.now (min 0 n) = _
    unfold Place.recs; rw [Nat.zero_min, List.take_zero]; simp
  · obtain ⟨d1, d2, d3⟩ := Place.date_spec (W := W) hr.span.1 hs
    refine (pop_told hW d1).trans (le_of_eq ?_)
    rw [eR]; show _ = r.I.recs W r.now (min s n)
    unfold Place.recs
    rw [min_eq_left hs, own_take d1 d2, d3]
  · have le : r.I.loc W D ≤ n := Place.loc_mono hk.le.2.1 hk.le.2.2
    obtain ⟨-, -, L, -⟩ := H _ le (hL.named _ le)
    rw [hL.logs k D hk]
    refine L D hk.le.2.1 hk.le.2.2 rfl (meaning W r) (fun s hs => (V _ le s hs).symm) ?_
    obtain ⟨d1, d2, d3⟩ := Place.date_spec (W := W) hk.le.2.1 (le_refl (r.I.loc W D))
    have y : ∀ s ≤ r.I.loc W D, (meaning W r).G.y s = (logG (T.log.kit (logAt T st.N W r mk (r.I.loc W D))) W r.I (r.I.date W (r.I.loc W D))).y s := fun s hs => by
      show (if s = 0 then r.I.d else ((r.I.own W r.I.D₀ r.now)[s - 1]?.map fun v => v.c.2).getD r.I.d) = if s = 0 then r.I.d else ((r.I.own W r.I.D₀ (r.I.date W (r.I.loc W D)))[s - 1]?.map fun v => v.c.2).getD r.I.d
      split_ifs with h0
      · rfl
      · rw [own_take d1 (d2.trans hk.le.2.2), d3, List.getElem?_take_of_lt (by omega)]
    unfold History.stop
    congr 1
    · funext s; split_ifs with h; exacts [y s h, rfl]
    · funext s; exact (V _ le _ (min_le_right _ _)).symm
    · funext s x j
      show (if r.I.d ≤ x ∧ j ≤ r.I.e then r.I.score W (r.I.date W (min (min s _) n)) x j else 0) = (if r.I.d ≤ x ∧ j ≤ r.I.e then r.I.score W (r.I.date W (min (min s _) (r.I.loc W (r.I.date W _)))) x j else 0)
      rw [d3, min_eq_left (le_trans (min_le_right _ _) le), min_assoc, min_self]
  · obtain ⟨⟨-, -, a⟩, -⟩ := H s hs (hL.named s hs)
    rw [← V s hs s le_rfl]; exact a g
  · obtain ⟨D', rfl, hk, e1, e2⟩ := event_before hr hm
    have le : r.I.loc W (D' + 1) ≤ n := Place.loc_mono (by have := hk.le.2.1; omega) (hr.inside _ (List.mem_of_getElem? hm)).2
    have le' : r.I.loc W D' ≤ n := by omega
    obtain ⟨-, -, -, -, -, ev⟩ := H _ le' (hL.named _ le')
    obtain ⟨a1, a2, -, a4, a5⟩ := ev _ e2
    obtain ⟨a6, a7⟩ := a5 (by rw [← e1]; exact hL.named _ le)
    have out : T.log.out (fxNow st.N W r.I) r.Z (r.I.dated W r.I.D₀ r.now) mk (r.I.loc W D') = (T.log.event (r.play W.seed m).fx (D' + 1) v (r.play W.seed m).logs).val.2 := by
      unfold LogTool.out; rw [e2, fx m D' hk, hL.logs m D' hk]
    rw [out] at a1 a2 a4 a6 a7
    rw [← e1] at a4 a6 a7
    constructor
    · intro g hg
      have h1 := a2.subset hg
      refine ⟨?_, ?_⟩
      · rw [a1] at h1
        rw [e1, Nat.add_sub_cancel, ← V _ le' _ le_rfl]; exact (List.mem_filter.1 h1).1
      · have h2 := (a7 g h1).1 hg
        obtain ⟨d1, d2, d3⟩ := Place.date_spec (W := W) (show r.I.D₀ ≤ D' + 1 by have := hk.le.2.1; omega) (le_refl (r.I.loc W (D' + 1)))
        have V' := V _ le _ le_rfl
        rw [logG_date _ d1 d2 d3] at V'
        rw [← V']; exact h2
    · have c1 : logCost W r m = (T.log.event (fxNow st.N W r.I) (D' + 1) v (logAt T st.N W r mk (r.I.loc W D'))).cost + (T.log.put (mk (r.I.loc W (D' + 1))) (T.log.event (fxNow st.N W r.I) (D' + 1) v (logAt T st.N W r mk (r.I.loc W D'))).val.1).cost := by
        unfold logCost; rw [hm]; simp only [hL.new m _ v hm, fx m D' hk, hL.logs m D' hk]
      rw [c1, List.map_map]
      refine (Nat.add_le_add a4 a6).trans (le_of_eq ?_)
      show _ = 2 * K * st.N.S + 2 * K * ((List.map (fun x : Gen × List Plan => st.N.S + held (r.I.recs W r.now (r.I.loc W (D' + 1))) x.1.dom) _)).sum
      ring

end RangeLIS.Curve.Ind.Comp
