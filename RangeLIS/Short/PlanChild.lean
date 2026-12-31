import RangeLIS.Short.PlanLives

/-!
# Short proof, composition 10: **`child_right`**

**Paper:** `sec:periods`: "for each unit that the event concerns", "for each unit with an event in the period".

A part is born at the beginning of its parent, or after a save (`k₀` is the number of commands before; the command before is a `renew`), and lives until the command `k₁`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Truth Place)

variable {r : Life} {W : Truth} {b k₀ k₁ : ℕ} {G : Given}

/-- The date after `k` commands bounds the first ones; events after them are later. -/
theorem Life.Right.dates (h : r.Right W) (k : ℕ) : (r.G.I.D₀ ≤ r.date k ∧ r.date k ≤ r.now) ∧ (∀ c ∈ r.cs.take k, c.1 ≤ r.date k) ∧
    (∀ c ∈ r.cs.drop k, r.date k ≤ c.1 ∧ (c.2.event?.isSome → r.date k < c.1)) := by
  have start : ∀ c ∈ r.cs, r.G.I.D₀ ≤ c.1 ∧ (c.2.event?.isSome → r.G.I.D₀ < c.1) := fun c hc => ⟨(h.inside c hc).1, fun e => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 e
    have : (c.1, v) ∈ r.G.I.dated W r.G.I.D₀ r.now := by
      rw [← h.events]
      exact List.mem_filterMap.2 ⟨c, hc, by rw [hv]; rfl⟩
    exact (dated_dates h.span.1 _ this).1⟩
  have o := h.order
  rw [← List.take_append_drop k r.cs, List.pairwise_append] at o
  unfold Life.date
  cases e : ((r.cs.take k).map Prod.fst).getLast? with
  | none =>
    have e : r.cs.take k = [] := by simpa using e
    refine ⟨⟨le_rfl, h.span.1⟩, ?_, fun c hc => start c (List.mem_of_mem_drop hc)⟩
    intro c hc; rw [e] at hc; cases hc
  | some D =>
    rw [List.getLast?_map] at e
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.1 hx
    have xm : x ∈ r.cs.take k := by rw [hl]; simp
    refine ⟨h.inside x (List.mem_of_mem_take xm), fun c hc => ?_, fun c hc => o.2.2 x xm c hc⟩
    have o1 := o.1
    rw [hl, List.pairwise_append] at o1
    rw [hl] at hc
    rcases List.mem_append.1 hc with hc | hc
    · exact (o1.2.2 c hc x (by simp)).1
    · rw [List.mem_singleton.1 hc]; exact le_rfl

/-- The events between two commands are those between their dates. -/
theorem Life.Right.between (h : r.Right W) (hk : k₀ ≤ k₁) : r.date k₀ ≤ r.date k₁ ∧ evs ((r.cs.take k₁).drop k₀) = r.G.I.dated W (r.date k₀) (r.date k₁) ∧ ∀ c ∈ (r.cs.take k₁).drop k₀, r.date k₀ ≤ c.1 ∧ c.1 ≤ r.date k₁ ∧ (c.2.event?.isSome → r.date k₀ < c.1) := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h.dates k₀
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := h.dates k₁
  have mid : ∀ c ∈ (r.cs.take k₁).drop k₀, r.date k₀ ≤ c.1 ∧ c.1 ≤ r.date k₁ ∧ (c.2.event?.isSome → r.date k₀ < c.1) := fun c hc => by
    have h1 := b3 c (List.mem_of_mem_drop hc)
    have h2 := a4 c (by rw [List.drop_take] at hc; exact List.mem_of_mem_take hc)
    exact ⟨h2.1, h1, h2.2⟩
  have le : r.date k₀ ≤ r.date k₁ := by
    unfold Life.date
    cases e : ((r.cs.take k₀).map Prod.fst).getLast? with
    | none => exact b1
    | some D =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? e)
      exact b3 c ((List.take_subset_take_left _ hk) hc)
  refine ⟨le, ?_, mid⟩
  have all := h.events
  have e1 : r.cs = r.cs.take k₀ ++ ((r.cs.take k₁).drop k₀ ++ r.cs.drop k₁) := by
    conv_lhs => rw [← List.take_append_drop k₁ r.cs, ← List.take_append_drop k₀ (r.cs.take k₁), List.take_take, min_eq_left hk, List.append_assoc]
  have e2 : evs (r.cs.take k₀) ++ (evs ((r.cs.take k₁).drop k₀) ++ evs (r.cs.drop k₁)) = r.G.I.dated W r.G.I.D₀ r.now := by
    rw [← all]
    conv_rhs => rw [e1]
    rw [List.filterMap_append, List.filterMap_append]; rfl
  rw [Curve.Ind.Comp.dated_append a1 (le.trans b2), Curve.Ind.Comp.dated_append le b2] at e2
  have cut := congrArg (List.filter fun x : ℕ × Ev => decide (r.date k₀ < x.1 ∧ x.1 ≤ r.date k₁)) e2
  have mem : ∀ {l : List (ℕ × Cmd)} {x : ℕ × Ev}, x ∈ evs l → ∃ c ∈ l, c.1 = x.1 ∧ c.2.event?.isSome := fun {l x} hx => by
    obtain ⟨c, hc, h2⟩ := List.mem_filterMap.1 hx
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h2
    exact ⟨c, hc, rfl, by rw [hv]; rfl⟩
  simp only [List.filter_append] at cut
  rw [List.filter_eq_nil_iff.2 fun x hx => by
      obtain ⟨c, hc, e, -⟩ := mem hx
      have := a3 c hc
      simp only [decide_eq_true_eq]; omega,
    List.filter_eq_self.2 fun x hx => by
      obtain ⟨c, hc, e, s⟩ := mem hx
      have := mid c hc; have := this.2.2 s
      simp only [decide_eq_true_eq]; omega,
    List.filter_eq_nil_iff.2 fun x hx => by
      obtain ⟨c, hc, e, s⟩ := mem hx
      have := (b4 c hc).2 s
      simp only [decide_eq_true_eq]; omega,
    List.filter_eq_nil_iff.2 fun x hx => by
      have := dated_dates a1 x hx
      simp only [decide_eq_true_eq]; omega,
    List.filter_eq_self.2 fun x hx => by
      have := dated_dates le x hx
      simp only [decide_eq_true_eq]; omega,
    List.filter_eq_nil_iff.2 fun x hx => by
      have := dated_dates b2 x hx
      simp only [decide_eq_true_eq]; omega] at cut
  simpa using cut

/-- **The parts are used rightly.** -/
theorem child_right (h : r.Right W) (hk : k₀ ≤ k₁) (h0 : ∀ D, r.cs[k₀]? ≠ some (D, .renew)) (f : G.Fits W (r.date k₀) r.G) : (r.child W G k₀ k₁).Right W := by
  obtain ⟨le, ev, mid⟩ := h.between hk
  have form : Form r.cs := ⟨fun k D a => (h.finish k D a).2, h.renew⟩
  have alt := thin_alt (F := toward W.X W.n r.G.I.g G.I) (form.segment (k₁ := k₁) h0).alt false
  have form' := alt.form
  have marks := thin_marks (F := toward W.X W.n r.G.I.g G.I) ((r.cs.take k₁).drop k₀) false
  have dates : ∀ c ∈ (r.child W G k₀ k₁).cs, r.date k₀ ≤ c.1 ∧ c.1 ≤ r.date k₁ ∧ (c.2.event?.isSome → r.date k₀ < c.1) := fun c hc => by
    obtain ⟨c', h1, h2⟩ := List.mem_map.1 (marks.subset (List.mem_map_of_mem hc))
    have h2 : mark c' = mark c := h2
    have e1 : c'.1 = c.1 := congrArg (fun x : ℕ × Bool => x.1) h2
    have e2 : c'.2.event?.isSome = c.2.event?.isSome := congrArg (fun x : ℕ × Bool => x.2) h2
    have := mid c' h1
    rwa [e1, e2] at this
  have order : (r.child W G k₀ k₁).cs.Pairwise fun c c' => c.1 ≤ c'.1 ∧ (c'.2.event?.isSome → c.1 < c'.1) := by
    have o : ((r.cs.take k₁).drop k₀).Pairwise fun c c' => c.1 ≤ c'.1 ∧ (c'.2.event?.isSome → c.1 < c'.1) := (h.order.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _)
    have o' : (((r.cs.take k₁).drop k₀).map mark).Pairwise fun x y => x.1 ≤ y.1 ∧ (y.2 = true → x.1 < y.1) := List.pairwise_map.2 o
    exact List.pairwise_map.1 (o'.sublist marks)
  have events : evs (r.child W G k₀ k₁).cs = G.I.dated W G.I.D₀ (r.date k₁) := by
    show evs (thin _ _ _) = _
    rw [thin_evs, ev, f.born, dated_toward f.sub]
  have b2 := (h.dates k₁).1.2
  refine ⟨f.seed, f.place, by show G.Z = ptsOf W G.I G.I.D₀; rw [f.list, f.born], f.srcs, f.few, ⟨by show G.I.D₀ ≤ _; rw [f.born]; exact le, b2.trans h.span.2⟩, fun c hc => ?_, order, events, fun k D hk => ⟨?_, form'.1 k D hk⟩, form'.2⟩
  · have := dates c hc
    show G.I.D₀ ≤ _ ∧ _
    rw [f.born]; exact ⟨this.1, this.2.1⟩
  · -- an event since the last save
    have kl : k < (r.child W G k₀ k₁).cs.length := by
      by_contra n; rw [List.getElem?_eq_none (by omega)] at hk; cases hk
    have split : (r.child W G k₀ k₁).cs = (r.child W G k₀ k₁).cs.take k ++ (D, .finish) :: (r.child W G k₀ k₁).cs.drop (k + 1) := by
      conv_lhs => rw [← List.take_append_drop k (r.child W G k₀ k₁).cs, List.drop_eq_getElem_cons kl]
      rw [List.getElem?_eq_getElem kl, Option.some.injEq] at hk; rw [hk]
    rcases thin_paid _ _ _ D _ split with ⟨a, -⟩ | ⟨p₁, x, p₂, e, ex, nr⟩
    · cases a
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ex
    have xm : x ∈ (r.child W G k₀ k₁).cs.take k := by rw [e]; simp
    have xin : (x.1, v) ∈ G.I.dated W G.I.D₀ (r.date k₁) := by
      rw [← events]; exact List.mem_filterMap.2 ⟨x, List.mem_of_mem_take xm, by rw [hv]; rfl⟩
    have o := order
    rw [split, List.pairwise_append] at o
    have xD : x.1 ≤ D := (o.2.2 x xm _ List.mem_cons_self).1
    have Dk : D ≤ r.date k₁ := (dates _ (List.mem_of_getElem? hk)).2.1
    have sv : (r.child W G k₀ k₁).saved k < x.1 := by
      unfold Life.saved
      cases hl : (((r.child W G k₀ k₁).cs.take k).filter fun c => c.2.isRenew).map Prod.fst |>.getLast? with
      | none =>
        show G.I.D₀ < x.1
        rw [f.born]; exact (dates x (List.mem_of_mem_take xm)).2.2 ex
      | some t =>
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? hl)
        rw [List.mem_filter, e] at hc
        have o1 := o.1
        rw [e, List.pairwise_append] at o1
        rcases List.mem_append.1 hc.1 with m | m
        · exact (o1.2.2 c m x List.mem_cons_self).2 ex
        rcases List.mem_cons.1 m with rfl | m
        · have h1 := hc.2
          cases h2 : c.2 <;> rw [h2] at ex h1 <;> simp [Cmd.event?, Cmd.isRenew] at ex h1
        · have := nr c m; rw [this] at hc; exact absurd hc.2 Bool.false_ne_true
    -- so the event is between the last save and `D`
    obtain ⟨D', hD', h2⟩ := List.mem_flatMap.1 xin
    obtain ⟨w, hw, e3⟩ := List.mem_map.1 h2
    have e4 : D' = x.1 := congrArg Prod.fst e3
    subst e4
    have pos : 1 ≤ x.1 := by omega
    have s1 := Place.own_split (W := W) (I := G.I) (show (r.child W G k₀ k₁).saved k ≤ x.1 - 1 by omega) (show x.1 - 1 ≤ D by omega)
    have s2 := Place.own_split (W := W) (I := G.I) (show x.1 - 1 ≤ x.1 by omega) xD
    show 0 < (G.I.own W _ D).length
    rw [s1, s2]
    exact List.length_pos_of_mem (List.mem_append_right _ (List.mem_append_left _ hw))

end RangeLIS.Short
