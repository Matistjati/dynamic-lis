import RangeLIS.Curve.CInvK

/-!
# The invariant, twelfth part: what is known of a generation and of a box in it

**Paper:** `thm:levels`.

`Known`: the logs of the whole life, with the rule of D2.  `life_dates`: the last date of a generation and its events.  `living_of`: `Living` for a box inside it.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open RangeLIS.PaperText.Below (Ev bits)
open Place (own_split own_self loc_add loc_mono loc_birth date_spec date_le date_mono date_birth)
open WaveLIS (Point)

variable {T : Tools} {B : ℕ} {N : Num} {W : Truth} {I : Place} {K K₂ m now D u v : ℕ} {Z : List Point} {mk : ℕ → List Gen}

/-- The history at the present date is that at its last event. -/
theorem logG_now (L : LogKit) (h : I.D₀ ≤ now) : logG L W I (I.date W (I.loc W now)) = logG L W I now := by
  obtain ⟨a1, a2, a3⟩ := date_spec (W := W) h le_rfl
  have e : I.own W I.D₀ now = I.own W I.D₀ (I.date W (I.loc W now)) := by
    have l := loc_add (W := W) a1 a2
    rw [own_split a1 a2, List.length_eq_zero_iff.1 (show (I.own W (I.date W (I.loc W now)) now).length = 0 by omega), List.append_nil]
  unfold logG
  rw [a3, e]

theorem logG_shift (L : LogKit) (b : Box) (h1 : I.D₀ ≤ u) (h2 : u ≤ v) (h3 : v ≤ now) : (logG L W I now).count b (I.loc W u) (I.loc W v) = ((I.own W u v).filter fun w => decide (b.Sees w.c.2)).length := by
  have e1 : I.own W I.D₀ now = I.own W I.D₀ u ++ (I.own W u v ++ I.own W v now) := by rw [own_split h1 (h2.trans h3), own_split h2 h3]
  have e2 := loc_add (W := W) h1 h2
  have e3 : (List.range' (I.loc W u + 1) (I.loc W v - I.loc W u)).map (logG L W I now).y = (I.own W u v).map fun w => w.c.2 := by
    refine List.ext_getElem (by simp only [List.length_map, List.length_range']; omega) fun k k1 k2 => ?_
    rw [List.length_map] at k2
    rw [List.getElem_map, List.getElem_map, List.getElem_range']
    show (if I.loc W u + 1 + 1 * k = 0 then I.d else ((I.own W I.D₀ now)[I.loc W u + 1 + 1 * k - 1]?.map fun w => w.c.2).getD I.d) = _
    rw [if_neg (by omega), show I.loc W u + 1 + 1 * k - 1 = (I.own W I.D₀ u).length + k by unfold Place.loc; omega, e1, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left k2, List.getElem?_eq_getElem k2]
    rfl
  unfold History.count
  have := congrArg (List.countP fun y => decide (b.Sees y)) e3
  rw [List.countP_map, List.countP_map] at this
  rw [← List.countP_eq_length_filter]
  exact this

/-- **The logs of a whole life.** -/
structure Known (T : Tools) (W : Truth) (I : Place) (N : Num) (now : ℕ) (Z : List Point) (mk : ℕ → List Gen) (K K₂ : ℕ) (G : History) : Prop where
  logs : Logs T W I N now Z mk K K₂
  hist : G = logG (T.log.kit (logX T W I N now Z mk (I.loc W now))) W I now
  named : Named N.S K mk (plansX T W I N now Z mk) (I.loc W now)
  ruled : ∃ Qs, Ruled G N.S Qs (fun s => I.recs W now (min s (I.loc W now))) ∧ Qs * Sample.bins W.n ≤ N.S

variable {G : History}

theorem Known.good (h : Known T W I N now Z mk K K₂ G) (hD : I.D₀ ≤ now) : G.Good K₂ := by
  have := h.logs.good _ le_rfl h.named
  rw [logG_now _ hD, ← h.hist] at this; exact this

/-- An earlier state says the same. -/
theorem Known.V (h : Known T W I N now Z mk K K₂ G) (hD : I.D₀ ≤ now) (hm : m ≤ I.loc W now) {s : ℕ} (hs : s ≤ m) : (logG (T.log.kit (logX T W I N now Z mk m)) W I (I.date W m)).V s = G.V s := by
  have := h.logs.same _ le_rfl h.named m hm s hs
  rw [logG_now _ hD, ← h.hist] at this; exact this

/-- **The dates of an entry** at the present date `D`. -/
theorem life_dates (h : Known T W I N now Z mk K K₂ G) (hD : I.D₀ ≤ D) (hn : D ≤ now) {E : Entry T} (hu : E.b.D = I.date W E.b.g.birth ∧ E.b.g.birth ≤ I.loc W D) (hl : LifeTo T W I N now Z mk (I.loc W D) E) :
    ∃ v shut, (E.b.D ≤ v ∧ v ≤ D) ∧ E.shut = (if shut = true then some v else none) ∧ E.evs = heard E.b.g.dom (I.dated W E.b.D v) ∧ I.until_ W G E.b.g D = v ∧
      (if shut = true then E.b.g ∉ G.V (I.loc W D) else E.b.g ∈ G.V (I.loc W D) ∧ v = D) ∧ E.b.g.birth ≤ I.loc W v ∧
      ∃ s, E.b.g ∈ G.V s ∧ E.b.g.birth ≤ s ∧ I.loc W v ≤ s + 1 ∧ (I.loc W v = s + 1 ∨ I.loc W v = s) := by
  have hnow := hD.trans hn
  have hm : I.loc W D ≤ I.loc W now := loc_mono hD hn
  have good := h.good hnow
  obtain ⟨a1, a2, a3⟩ := date_spec (W := W) hD hu.2
  rcases hl with ⟨q1, q2, q3⟩ | ⟨c, q1, q2, ⟨X, q3, rfl⟩, q4, q5, q6⟩
  · unfold actX at q1
    rw [h.V hnow hm le_rfl] at q1
    refine ⟨D, false, ⟨by rw [hu.1]; exact a2, le_rfl⟩, q2, ?_, ?_, ⟨q1, rfl⟩, hu.2, _, q1, hu.2, Nat.le_succ _, .inr rfl⟩
    · obtain ⟨b1, b2, b3⟩ := date_spec (W := W) hD (le_refl (I.loc W D))
      rw [q3, dated_flat b1 b2 b3 (by rw [hu.1]; exact date_mono hD hu.2 le_rfl)]
    · unfold Place.until_; rw [if_pos q1]
  · unfold actX at q2
    rw [h.V hnow hm le_rfl] at q2
    rw [h.V hnow hm (by omega)] at q3
    rw [h.V hnow hm q1.2] at q4
    obtain ⟨b1, b2, b3⟩ := date_spec (W := W) hD q1.2
    have en : G.Ends E.b.g c := ⟨c - 1, by omega, q3, q4⟩
    refine ⟨I.date W c, true, ⟨by rw [hu.1]; exact date_mono hD q1.1.le q1.2, b2⟩, q5, q6, ?_, q2, by rw [b3]; exact q1.1.le, c - 1, q3, by omega, by rw [b3]; omega, .inl (by rw [b3]; omega)⟩
    unfold Place.until_; rw [if_neg q2, good.last_ends en q1.2]

/-- **A box inside a generation.** -/
theorem living_of {M : Meaning} (h : Known T W I N now Z mk K K₂ M.G) (hR : M.recs = fun t => I.recs W now (min t (I.loc W now))) (hW : W.Ok B) (hI : I.Ok W) (hD : I.D₀ ≤ D) (hn : D ≤ now) (hlen : now ≤ W.es.length)
    {g : Gen} {P : Plan} {q : Plot} (hP : PlanOk W I N now g.birth (I.date W g.birth) P) (hg : g.dom = P.dom) (hq : q.fx = fxOf W I N ∧ q.p = P.p ∧ q.D = I.date W g.birth) (hb : g.birth ≤ I.loc W D)
    (box : q.dom.Proper ∧ g.dom.r₁ ≤ q.dom.r₁ ∧ q.dom.c₂ ≤ g.dom.c₂) (pts : (∀ c, c ∈ q.pts ↔ c ∈ (I.sub q.dom q.D).pop W q.D) ∧ q.pts.Pairwise fun c c' => c.1 < c'.1)
    {shut : Bool} (h1 : q.D ≤ v ∧ v ≤ D) (h2 : I.until_ W M.G g D = v) (h3 : if shut = true then g ∉ M.G.V (I.loc W D) else g ∈ M.G.V (I.loc W D) ∧ v = D) (h4 : g.birth ≤ I.loc W v)
    (h5 : ∃ s, g ∈ M.G.V s ∧ g.birth ≤ s ∧ I.loc W v ≤ s + 1 ∧ (I.loc W v = s + 1 ∨ I.loc W v = s)) : Living W I N M g q D v shut := by
  have hm : I.loc W D ≤ I.loc W now := loc_mono hD hn
  have bx := hP.box hI
  obtain ⟨a1, a2, a3⟩ := date_spec (W := W) hD hb
  rw [← hq.2.2] at a1 a2 a3
  have ed : I.d ≤ q.dom.r₁ ∧ q.dom.c₂ ≤ I.e := ⟨bx.1.2.1.trans (by rw [← hg]; exact box.2.1), le_trans box.2.2 (by rw [hg]; exact bx.1.2.2)⟩
  have rb : M.recs g.birth = I.recs W now g.birth := by rw [hR]; show I.recs W now (min g.birth _) = _; rw [min_eq_left (hb.trans hm)]
  have rp : q.p = held (M.recs g.birth) g.dom := by rw [hq.2.1, rb, hg]; exact hP.recs
  have sub : ∀ y, q.dom.Sees y → g.dom.Sees y := fun y hy => by unfold Box.Sees at hy ⊢; omega
  obtain ⟨Qs, R, hQ⟩ := h.ruled
  have vnow : v ≤ now := h1.2.trans hn
  have cnt : (I.sub q.dom q.D).loc W v ≤ M.G.count g.dom g.birth (I.loc W v) := by
    show ((I.sub q.dom q.D).own W q.D v).length ≤ _
    have := logG_shift (W := W) (T.log.kit (logX T W I N now Z mk (I.loc W now))) g.dom a1 h1.1 vnow
    rw [← h.hist, a3] at this
    rw [this, sub_own ed]
    refine List.Sublist.length_le (List.monotone_filter_right _ fun w hw => ?_)
    simp only [decide_eq_true_eq] at hw ⊢
    exact sub _ hw
  have quo : M.G.count g.dom g.birth (I.loc W v) ≤ quota N.S Qs (fun s => I.recs W now (min s (I.loc W now))) g := by
    obtain ⟨s, s1, s2, -, s4⟩ := h5
    have o := R.open s g s1
    rcases s4 with e | e
    · rw [e, M.G.count_succ g.dom s2]; split_ifs <;> omega
    · rw [e]; exact o.le
  refine ⟨hI, hq.1, ⟨⟨a1, h1.1⟩, h1.2, hn.trans hlen⟩, hq.2.2.symm, h2, h3, ⟨box.1, ed⟩, box.2, ⟨rp, ?_⟩, ⟨pts.1, pts.2, ?_⟩, ?_, ?_⟩
  · rw [rp, rb]
    refine (held_le_card _ _).trans ?_
    have := recs_card (W := W) (I := I) a1 (a2.trans hn)
    rw [a3] at this
    exact this.trans (Nat.add_le_add_left (by rw [a3]; exact hb) _)
  · have := pts_le hW a1 (a2.trans hn) ed pts
    rw [a3] at this
    rw [rp, rb]
    refine this.trans (Finset.card_le_card fun y hy => ?_)
    obtain ⟨y1, y2⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_filter.2 ⟨y1, sub y y2⟩
  · have z := hP.size
    unfold quota at quo
    rw [hg] at quo ⊢
    split_ifs with sm
    · rw [if_pos sm] at z quo
      exact ⟨by rw [hq.2.1]; exact z, (Nat.mul_le_mul_right _ ((by rw [hg] at cnt; exact cnt : _ ≤ _).trans quo)).trans hQ⟩
    · rw [if_neg sm] at z quo
      refine ⟨by rw [hq.2.1]; exact z, (Nat.mul_le_mul_right _ ((by rw [hg] at cnt; exact cnt : _ ≤ _).trans quo)).trans ?_⟩
      dsimp only
      rw [min_eq_left (hb.trans hm), ← hP.recs, hq.2.1]
      exact Nat.div_mul_le_self _ _
  · have gr := (held_grow R g.dom h4).1
    rw [rp, hR]; exact gr

end RangeLIS.Curve.Ind.Comp
