module

public import RangeLIS.CubeBlock.WaveFind

/-!
# A strip and one source, as the two searches see it

`strip X Y P Q hi z p`: the rows are the vertices of `P` above the source `p`, the columns the vertices of `Q`; the version `high` has the
point `z`, the version `low` does not.

**Proved here:**
* the best value of a column is the score from the source to the vertex of `Q` (`value_score`), so `Transfer.Drop` says that this score changes;
* if `z` is past `P`, the scores at `P` do not depend on `z` (`score_near`); if it is not, the scores from `P` on do not (`score_far`);
* the contract of the probes (`Shelf.Best`) is what the searches need (`peak_of_best`, from `StripStmt`);
* `pass_gains`: the program `passS` returns the columns of `Q` that gain.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS DirectLIS CubeOuter

namespace K7

open RangeLIS Steps

variable {X Y : ℤ} {P Q : ℤ → ℤ} {hi Z : Grid} {z p : Point} {w j : ℤ}

/-- The vertices of a cut, continued by its ends. -/
def hold (X Y : ℤ) (C : ℤ → ℤ) (s : ℤ) : Point := vertex C (max (-X) (min s Y))

theorem hold_eq (C : ℤ → ℤ) (h : IsV X Y w) : hold X Y C w = vertex C w := by
  have := h.1
  have := h.2
  rw [hold, show max (-X) (min w Y) = w by omega]

theorem hold_stair {C : ℤ → ℤ} (h : IsCut X Y C) (ne : -X ≤ Y) : Stair (hold X Y C) := by
  intro i k ik
  exact cut_mono h (show -X ≤ max (-X) (min i Y) by omega) (by omega) (show max (-X) (min k Y) ≤ Y by omega)

/-- `high`: with the point `z`. The rows see the source. -/
def strip (X Y : ℤ) (P Q : ℤ → ℤ) (hi : Grid) (z p : Point) : Transfer :=
  edit hi z ((Finset.Icc (-X) Y).filter fun w => p ≤ vertex P w) (hold X Y P) (hold X Y Q) fun w => score hi p (vertex P w)

theorem mem_live (hj : IsV X Y j) : w ∈ (strip X Y P Q hi z p).live j ↔ IsV X Y w ∧ p ≤ vertex P w ∧ vertex P w ≤ vertex Q j := by
  simp only [strip, edit, Finset.mem_filter, Finset.mem_Icc, hold_eq Q hj]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩
    exact ⟨a, b, by rwa [hold_eq P a] at c⟩
  · rintro ⟨a, b, c⟩
    exact ⟨⟨a, b⟩, by rwa [hold_eq P a]⟩

theorem live_rows (c : ℤ) (h : w ∈ (strip X Y P Q hi z p).live c) : -X ≤ w ∧ w ≤ Y :=
  Finset.mem_Icc.mp (Finset.mem_filter.mp ((strip X Y P Q hi z p).sub c h)).1

theorem high_eq (hw : IsV X Y w) (hj : IsV X Y j) :
    (strip X Y P Q hi z p).high w j = score hi p (vertex P w) + score hi (vertex P w) (vertex Q j) := by
  simp only [strip, edit, hold_eq P hw, hold_eq Q hj]

theorem low_eq (hw : IsV X Y w) (hj : IsV X Y j) :
    (strip X Y P Q hi z p).low w j = score hi p (vertex P w) + score (hi.erase z) (vertex P w) (vertex Q j) := by
  simp only [strip, edit, hold_eq P hw, hold_eq Q hj]

theorem strip_regular (hP : IsCut X Y P) (hQ : IsCut X Y Q) (ne : -X ≤ Y) (hh : InGrid X Y hi) : (strip X Y P Q hi z p).Regular :=
  edit_regular hh.sorted z _ (hold_stair hP ne) (hold_stair hQ ne) _

/-! ### Which scores see the point -/

theorem same_of_not (h : InGrid X Y hi) {u v : Point} (n : ¬ Changed hi z u v) : score (hi.erase z) u v = score hi u v :=
  le_antisymm (score_erase_le h.sorted z u v) (not_lt.mp n)

theorem past_of_dom (hP : IsCut X Y P) (hz : InBox X Y z) (hw : IsV X Y w) (d : Dom (vertex P w) z) : Past P z := by
  obtain ⟨a, b, c, e⟩ := hz
  obtain ⟨h1, h2⟩ := hw
  obtain ⟨d1, d2⟩ := d
  simp only [vertex] at d1 d2
  unfold Past
  rcases le_total w (z.2 - z.1) with k | k
  · have := cut_mono hP h1 k (by omega)
    omega
  · have := cut_mono hP (show -X ≤ z.2 - z.1 by omega) k h2
    omega

/-- A point past the cut does not matter before the cut. -/
theorem score_near (hP : IsCut X Y P) (hh : InGrid X Y hi) (hz : InBox X Y z) (far : Past P z) (hw : IsV X Y w) :
    score (hi.erase z) p (vertex P w) = score hi p (vertex P w) :=
  same_of_not hh fun c => absurd (below_of_le hP hz hw (changed_dom hh.sorted c).2) (not_le.mpr far)

/-- A point before the cut does not matter after the cut. -/
theorem score_far (hP : IsCut X Y P) (hh : InGrid X Y hi) (hz : InBox X Y z) (near : ¬ Past P z) (hw : IsV X Y w) (q : Point) :
    score (hi.erase z) (vertex P w) q = score hi (vertex P w) q :=
  same_of_not hh fun c => near (past_of_dom hP hz hw (changed_dom hh.sorted c).1)

/-! ### The best value of a column -/

theorem beyond_vertex (un : Under X Y P Q) (hj : IsV X Y j) : Beyond P (vertex Q j) := by
  have := un j hj
  simp only [Beyond, vertex, add_sub_cancel_left]
  exact this

theorem strip_reach (hP : IsCut X Y P) (hQ : IsCut X Y Q) (un : Under X Y P Q) (hp : InBox X Y p) (yp : Below P p) (hj : IsV X Y j) :
    (strip X Y P Q hi z p).Reach j ↔ p ≤ vertex Q j := by
  constructor
  · rintro ⟨w, h⟩
    obtain ⟨_, a, b⟩ := (mem_live hj).mp h
    exact a.trans b
  · intro le
    obtain ⟨s, hs, a, b⟩ := cut_hit hP hp (vertex_box hQ hj) le yp (beyond_vertex un hj)
    exact ⟨s, (mem_live hj).mpr ⟨hs, a, b⟩⟩

theorem value_score (hP : IsCut X Y P) (hQ : IsCut X Y Q) (un : Under X Y P Q) (hZ : InGrid X Y Z) (hp : InBox X Y p) (yp : Below P p)
    (hj : IsV X Y j) (le : p ≤ vertex Q j) {f : ℤ → ℤ}
    (hf : ∀ w ∈ (strip X Y P Q hi z p).live j, f w = score Z p (vertex P w) + score Z (vertex P w) (vertex Q j)) :
    value ((strip X Y P Q hi z p).live j) f = score Z p (vertex Q j) := by
  obtain ⟨s, hs, a, b, e⟩ := score_cut hP hZ hp (vertex_box hQ hj) le yp (beyond_vertex un hj)
  have ms := (mem_live (hi := hi) (z := z) hj).mpr ⟨hs, a, b⟩
  apply le_antisymm
  · obtain ⟨w, hw, ew⟩ := attained f ⟨s, ms⟩
    obtain ⟨_, c, d⟩ := (mem_live hj).mp hw
    rw [← ew, hf w hw]
    exact score_cut_le hZ c d
  · rw [← e, ← hf s ms]
    exact le_value f ms

/-! ### The probes -/

theorem between_twice (P Q : ℤ → ℤ) (Z : Grid) : between P Q (between P Q Z) = between P Q Z := by
  simp [between, List.filter_filter]

variable {S : Shelf} {n i : ℕ} {t a b : ℤ}

theorem peak_of_best (h₁ : StripStmt) (g : S.Good n) (hs : S.src[i]? = some p) (fr : S.From i hi) (ht : IsV S.X S.Y t) {o : Option ℤ}
    (h : S.Best i t a b o) : Peak (strip S.X S.Y S.P S.Q hi z p) t a b o := by
  have row : ∀ w, S.Row i t a b w ↔ w ∈ (strip S.X S.Y S.P S.Q hi z p).live t ∧ a ≤ w ∧ w ≤ b := by
    intro w
    rw [mem_live ht]
    constructor
    · rintro ⟨h1, h2, h3, p', e, h4, h5⟩
      obtain rfl := Option.some.inj (hs.symm.trans e)
      exact ⟨⟨h1, h4, h5⟩, h2, h3⟩
    · rintro ⟨⟨h1, h4, h5⟩, h2, h3⟩
      exact ⟨h1, h2, h3, p, hs, h4, h5⟩
  have val : ∀ w ∈ (strip S.X S.Y S.P S.Q hi z p).live t, S.f i w + mat S.P S.Q S.Z w t = (strip S.X S.Y S.P S.Q hi z p).high w t := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := (mem_live ht).mp hw
    rw [high_eq h1 ht, fr.2.2 p hs w h1 h2, ← fr.2.1, mat, between_twice, ext, ite_eq_left h3,
      ← h₁ S.X S.Y S.P S.Q hi w t fr.1 g.cutP g.cutQ h1 ht h3]
  cases o with
  | none => exact fun w hw hab => h w ((row w).mpr ⟨hw, hab⟩)
  | some x =>
    obtain ⟨⟨w, hw, e⟩, mx⟩ := h
    obtain ⟨m, hab⟩ := (row w).mp hw
    exact ⟨⟨w, m, hab, (val w m).symm.trans e⟩, fun v hv hab => (val v hv).symm.trans_le (mx v ((row v).mpr ⟨hv, hab⟩))⟩

/-- Where the sources lie. -/
theorem source_box (g : S.Good n) (hs : S.src[i]? = some p) : InBox S.X S.Y p ∧ Below S.P p ∧ -S.X ≤ S.Y := by
  obtain ⟨p1, p2, s, vs, le⟩ := g.src p (List.mem_of_getElem? hs)
  have bx := vertex_box g.cutP vs
  have l1 := le.1
  have l2 := le.2
  have hb : InBox S.X S.Y p := ⟨p1, l1.trans bx.2.1, p2, l2.trans bx.2.2.2⟩
  exact ⟨hb, below_of_le g.cutP hb vs le, vs.1.trans vs.2⟩

/-! ### From the searches to the gains -/

theorem gains_of {T : Transfer} {pr : ℤ → ℤ → ℤ → Steps (Option ℤ)} {q : ℤ → Steps ℤ} {look : ℤ → Steps Guide} {lo : Grid}
    (h : Scene T X Y Q p pr q) (hg : Leads T X Y fun t => (look t).val)
    (tops : ∀ t, IsV X Y t → p ≤ vertex Q t → T.top t = score hi p (vertex Q t) ∧ T.bottom t = score lo p (vertex Q t)) :
    Gains X Y Q lo hi p (locateS X Y pr p q look).val := by
  intro t ht le
  have hr := (h.reach t ht).mpr le
  obtain ⟨e1, e2⟩ := tops t ht le
  have d := locateS_val h hg ht hr
  have un := T.unit_out h.reg.unit hr
  unfold Transfer.Drop at d
  rw [← e1, ← e2]
  split_ifs with c
  · have := d.mpr c
    omega
  · have := mt d.mp c
    omega

theorem pass_gains (h₁ : StripStmt) (g : S.Good n) {pr : ℤ → ℤ → ℤ → Steps (Option ℤ)} {q : ℤ → Steps ℤ} (hq : ∀ t, (q t).val = S.Q t)
    (hz : z ∈ hi) (hs : S.src[i]? = some p) (fr : S.From i hi) (near : ¬ Past S.P z) (ga : Gains S.X S.Y S.P (hi.erase z) hi p (some (a, b)))
    (hpr : ∀ t a b, IsV S.X S.Y t → S.Best i t a b (pr t a b).val) :
    Gains S.X S.Y S.Q (hi.erase z) hi p (passS n S.X S.Y pr p q a b).val := by
  obtain ⟨hb, yp, ne⟩ := source_box g hs
  have zb := fr.1.box z hz
  have hzb : InBox S.X S.Y z := ⟨by omega, by omega, by omega, by omega⟩
  let T := strip S.X S.Y S.P S.Q hi z p
  have reg := strip_regular (z := z) (p := p) g.cutP g.cutQ ne fr.1
  have sc : Scene (T.lowerRows a b) S.X S.Y S.Q p pr q :=
    ⟨g.cutQ, T.lower_regular reg.cross a b, fun c w hw => live_rows (hi := hi) (z := z) c hw,
      fun c hc => strip_reach (hi := hi) (z := z) g.cutP g.cutQ g.under hb yp hc,
      fun c a b hc => peak_of_best (z := z) h₁ g hs fr hc (hpr c a b hc), hq⟩
  refine gains_of sc ⟨fun t _ => le_rfl, fun t u _ _ tu _ => ⟨tu, le_rfl, le_rfl⟩, fun t _ _ => T.lower_band a b t,
    fun t _ lt => absurd lt (lt_irrefl _)⟩ fun t ht le => ⟨?_, ?_⟩
  · exact value_score (hi := hi) (z := z) g.cutP g.cutQ g.under fr.1 hb yp ht le fun w hw => high_eq (z := z) ((mem_live ht).mp hw).1 ht
  · refine value_score (hi := hi) (z := z) g.cutP g.cutQ g.under (erase_grid fr.1 z) hb yp ht le fun w hw => ?_
    obtain ⟨vw, l1, _⟩ := (mem_live ht).mp hw
    have e1 := ga w vw l1
    have e2 := high_eq (P := S.P) (Q := S.Q) (hi := hi) (z := z) (p := p) vw ht
    change T.high w t - _ = _
    rw [show T.high w t = _ from e2, score_far g.cutP fr.1 hzb near vw, e1]
    by_cases c : a ≤ w ∧ w ≤ b
    · rw [ite_eq_left c, ite_eq_left ⟨(a, b), rfl, c⟩]
      ring
    · rw [ite_eq_right c, ite_eq_right (by rintro ⟨I, hI, l⟩; obtain rfl := Option.mem_some.mp hI; exact c l)]
      ring

end K7

end DynLIS.CubeBlock
