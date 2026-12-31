import RangeLIS.Curve.CState
import RangeLIS.Curve.WNDates
import RangeLIS.Curve.QHLog

/-!
# Dates and counts for the parts about terms

**Paper:** `lem:high-step`, `lem:low-step`.

* `upto_date`: the date of the last of `k` commands is a present date with the same clock reading; the bill `paid` is read there.
* `Living.count_le`: a cell hears at most the events that its generation counts, for every prefix of the life, its closing event included.
* `rank_at`: the rank at an earlier date.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open RangeLIS.PaperText.Below (Ev bits evsAt)

variable {X : Maker} {Z : Spec X} {W : Truth} {r : Script X} {S κ₀ k D : ℕ}

theorem dateOf_spec (hr : r.Right Z W S κ₀) (k : ℕ) : r.I.D₀ ≤ dateOf r k ∧ ∀ c ∈ r.cs.take k, c.1 ≤ dateOf r k := by
  unfold dateOf
  rcases List.eq_nil_or_concat (r.cs.take k) with e | ⟨L, x, e⟩
  · rw [e]; exact ⟨le_rfl, fun c hc => absurd hc List.not_mem_nil⟩
  · rw [List.concat_eq_append] at e
    have hx : x ∈ r.cs := List.mem_of_mem_take (e ▸ List.mem_append_right _ (List.mem_singleton_self x))
    have o : (L ++ [x]).Pairwise fun c c' => c.1 ≤ c'.1 := e ▸ (hr.order.sublist (List.take_sublist k r.cs)).imp fun h => h.1
    rw [e, List.getLast?_append, List.getLast?_singleton]
    refine ⟨(hr.inside x hx).1, fun c hc => ?_⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact (List.pairwise_append.1 o).2.2 c hc x (List.mem_singleton_self x)
    · rw [List.mem_singleton.1 hc]; exact le_rfl

/-- **The date of the last command** is a present date, and no event comes between it and `D`. -/
theorem upto_date (hr : r.Right Z W S κ₀) (hk : r.Upto k D) : r.Upto k (dateOf r k) ∧ dateOf r k ≤ D ∧ r.I.loc W (dateOf r k) = r.I.loc W D := by
  obtain ⟨h1, h2⟩ := dateOf_spec hr k
  have le : dateOf r k ≤ D := by
    unfold dateOf
    rcases e : (r.cs.take k).getLast? with _ | x
    · exact hk.le.2.1
    · exact hk.past x (List.mem_of_getLast? e)
  refine ⟨⟨⟨hk.le.1, h1, le.trans hk.le.2.2⟩, h2, fun c hc => ⟨le.trans (hk.future c hc).1, fun e => le.trans_lt ((hk.future c hc).2 e)⟩⟩, le, ?_⟩
  have no : r.I.own W (dateOf r k) D = [] := by
    rw [← Place.dated_own le h1, List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
    intro x hx
    have hx' := Place.dated_mem hx
    have mem : x ∈ r.I.dated W r.I.D₀ r.now := by
      rw [Place.dated_split (h1.trans le) hk.le.2.2, Place.dated_split h1 le]
      exact List.mem_append_left _ (List.mem_append_right _ hx)
    rw [← hr.events] at mem
    obtain ⟨c, hc, e⟩ := List.mem_filterMap.1 mem
    obtain ⟨a, c⟩ := c
    cases c with
    | event v =>
      obtain rfl : (a, v) = x := Option.some.inj e
      rw [← List.take_append_drop k r.cs] at hc
      rcases List.mem_append.1 hc with hc | hc
      · exact absurd (h2 _ hc) (not_le.2 hx'.1)
      · exact absurd ((hk.future _ hc).2 rfl) (not_lt.2 hx'.2)
    | expose L => cases e
    | open_ C V => cases e
  rw [Place.loc_add h1 le, no]; rfl

theorem rank_at {I : Place} {p : Par} {c : ℕ × ℕ} {D' : ℕ} (h : I.Rank W p c D') (h1 : I.D₀ ≤ D) (h2 : D ≤ D') : I.Rank W p c D := by
  have m : I.cap W D ≤ I.cap W D' := Nat.add_le_add_left (Place.loc_mono h1 h2) _
  exact ⟨h.1, m.trans h.2.1, (Nat.mul_le_mul_right _ m).trans h.2.2⟩

variable {N : Num} {I : Place} {M : Meaning} {g : Gen} {q : Plot} {v now w s : ℕ} {shut : Bool}

/-- **A cell hears no more events than its generation counts.** -/
theorem Living.count_le (h : Living W I N M g q D v shut) (hs : Shows W I M.G now) (hG : M.G.Good w) (hD : I.D₀ ≤ D) (hn : D ≤ now) (hv : s ≤ I.loc W D) (hg : g ∈ M.G.V s) :
    (I.sub q.dom q.D).loc W v ≤ M.G.count g.dom g.birth (M.G.last g (I.loc W D)) := by
  obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := life_ends (I := I) (W := W) hG hD hv hg
  rw [h.birth] at a1 a2 a3
  rw [h.until_] at a3 a4 a5
  have p := (hG.proper hg).2
  have pi : I.d ≤ g.dom.r₁ ∧ g.dom.c₂ ≤ I.e := by
    unfold Box.Within tri at p
    rw [← hs.ends.1, ← hs.ends.2]; exact ⟨p.1.1, p.2.2⟩
  have e := hs.count_loc pi a1 a3 (a4.trans hn)
  rw [a2, a5] at e
  rw [e]
  refine List.Sublist.length_le (List.monotone_filter_right _ fun x hx => ?_)
  have i := h.inside
  rw [decide_eq_true_eq] at hx ⊢
  unfold PaperText.Below.Ev.InBox at hx ⊢
  simp only [Place.sub] at hx
  omega

/-- The closing date of a generation that has ended, on the clock. -/
theorem ends_date (hG : M.G.Good w) (hD : I.D₀ ≤ D) {u : ℕ} (he : M.G.Ends g u) (hu : u ≤ I.loc W D) : I.loc W (I.until_ W M.G g D) = u ∧ g ∉ M.G.V (I.loc W D) := by
  obtain ⟨a, e, h1, h2⟩ := id he
  obtain ⟨-, -, -, a5⟩ := life_ends (I := I) (W := W) hG hD (show a ≤ I.loc W D by omega) h1
  exact ⟨a5.trans (hG.last_ends he hu), hG.ends_out he hu⟩

end RangeLIS.Curve.Ind.Comp
