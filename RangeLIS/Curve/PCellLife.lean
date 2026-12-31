import RangeLIS.Curve.THStay
import RangeLIS.Curve.CLoops
import RangeLIS.Curve.IInduct
import RangeLIS.Curve.OScript

/-!
# D4, one high cell: its whole life

**Paper:** `lem:high-step`.

* `Site.of`, `Env.of`: the hypotheses of `Comp.HighOk` give the site and the environment.
* `Alive`: the cell after its birth and all events until the date `u` is good, and **all it has paid is `≲ S + p + S c`** for `c` events: each event puts `K' S` aside for the next adoption (`EventOk`), the groups are paid by their sum through the whole life (`BillOk`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps Comp
open WaveLIS (Point)
open RangeLIS.PaperText.Below (bits Ev)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B b κ : ℕ} {I : Place} {q : Plot} {D v : ℕ}

/-! ### The hypotheses -/

theorem Site.of {N : Num} {M : Meaning} {g : Gen} {shut : Bool} (h : Living W I N M g q D v shut) (hg : ¬ g.dom.Small) (hf : CellFacts W I N q.dom q.p q.D true) : Site W I N q v := by
  have quota := h.quota
  rw [if_neg hg] at quota
  obtain ⟨b1, b2, b3⟩ := h.box
  exact ⟨h.place, h.fix, ⟨h.dates.1.1, h.dates.1.2, h.dates.2.1.trans h.dates.2.2⟩, ⟨⟨b1.1.1, hf.apart, b1.1.2⟩, b2, b3⟩, ⟨quota.1, D, h.dates.2.1, h.recs.2⟩, h.list, quota.2, hf.high rfl⟩

theorem Env.of {st : Stage} {K K₁ K' : ℕ} {M : Meaning} {g : Gen} {shut : Bool} (big : Big B b p st κ₀ K₁ K') (le : K ≤ K₁) (kids : ∀ k, st.high = some k → Holds B p (p.num k.2) k κ₀ K A Z) (hW : W.Ok B) (hn : W.n = p.n) (hr : I.Rank W p st.top D)
    (h : Living W I st.N M g q D v shut) (hg : ¬ g.dom.Small) (hf : CellFacts W I st.N q.dom q.p q.D true) : ∃ k, Env B b p st k κ₀ K K₁ K' A Z W I q v := by
  have s := Site.of h hg hf
  obtain ⟨l1, D', -, -⟩ := s.large
  have hS := big.place.num.same.1
  obtain ⟨k, h1, h2⟩ := big.place.high _ hr (by rw [← hS]; exact l1.trans_le h.recs.2)
  exact ⟨k, big, le, kids k h1, ⟨hW, hn⟩, s, h1, fun X' hX => h2 X' (hX.imp_right fun x => x.trans h.recs.2)⟩

/-- An earlier date of the same life. -/
theorem Env.back {st : Stage} {K K₁ K' u : ℕ} (E : Env B b p st k κ₀ K K₁ K' A Z W I q v) (h1 : q.D ≤ u) (h2 : u ≤ v) : Env B b p st k κ₀ K K₁ K' A Z W I q u := by
  have s := E.site
  obtain ⟨l1, D', l2, l3⟩ := s.large
  refine ⟨E.big, E.le, E.kids, E.truth, ⟨s.place, s.fix, ⟨s.dates.1, h1, h2.trans s.dates.2.2⟩, s.box, ⟨l1, D', h2.trans l2, l3⟩, s.list, ?_, s.tall⟩, E.high, E.rank⟩
  exact (Nat.mul_le_mul_right _ (Place.loc_mono (I := I.sub q.dom q.D) h1 h2)).trans s.quota

/-! ### The life -/

/-- The state of the cell at the date `u`. -/
abbrev run (A : Maker) (W : Truth) (I : Place) (q : Plot) (u : ℕ) : Steps (Cell A) := (highTool A).at W I q u false

theorem run_birth : (run A W I q q.D).val = (birthT (A := A) q).val ∧ (run A W I q q.D).cost = (birthT (A := A) q).cost + 1 := by
  have h := lifeL_birth (birth := birthT (A := A) q) (f := fun D v c => eventT D v c) (close := fun D c => closeT D c)
  have e : run A W I q q.D = lifeL (birthT (A := A) q) (fun D v c => eventT D v c) (fun D c => closeT D c) [] none := by
    show lifeT _ _ _ _ _ _ _ _ _ = _
    rw [lifeT_eq, Place.dated_birth]; rfl
  rw [e]; exact h

theorem run_rest {u : ℕ} (hu : q.D ≤ u) (h : (home I q).own W u (u + 1) = []) : run A W I q (u + 1) = run A W I q u := by
  show lifeT _ _ _ _ _ _ _ _ _ = lifeT _ _ _ _ _ _ _ _ _
  rw [lifeT_eq, lifeT_eq, Place.dated_succ _ hu, h, List.map_nil, List.append_nil]; rfl

theorem run_event {u : ℕ} {e : Ev} (hu : q.D ≤ u) (h : (home I q).own W u (u + 1) = [e]) : let x := run A W I q u
    (run A W I q (u + 1)).val = (eventT (u + 1) e x.val).val ∧ (run A W I q (u + 1)).cost = x.cost + (eventT (u + 1) e x.val).cost + 1 := by
  have g := lifeL_event (birth := birthT (A := A) q) (f := fun D v c => eventT D v c) (close := fun D c => closeT D c) ((home I q).dated W q.D u) (u + 1, e)
  have e1 : run A W I q u = lifeL (birthT (A := A) q) (fun D v c => eventT D v c) (fun D c => closeT D c) ((home I q).dated W q.D u) none := lifeT_eq _ _ _ _ _ _ _ _ _
  have e2 : run A W I q (u + 1) = lifeL (birthT (A := A) q) (fun D v c => eventT D v c) (fun D c => closeT D c) ((home I q).dated W q.D u ++ [(u + 1, e)]) none := by
    show lifeT _ _ _ _ _ _ _ _ _ = _
    rw [lifeT_eq, Place.dated_succ _ hu, h]; rfl
  rw [e1, e2]; exact g

theorem run_shut {u : ℕ} : ((highTool A).at W I q u true).val = (closeT u (run A W I q u).val).val ∧ ((highTool A).at W I q u true).cost = (run A W I q u).cost + (closeT u (run A W I q u).val).cost := by
  have g := lifeL_close (birth := birthT (A := A) q) (f := fun D v c => eventT D v c) (close := fun D c => closeT D c) ((home I q).dated W q.D u) u
  have e1 : run A W I q u = lifeL (birthT (A := A) q) (fun D v c => eventT D v c) (fun D c => closeT D c) ((home I q).dated W q.D u) none := lifeT_eq _ _ _ _ _ _ _ _ _
  have e2 : (highTool A).at W I q u true = lifeL (birthT (A := A) q) (fun D v c => eventT D v c) (fun D c => closeT D c) ((home I q).dated W q.D u) (some u) := lifeT_eq _ _ _ _ _ _ _ _ _
  rw [e1, e2]; exact g

/-- **The cell after its birth and its events until `u`**, with the bills of its groups, `X`, and what is put aside. -/
def Alive (Z : Spec A) (W : Truth) (p : Par) (k : ℕ × ℕ) (κ₀ B κ : ℕ) (I : Place) (q : Plot) (S K : ℕ) (u : ℕ) : Prop := let x := run A W I q u
  x.val.Good Z W p k κ₀ B κ I q u ∧ ∃ X, x.val.Bill Z W p k κ₀ I q u X ∧ x.cost + K * S * x.val.age ≤ X + K * (S + q.p) + 1 + (2 * (K * S) + 1) * (home I q).loc W u

theorem alive_of {st : Stage} {K' : ℕ} (hS : 1 ≤ st.N.S)
    (birth : let r := birthT (A := A) q; r.val.Good Z W p k κ₀ B κ I q q.D ∧ r.val.turned = none ∧ ∃ X, r.val.Bill Z W p k κ₀ I q q.D X ∧ r.cost ≤ K' * (st.N.S + q.p) + X)
    (event : ∀ (c : Cell A) (D : ℕ) (e : Ev), q.D < D → D ≤ v → (home I q).own W (D - 1) D = [e] → c.Good Z W p k κ₀ B κ I q (D - 1) → let r := eventT D e c
      r.val.Good Z W p k κ₀ B κ I q D ∧ ∀ X, c.Bill Z W p k κ₀ I q (D - 1) X → ∃ X', r.val.Bill Z W p k κ₀ I q D X' ∧ X + r.cost + K' * st.N.S * r.val.age ≤ X' + K' * st.N.S * (c.age + 2))
    (rest : ∀ (c : Cell A) (D X : ℕ), q.D < D → D ≤ v → (home I q).own W (D - 1) D = [] → c.Good Z W p k κ₀ B κ I q (D - 1) → c.Bill Z W p k κ₀ I q (D - 1) X → c.Good Z W p k κ₀ B κ I q D ∧ c.Bill Z W p k κ₀ I q D X)
    (age : (birthT (A := A) q).val.age = 0) : ∀ u, q.D ≤ u → u ≤ v → Alive (A := A) Z W p k κ₀ B κ I q st.N.S K' u := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base =>
    intro _
    obtain ⟨h1, -, X, h2, h3⟩ := birth
    obtain ⟨r1, r2⟩ := run_birth (A := A) (W := W) (I := I) (q := q)
    unfold Alive
    simp only [r1, r2]
    refine ⟨h1, X, h2, ?_⟩
    rw [age, Nat.mul_zero, show (home I q).loc W q.D = 0 from Place.loc_birth (I := home I q)]; omega
  | succ u hu ih =>
    intro hv
    obtain ⟨h1, X, h2, h3⟩ := ih (by omega)
    have l := Place.loc_add (W := W) (I := home I q) hu (Nat.le_succ u)
    have one := Place.own_one (W := W) (I := home I q) u
    rcases e : (home I q).own W u (u + 1) with _ | ⟨w, L⟩
    · rw [e, List.length_nil, Nat.add_zero] at l
      obtain ⟨g1, g2⟩ := rest _ (u + 1) X (by omega) hv e h1 h2
      unfold Alive
      rw [run_rest hu e]
      exact ⟨g1, X, g2, by rw [l]; exact h3⟩
    · obtain rfl : L = [] := by rw [e, List.length_cons] at one; exact List.eq_nil_of_length_eq_zero (by omega)
      rw [e, List.length_singleton] at l
      obtain ⟨g1, g2⟩ := event _ (u + 1) w (by omega) hv e h1
      obtain ⟨X', g3, g4⟩ := g2 X h2
      obtain ⟨r1, r2⟩ := run_event (A := A) hu e
      unfold Alive
      simp only [r1, r2]
      refine ⟨g1, X', g3, ?_⟩
      rw [l]
      have : (2 * (K' * st.N.S) + 1) * ((home I q).loc W u + 1) = (2 * (K' * st.N.S) + 1) * (home I q).loc W u + 2 * (K' * st.N.S) + 1 := by ring
      rw [this]
      rw [Nat.mul_add] at g4
      omega

end RangeLIS.Curve.Ind.Tall
