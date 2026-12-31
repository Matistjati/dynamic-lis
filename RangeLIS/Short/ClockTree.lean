import RangeLIS.Short.ClockTurn
import RangeLIS.Short.PlanCaps

/-!
# Short proof, the clock: the height tree of a group

**Paper:** `sec:sizes`, *Height trees*; `sec:periods`; `lem:units` (a), (c).

`Tree.Ok`: every unit of the tree is as `Fit` says, the ranges are halved, a leaf unit has at most `S²` points at its birth or one height, and **the heights of each crossing have seen more than `S²` points** ("A node that has been divided had more than `S²` of them at this moment").  A crossing that is replaced may have fewer points at present: "Nodes are never joined".
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

/-- The heights `(d, e]` of the group. -/
def part (I : Place) (d e : ℤ) : Place := ⟨I.g, I.a, I.b, d, e, I.D₀⟩

/-- "at most `m + u x` different points are there; a point that disappears and comes back counts twice": the points at the birth of the group, and the events since. -/
noncomputable def told' (W : Truth) (I : Place) (D : ℕ) (d e : ℤ) : ℕ := ((part I d e).pop W I.D₀).card + ((part I d e).own W I.D₀ D).length

/-- **The height tree** on the heights `[d, e]`. -/
def Tree.Ok (u : ℕ) (W : Truth) (G : Given) (τ D : ℕ) (fin : Prop) : ℤ → ℤ → Tree → Prop
  | d, e, .leaf U => (U.G.I.d = d ∧ U.G.I.e = e) ∧ Fit u W G τ D fin U ∧ (U.kind = .leaf ∧ U.G.src = [] ∧ U.G.x = 1) ∧ (U.G.Z.length ≤ U.G.N.S ^ 2 ∨ e ≤ d + 1)
  | d, e, .cross U lo hi => (U.G.I.d = d ∧ U.G.I.e = e) ∧ Fit u W G τ D fin U ∧ (U.kind = .cross ∧ U.G.src = [] ∧ U.G.x = sizeOf U.G.N.S U.G.Z.length ∧ U.G.mid = (d + e + 1) / 2) ∧
      (d + 1 < e ∧ ∃ D₁, G.I.D₀ ≤ D₁ ∧ D₁ ≤ D ∧ G.N.S ^ 2 < ((part G.I d e).pop W D₁).card) ∧ Ok u W G τ D fin d ((d + e + 1) / 2 - 1) lo ∧ Ok u W G τ D fin ((d + e + 1) / 2) e hi

variable {u b : ℕ} {W : Truth} {G : Given} {τ D D' : ℕ} {fin : Prop} {U : Part} {v : Ev} {d e : ℤ}

/-! ### Events of a part of the heights -/

theorem dated_part {J : Place} (h : J.g = G.I.g ∧ J.a = G.I.a ∧ J.b = G.I.b) (hi : G.I.d ≤ J.d ∧ J.e ≤ G.I.e) : J.dated W D D' = (G.I.dated W D D').filter fun v => decide (J.d < v.2.c.2 ∧ v.2.c.2 ≤ J.e) := by
  have := Place.dated_sub (W := W) (I := G.I) (b := ⟨J.d, J.d, J.d, J.e⟩) hi J.D₀ D D'
  rw [← h.1, ← h.2.1, ← h.2.2] at this
  exact this

theorem Fit.dated (h : Fit u W G τ D fin U) (D D' : ℕ) : U.G.I.dated W D D' = (G.I.dated W D D').filter fun v => decide (U.Hears v.2) :=
  dated_part ⟨h.same.2.2.1, h.same.2.2.2.1, h.same.2.2.2.2⟩ ⟨h.inside.1, h.inside.2.2⟩

/-- An event of the group, for one of its units. -/
theorem Fit.hear (hW : W.Ok b) (h : Fit u W G τ D False U) (h1 : D < D') (h2 : D' ≤ W.es.length) (hv : G.I.dated W D D' = [(D', v)]) :
    Fit u W G τ D' False (if U.Hears v then U.event (paper u) τ D' v else U) := by
  have e := h.dated D D'
  rw [hv] at e
  split_ifs with q
  · exact h.event hW h1 h2 (by rw [e]; simp [q])
  · exact h.wait h1.le h2 ((own_flat h1.le).1 (by rw [e]; simp [q]))

theorem told_mono (h : G.I.D₀ ≤ D) (h1 : D ≤ D') : told' W G.I D d e ≤ told' W G.I D' d e :=
  Nat.add_le_add_left (Place.loc_mono (I := part G.I d e) h h1) _

theorem later {p : ℕ → Prop} (h : D ≤ D') (q : ∃ D₁, G.I.D₀ ≤ D₁ ∧ D₁ ≤ D ∧ p D₁) : ∃ D₁, G.I.D₀ ≤ D₁ ∧ D₁ ≤ D' ∧ p D₁ := by
  obtain ⟨D₁, a, b, c⟩ := q; exact ⟨D₁, a, b.trans h, c⟩

theorem told_pop (hW : W.Ok b) (q : ∃ D₁, G.I.D₀ ≤ D₁ ∧ D₁ ≤ D ∧ G.N.S ^ 2 < ((part G.I d e).pop W D₁).card) : G.N.S ^ 2 < told' W G.I D d e := by
  obtain ⟨D₁, a, b, c⟩ := q
  exact (c.trans_le (Curve.Ind.Tall.pop_count hW a)).trans_le (told_mono a b)

theorem Tree.Ok.event (hW : W.Ok b) (h1 : D < D') (h2 : D' ≤ W.es.length) (h0 : G.I.D₀ ≤ D) (hv : G.I.dated W D D' = [(D', v)]) : ∀ {t : Tree} {d e : ℤ},
    t.Ok u W G τ D False d e → (t.event (paper u) τ D' v).Ok u W G τ D' False d e := by
  have keep : ∀ U : Part, (U.event (paper u) τ D' v).G = U.G ∧ (U.event (paper u) τ D' v).kind = U.kind := fun U => by
    unfold Part.event; split
    · exact ⟨rfl, rfl⟩
    · dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
  have calm : ∀ {t : Tree} {d e : ℤ}, (∀ x, d < x → x ≤ e → x ≠ v.c.2) → t.Ok u W G τ D False d e → t.Ok u W G τ D' False d e := by
    intro t
    induction t with
    | leaf U =>
      rintro d e q ⟨r, f, x⟩
      refine ⟨r, ?_, x⟩
      have := f.hear hW h1 h2 hv
      rwa [ite_eq_right fun h : U.Hears v => q _ (r.1 ▸ h.1) (r.2 ▸ h.2) rfl] at this
    | cross U lo hi ih ih' =>
      rintro d e q ⟨r, f, x, y, a, a'⟩
      have m : d ≤ (d + e + 1) / 2 ∧ (d + e + 1) / 2 ≤ e := by omega
      refine ⟨r, ?_, x, ⟨y.1, later h1.le y.2⟩, ih (fun x _ _ => q x (by omega) (by omega)) a, ih' (fun x _ _ => q x (by omega) (by omega)) a'⟩
      have := f.hear hW h1 h2 hv
      rwa [ite_eq_right fun h : U.Hears v => q _ (r.1 ▸ h.1) (r.2 ▸ h.2) rfl] at this
  intro t
  induction t with
  | leaf U =>
    rintro d e ⟨r, f, x⟩
    have f' := f.hear hW h1 h2 hv
    unfold Tree.event
    split_ifs with q
    · rw [ite_eq_left q] at f'
      refine ⟨by rw [(keep U).1]; exact r, f', by rw [(keep U).1, (keep U).2]; exact x.1, by rw [(keep U).1]; exact x.2⟩
    · rw [ite_eq_right q] at f'; exact ⟨r, f', x⟩
  | cross U lo hi ih ih' =>
    rintro d e ⟨r, f, x, y, a, a'⟩
    have f' := f.hear hW h1 h2 hv
    have m : d ≤ (d + e + 1) / 2 ∧ (d + e + 1) / 2 ≤ e := by omega
    have y' : d + 1 < e ∧ ∃ D₁, G.I.D₀ ≤ D₁ ∧ D₁ ≤ D' ∧ G.N.S ^ 2 < ((part G.I d e).pop W D₁).card := ⟨y.1, later h1.le y.2⟩
    unfold Tree.event
    split_ifs with q
    · rw [ite_eq_left q] at f'
      exact ⟨by rw [(keep U).1]; exact r, f', by rw [(keep U).1, (keep U).2]; exact x, y', ih a, ih' a'⟩
    · rw [ite_eq_right q] at f'
      have no : ∀ x, d < x → x ≤ e → x ≠ v.c.2 := fun x h1 h2 h3 => q ⟨by rw [r.1, ← h3]; exact h1, by rw [r.2, ← h3]; exact h2⟩
      exact ⟨r, f', x, y', calm (fun x _ _ => no x (by omega) (by omega)) a, calm (fun x _ _ => no x (by omega) (by omega)) a'⟩

/-- Time passes without an event of the group. -/
theorem Tree.Ok.wait (h1 : D ≤ D') (h2 : D' ≤ W.es.length) (h0 : G.I.D₀ ≤ D) (hv : G.I.dated W D D' = []) : ∀ {t : Tree} {d e : ℤ}, t.Ok u W G τ D False d e → t.Ok u W G τ D' False d e := by
  have one : ∀ {U : Part}, Fit u W G τ D False U → Fit u W G τ D' False U := fun h => h.wait h1 h2 ((own_flat h1).1 (by rw [h.dated, hv]; rfl))
  intro t
  induction t with
  | leaf U => rintro d e ⟨r, f, x⟩; exact ⟨r, one f, x⟩
  | cross U lo hi ih ih' => rintro d e ⟨r, f, x, y, a, a'⟩; exact ⟨r, one f, x, ⟨y.1, later h1 y.2⟩, ih a, ih' a'⟩

theorem finish_keep (R : Rule) (τ D : ℕ) (U : Part) : (U.finish R τ D).G = U.G ∧ (U.finish R τ D).kind = U.kind := by
  unfold Part.finish; dsimp only
  by_cases h : U.sus.isNone ∧ R.tired U.age U.G.x
  · rw [ite_eq_left h]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h]; split
    · exact ⟨rfl, rfl⟩
    · split_ifs <;> exact ⟨rfl, rfl⟩

theorem Tree.Ok.finish (hW : W.Ok b) : ∀ {t : Tree} {d e : ℤ}, t.Ok u W G τ D False d e → (t.finish (paper u) τ D).Ok u W G τ D True d e := by
  intro t
  induction t with
  | leaf U =>
    rintro d e ⟨r, f, x⟩
    have k := finish_keep (paper u) τ D U
    exact ⟨by rw [k.1]; exact r, f.finish hW, by rw [k.1, k.2]; exact x.1, by rw [k.1]; exact x.2⟩
  | cross U lo hi ih ih' =>
    rintro d e ⟨r, f, x, y, a, a'⟩
    have k := finish_keep (paper u) τ D U
    exact ⟨by rw [k.1]; exact r, f.finish hW, by rw [k.1, k.2]; exact x, y, ih a, ih' a'⟩

end RangeLIS.Short.Clock
