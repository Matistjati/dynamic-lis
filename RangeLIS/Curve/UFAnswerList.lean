import RangeLIS.Curve.UFAnswerOwn

/-!
# The lists of a question

**Paper:** `lem:regions`.

`layersT_spec`, `cellsT_spec`, `flatsT_spec`: what the three loops of `viewT` give, and their prices.  `asked_shown`: the view of a question lists all terms with an exit, and all are right: `Shown`, from the four cases of `UFAnswerGoals.lean`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.BelowHalf.Store (Vec)
open RangeLIS.Curve.Little (Log)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (compose sense composeMake meaning)
open DynLIS.CubeOuter (Price)

section
variable {T : TermKit} {Bk : Bank} {q : Lent} {Λ : ℤ} {π t c : ℕ} {L : LogKit}

/-- The layers of a cell. -/
theorem layersT_spec {ln : Option Loan} {g : Gen} {C : Term} : ∀ (E : List StandLayer) (γ : ℕ), (∀ i l, E[i]? = some l → (layerT T Bk q Λ π t ln g C (γ + i) l).cost ≤ c) →
    (∀ i, (layersT T Bk q Λ π t ln g C γ E).val[i]? = (E[i]?).map fun l => (layerT T Bk q Λ π t ln g C (γ + i) l).val) ∧ (layersT T Bk q Λ π t ln g C γ E).cost ≤ c * E.length + 1
  | [], γ, _ => ⟨fun i => by simp [layersT], by simp [layersT]⟩
  | l :: E, γ, h => by
    obtain ⟨h1, h2⟩ := layersT_spec (ln := ln) (g := g) (C := C) E (γ + 1) fun i l' hl => by
      have := h (i + 1) l' (by simpa using hl)
      rwa [show γ + 1 + i = γ + (i + 1) by omega]
    have h0 := h 0 l rfl
    simp only [layersT, val_bind, cost_bind, val_pure, cost_pure, List.length_cons]
    refine ⟨fun i => ?_, by rw [Nat.add_zero] at h0; rw [Nat.mul_add, Nat.mul_one]; omega⟩
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.getElem?_cons_succ, List.getElem?_cons_succ, h1 i, show γ + 1 + i = γ + (i + 1) by omega]

theorem layersT_length {ln : Option Loan} {g : Gen} {C : Term} : ∀ (E : List StandLayer) (γ : ℕ), (layersT T Bk q Λ π t ln g C γ E).val.length = E.length
  | [], _ => rfl
  | l :: E, γ => by
    have := layersT_length (ln := ln) (g := g) (C := C) E (γ + 1)
    simp only [layersT, val_bind, val_pure, List.length_cons, this]

/-- The cell of a term in the view. -/
def cellOf (T : TermKit) (Bk : Bank) (q : Lent) (Λ : ℤ) (π t : ℕ) (L : LogKit) (ln : Option Loan) (x : Gen × Term) : One.CellS TwoVer (Vec × Sw) := ⟨x.2.dom, (layersT T Bk q Λ π t (loanFor π L ln x.1).val x.1 x.2 0 (T.stand x.2)).val⟩

def lowOf (T : TermKit) (Bk : Bank) (q : Lent) (Λ : ℤ) (π t : ℕ) (L : LogKit) (ln : Option Loan) (x : Gen × Term) : One.LowS (Vec × Sw) := (flatT T Bk q Λ π t (loanFor π L ln x.1).val x.1 x.2).val

theorem cellsT_spec {ln : Option Loan} : ∀ Xs : List (Gen × Term), (∀ x ∈ Xs, (loanFor π L ln x.1).cost + (if T.high x.2 then (layersT T Bk q Λ π t (loanFor π L ln x.1).val x.1 x.2 0 (T.stand x.2)).cost else 0) + 1 ≤ c) →
    (cellsT T Bk q Λ π t L ln Xs).val = (Xs.filter fun x => T.high x.2).map (cellOf T Bk q Λ π t L ln) ∧ (cellsT T Bk q Λ π t L ln Xs).cost ≤ c * Xs.length + 1
  | [], _ => ⟨rfl, by simp [cellsT]⟩
  | x :: Xs, h => by
    obtain ⟨h1, h2⟩ := cellsT_spec (ln := ln) Xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h0 := h x List.mem_cons_self
    cases e : T.high x.2 <;> simp only [e, if_true, if_false, Bool.false_eq_true] at h0 <;>
      simp only [cellsT, val_bind, cost_bind, val_tick, cost_tick, val_pure, cost_pure, List.length_cons, e, if_true, if_false, Bool.false_eq_true, List.filter_cons, List.map_cons, h1, Nat.mul_add, Nat.mul_one]
    · exact ⟨trivial, by omega⟩
    · exact ⟨rfl, by omega⟩

theorem flatsT_spec {ln : Option Loan} : ∀ Xs : List (Gen × Term), (∀ x ∈ Xs, (loanFor π L ln x.1).cost + (if T.high x.2 then 0 else (flatT T Bk q Λ π t (loanFor π L ln x.1).val x.1 x.2).cost) + 1 ≤ c) →
    (flatsT T Bk q Λ π t L ln Xs).val = (Xs.filter fun x => !T.high x.2).map (lowOf T Bk q Λ π t L ln) ∧ (flatsT T Bk q Λ π t L ln Xs).cost ≤ c * Xs.length + 1
  | [], _ => ⟨rfl, by simp [flatsT]⟩
  | x :: Xs, h => by
    obtain ⟨h1, h2⟩ := flatsT_spec (ln := ln) Xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h0 := h x List.mem_cons_self
    cases e : T.high x.2 <;> simp only [e, if_true, if_false, Bool.false_eq_true] at h0 <;>
      simp only [flatsT, val_bind, cost_bind, val_tick, cost_tick, val_pure, cost_pure, List.length_cons, e, if_true, if_false, Bool.false_eq_true, List.filter_cons, List.map_cons, h1, Nat.mul_add, Nat.mul_one, Bool.not_true, Bool.not_false]
    · exact ⟨rfl, by omega⟩
    · exact ⟨trivial, by omega⟩

end

variable {T₀ : Tools} {B : ℕ} {N : Ind.Num} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Ind.Truth} {r : Script (composeMake (withNames T₀ B) B N A A')} {κ₀ K k D π t κ κ' : ℕ}

/-- The logs after `k` commands. -/
abbrev lg_ (W : Ind.Truth) (r : Script (composeMake (withNames T₀ B) B N A A')) (k : ℕ) : LogKit := (compose (withNames T₀ B) B).log (r.play W.seed k)

/-- The view of the question. -/
abbrev vw (W : Ind.Truth) (r : Script (composeMake (withNames T₀ B) B N A A')) (k π t : ℕ) : One.View TwoVer (Vec × Sw) := viewT (kt W r k) (bk W r k) (r.Q k) (kt W r k).steep π t (lg_ W r k) r.I.d r.I.e

/-- **The view of the question lists every term rightly.** -/
theorem asked_shown (a : Asked Z Z' W r κ₀ K k D π t) (hκ : Room B W.n K κ₀ κ) (h : κ ≤ κ') (cheap : (Comp.GroupSt.opened (r.play W.seed k) π).cost ≤ κ) (hl : LentLayerIs Z Z' W r K k π t κ κ') (hf : LentFlatIs Z Z' W r K k π t κ κ')
    (big : κ + K + K * (K + 1) * (κ * K + κ + K + 2) + 1 ≤ κ') : ∃ ln : Option Loan,
    Shown W r.I (mg Z Z' W r) (dp Z Z' W r k) (kt W r k) r.φ.Name (r.φ.steep (dp Z Z' W r k) π) (dp Z Z' W r k).steep π t κ' (κ * (K + 3)) W.es.length (vw W r k π t)
      (cellOf (kt W r k) (bk W r k) (r.Q k) (kt W r k).steep π t (lg_ W r k) ln) (lowOf (kt W r k) (bk W r k) (r.Q k) (kt W r k).steep π t (lg_ W r k) ln) := by
  have F := a.body.frame
  have G := F.good
  have h0 := a.dates.1.trans a.dates.2.1
  have LG := F.log k D a.upto
  set ln := ((bk W r k).loan π).val with eln
  have lc : ((bk W r k).loan π).cost ≤ κ := by
    show (bind _ _ : Steps _).cost ≤ _
    simp only [cost_bind, cost_pure]; omega
  -- the loan of a generation
  have lo : ∀ g ∈ (mg Z Z' W r).G.V (r.I.loc W t), (loanFor π (lg_ W r k) ln g).cost ≤ K ∧
      (((loanFor π (lg_ W r k) ln g).val = none ∧ (r.φ.real = true ∨ π < r.I.date W g.birth)) ∨
        ∃ m < k, ∃ E V, r.cs[m]? = some (π, .open_ E V) ∧ r.I.date W g.birth ≤ π ∧ (loanFor π (lg_ W r k) ln g).val = some ⟨slotT E, seatT E, V⟩) := by
    intro g hg
    obtain ⟨d1, d2⟩ := LG.date g.birth ((G.birth_le hg).trans a.loc_le)
    have L := a.calls.loan k D a.upto π a.start
    by_cases c : r.φ.real = true
    · rw [if_pos c] at L
      have e : ln = none := by rw [eln]; show (bind _ _ : Steps _).val = _; simp only [val_bind, val_pure, L.1]; rfl
      rw [e]; exact ⟨Nat.zero_le _, .inl ⟨rfl, .inl c⟩⟩
    · rw [if_neg c] at L
      obtain ⟨m, hm, E, V, h1, h2, -⟩ := L
      have e : ln = some ⟨slotT E, seatT E, V⟩ := by rw [eln]; show (bind _ _ : Steps _).val = _; simp only [val_bind, val_pure, h2]; rfl
      rw [e]
      simp only [loanFor, cost_bind, cost_pure, val_bind, val_pure]
      refine ⟨d2, ?_⟩
      by_cases c' : r.I.date W g.birth ≤ π
      · exact .inr ⟨m, hm, E, V, h1, c', if_pos (d1.le.trans c')⟩
      · exact .inl ⟨if_neg fun q => c' (d1.ge.trans q), .inr (by omega)⟩
  -- one layer and one flat term, in either version
  have layer : ∀ g ∈ (mg Z Z' W r).G.V (r.I.loc W t), ∀ C ∈ g.terms, (kt W r k).high C = true → ∀ (γ : ℕ) (l : StandLayer), ((kt W r k).stand C)[γ]? = some l →
      let R := layerT (kt W r k) (bk W r k) (r.Q k) (kt W r k).steep π t (loanFor π (lg_ W r k) ln g).val g C γ l
      LayOk (dp Z Z' W r k) (kt W r k) C γ l r.φ.Name (r.φ.steep (dp Z Z' W r k) π) (dp Z Z' W r k).steep t κ' (wt Z Z' W r K π t κ C) W.es.length R.val ∧ R.cost ≤ κ := by
    intro g hg C hC hh γ l e
    rcases (lo g hg).2 with ⟨e1, o⟩ | ⟨m, hm, E, V, h1, b, e1⟩
    · rw [e1]; exact own_layer_is a hκ h g hg o C hC hh γ l e
    · rw [e1]; exact hl m hm E V h1 g hg b C hC hh γ l e _
  have flat : ∀ g ∈ (mg Z Z' W r).G.V (r.I.loc W t), ∀ C ∈ g.terms, (kt W r k).high C = false →
      LowIs Z Z' W r K k π t κ κ' C (flatT (kt W r k) (bk W r k) (r.Q k) (kt W r k).steep π t (loanFor π (lg_ W r k) ln g).val g C) := by
    intro g hg C hC hh
    rcases (lo g hg).2 with ⟨e1, o⟩ | ⟨m, hm, E, V, h1, b, e1⟩
    · rw [e1]; exact own_flat_is a hκ h g hg o C hC hh
    · rw [e1]; exact hf m hm E V h1 g hg b C hC hh _
  -- a cell
  have cell : ∀ x ∈ allOf (mg Z Z' W r).G (r.I.loc W t), (kt W r k).high x.2 = true → _ := fun x hx hh =>
    layersT_spec (T := kt W r k) (Bk := bk W r k) (q := r.Q k) (Λ := (kt W r k).steep) (π := π) (t := t) (c := κ) (ln := (loanFor π (lg_ W r k) ln x.1).val) (g := x.1) (C := x.2) ((kt W r k).stand x.2) 0
      fun i l hi => by rw [Nat.zero_add]; exact (layer _ (mem_allOf.1 hx).1 _ (mem_allOf.1 hx).2 hh i l hi).2
  have few : ∀ j, ((allOf (mg Z Z' W r).G (r.I.loc W t)).filter fun x => One.exit j x.2.dom).length ≤ K * (K + 1) := fun j => (allOf_few G _ j).trans (Nat.mul_le_mul_right _ F.levels)
  have near : ∀ j, r.I.d ≤ j → j ≤ r.I.e → ((lg_ W r k).near t j).val = (allOf (mg Z Z' W r).G (r.I.loc W t)).filter (fun x => One.exit j x.2.dom) ∧ ((lg_ W r k).near t j).cost ≤ K := fun j h1 h2 => by
    obtain ⟨n1, n2⟩ := LG.near t j h0 a.dates.2.2 h1 h2
    refine ⟨n1.trans ?_, n2⟩
    unfold allOf
    rw [List.filter_flatMap]
    refine List.flatMap_congr fun g _ => ?_
    rw [List.filter_map]; rfl
  set c₁ := κ * K + κ + K + 2 with ec
  have lists : ∀ j, κ + (K + (c₁ * ((allOf (mg Z Z' W r).G (r.I.loc W t)).filter fun x => One.exit j x.2.dom).length + 1)) ≤ κ' := fun j => by
    have := Nat.mul_le_mul_left c₁ (few j)
    rw [Nat.mul_comm c₁ (K * (K + 1))] at this
    omega
  refine ⟨ln, ⟨rfl, rfl⟩, fun j h1 h2 => ?_, fun j h1 h2 => ?_, fun x hx hh => ?_, fun x hx hh => ?_⟩
  · obtain ⟨n1, n2⟩ := near j h1 h2
    obtain ⟨s1, s2⟩ := cellsT_spec (T := kt W r k) (Bk := bk W r k) (q := r.Q k) (Λ := (kt W r k).steep) (π := π) (t := t) (c := c₁) (L := lg_ W r k) (ln := ln) ((lg_ W r k).near t j).val fun x hx => by
      rw [n1] at hx
      have hx := (List.mem_filter.1 hx).1
      have := (lo _ (mem_allOf.1 hx).1).1
      split_ifs with hh
      · have c1 := (cell x hx hh).2
        have := (a.high (mem_allOf.1 hx).1 (mem_allOf.1 hx).2 hh).few.1
        have : κ * ((kt W r k).stand x.2).length ≤ κ * K := Nat.mul_le_mul_left _ (by omega)
        omega
      · omega
    refine ⟨?_, ?_⟩
    · show (bind _ _ : Steps _).val = _
      simp only [val_bind]
      exact s1.trans (by rw [n1])
    · show (bind _ _ : Steps _).cost ≤ _
      simp only [cost_bind]
      refine le_trans (Nat.add_le_add lc (Nat.add_le_add n2 s2)) ?_
      rw [n1]; exact lists j
  · obtain ⟨n1, n2⟩ := near j h1 h2
    obtain ⟨s1, s2⟩ := flatsT_spec (T := kt W r k) (Bk := bk W r k) (q := r.Q k) (Λ := (kt W r k).steep) (π := π) (t := t) (c := c₁) (L := lg_ W r k) (ln := ln) ((lg_ W r k).near t j).val fun x hx => by
      rw [n1] at hx
      have hx := (List.mem_filter.1 hx).1
      have := (lo _ (mem_allOf.1 hx).1).1
      split_ifs with hh
      · omega
      · have := (flat _ (mem_allOf.1 hx).1 _ (mem_allOf.1 hx).2 (by simpa using hh)).2
        omega
    refine ⟨?_, ?_⟩
    · show (bind _ _ : Steps _).val = _
      simp only [val_bind]
      exact s1.trans (by rw [n1])
    · show (bind _ _ : Steps _).cost ≤ _
      simp only [cost_bind]
      refine le_trans (Nat.add_le_add lc (Nat.add_le_add n2 s2)) ?_
      rw [n1]; exact lists j
  · obtain ⟨c1, -⟩ := cell x hx hh
    refine ⟨rfl, ?_, fun γ l hl' => ?_⟩
    · exact layersT_length _ _
    · refine ⟨_, (c1 γ).trans (by rw [hl', Nat.zero_add]; rfl), (layer _ (mem_allOf.1 hx).1 _ (mem_allOf.1 hx).2 hh γ l hl').1⟩
  · obtain ⟨⟨q1, q2, q3⟩, -⟩ := flat _ (mem_allOf.1 hx).1 _ (mem_allOf.1 hx).2 hh
    exact ⟨q1, q2, q3⟩

end RangeLIS.Curve.Quest
