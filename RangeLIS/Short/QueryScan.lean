import RangeLIS.Short.QueryDefs

/-!
# lem:query: the table of the records

**Paper:** `lem:query`, "Selectors on level 0".

* **`scan_ok`**: after `scanT` each high term of the list that is new (or each one, if `every`) has its own record, and nothing else has changed.  The records are found by the corners of the rectangles, which are different (`Corners`).
* **`scan_cost`**.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Query

open Steps
open Pass (Term)
open RangeLIS.Curve.Text (L)

variable {n ℓ born : ℕ} {every : Bool} {V V' : GView}

/-- The record of the term `j` is made. -/
def Made (every : Bool) (V : GView) (j : ℕ) (τ : TermView) : Prop := (∃ ls, τ.body = .high ls) ∧ (every = true ∨ (V.term j).val = none)

/-- The record of a term. -/
def recOf (ℓ born : ℕ) (τ : TermView) : Rec := ⟨(laysT ℓ τ.box (layersOf (some τ))).val, born⟩

theorem layers_high {τ : TermView} {ls : List LayerView} (h : τ.body = .high ls) : layersOf (some τ) = ls := by
  obtain ⟨t, a, bd, r, s, p⟩ := τ
  simp only at h; subst h; rfl

/-- One term. -/
theorem scan_cons (j : ℕ) (js : List ℕ) (T : Dic Rec) :
    (∀ τ, (V'.term j).val = some τ → Made every V j τ → (scanT n ℓ born every V V' (j :: js) T).val = (scanT n ℓ born every V V' js (T.putT (recOf ℓ born τ) (2 * L n) (corner n τ.box)).val).val ∧
      (scanT n ℓ born every V V' (j :: js) T).cost = 1 + ((V'.term j).cost + ((V.term j).cost + ((laysT ℓ τ.box (layersOf (some τ))).cost + ((T.putT (recOf ℓ born τ) (2 * L n) (corner n τ.box)).cost + (scanT n ℓ born every V V' js (T.putT (recOf ℓ born τ) (2 * L n) (corner n τ.box)).val).cost))))) ∧
    ((∀ τ, (V'.term j).val = some τ → ¬ Made every V j τ) → (scanT n ℓ born every V V' (j :: js) T).val = (scanT n ℓ born every V V' js T).val ∧
      (scanT n ℓ born every V V' (j :: js) T).cost = 1 + ((V'.term j).cost + ((V.term j).cost + (scanT n ℓ born every V V' js T).cost))) := by
  constructor
  · rintro τ e ⟨⟨ls, h⟩, h'⟩
    obtain ⟨t, a, bd, r, s, p⟩ := τ
    simp only at h; subst h
    have c : (every || (V.term j).val.isNone) = true := by rcases h' with h' | h' <;> simp [h']
    constructor <;>
    · simp only [scanT, val_bind, cost_bind, cost_tick, e, c, if_true]
      rfl
  · intro no
    rcases e : (V'.term j).val with _ | ⟨t, a, bd, r, s, p⟩
    · constructor <;> simp only [scanT, val_bind, cost_bind, cost_tick, e]
    · cases bd with
      | ord sd => constructor <;> simp only [scanT, val_bind, cost_bind, cost_tick, e]
      | high ls =>
        have c : (every || (V.term j).val.isNone) = false := by
          by_contra h
          rw [Bool.not_eq_false, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
          exact no _ e ⟨⟨ls, rfl⟩, h⟩
        constructor <;>
        · simp only [scanT, val_bind, cost_bind, cost_tick, e, c, Bool.false_eq_true, if_false]

open Classical in
/-- **The table after a scan.** -/
theorem scan_ok (hC : Corners n (2 * L n) V') : ∀ (js : List ℕ) (T : Dic Rec), ∀ j τ, (V'.term j).val = some τ →
    ((scanT n ℓ born every V V' js T).val.getT (2 * L n) (corner n τ.box)).val = if j ∈ js ∧ Made every V j τ then some (recOf ℓ born τ) else (T.getT (2 * L n) (corner n τ.box)).val
  | [], T, j, τ, _ => by rw [if_neg (by simp)]; rfl
  | i :: js, T, j, τ, h => by
    by_cases c : ∃ σ, (V'.term i).val = some σ ∧ Made every V i σ
    · obtain ⟨σ, s1, s2⟩ := c
      rw [((scan_cons i js T).1 σ s1 s2).1, scan_ok hC js _ j τ h, Dic.getT_putT _ _ _ _ _ (hC.1 i σ s1) (hC.1 j τ h)]
      by_cases e : j = i
      · subst e
        have : σ = τ := Option.some.inj (s1.symm.trans h)
        subst this
        rw [if_pos rfl, if_pos (⟨List.mem_cons_self, s2⟩ : j ∈ j :: js ∧ _)]
        split_ifs <;> rfl
      · have k : ¬ corner n τ.box = corner n σ.box := fun k => e (hC.2 j i τ σ h s1 k)
        rw [if_neg k]
        refine if_congr ?_ rfl rfl
        rw [List.mem_cons, or_iff_right e]
    · have c' : ∀ σ, (V'.term i).val = some σ → ¬ Made every V i σ := fun σ s m => c ⟨σ, s, m⟩
      rw [((scan_cons i js T).2 c').1, scan_ok hC js T j τ h]
      refine if_congr ?_ rfl rfl
      rw [List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd h2 (c' τ h)
        · exact ⟨h1, h2⟩

/-- **The price of a scan**: `f j` for the selectors of the term `j`. -/
theorem scan_cost {ω : ℕ} {f : ℕ → ℕ} (h1 : ∀ j, (V.term j).cost ≤ ω) (h2 : ∀ j, (V'.term j).cost ≤ ω) : ∀ (js : List ℕ) (T : Dic Rec),
    (∀ j ∈ js, ∀ τ, (V'.term j).val = some τ → Made every V j τ → (laysT ℓ τ.box (layersOf (some τ))).cost + (2 * L n + 1) ≤ f j) →
    (scanT n ℓ born every V V' js T).cost ≤ (js.map fun j => 2 * ω + 1 + f j).sum + 1
  | [], T, _ => by simp [scanT]
  | i :: js, T, h => by
    have a := h1 i; have b := h2 i
    rw [List.map_cons, List.sum_cons]
    by_cases c : ∃ σ, (V'.term i).val = some σ ∧ Made every V i σ
    · obtain ⟨σ, s1, s2⟩ := c
      have e := h i List.mem_cons_self σ s1 s2
      have p := Dic.putT_cost (recOf ℓ born σ) (2 * L n) (corner n σ.box) T
      have r := scan_cost h1 h2 js (T.putT (recOf ℓ born σ) (2 * L n) (corner n σ.box)).val fun j hj => h j (List.mem_cons_of_mem _ hj)
      rw [((scan_cons i js T).1 σ s1 s2).2]
      omega
    · have c' : ∀ σ, (V'.term i).val = some σ → ¬ Made every V i σ := fun σ s m => c ⟨σ, s, m⟩
      have r := scan_cost h1 h2 js T fun j hj => h j (List.mem_cons_of_mem _ hj)
      rw [((scan_cons i js T).2 c').2]
      omega

end RangeLIS.Short.Query
