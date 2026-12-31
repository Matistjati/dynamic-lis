import RangeLIS.Curve.AStart

/-!
# T4: "lists of incident terms for a specified terminal and of touched terms per event" (`pick_spec`)

**Paper:** `lem:regions`.

The terms of a generation whose interval has a label, in the order of the generation.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Logs

open Steps
open DynLIS.CubeOuter (lg)

/-! ### Labels outside of the tree -/

theorem ask_below : ∀ (k : ℕ) (lo : ℤ) (T : Stab) (y : ℤ), y ≤ lo → (Stab.askT k lo T y).val = (Stab.askT k lo T lo).val
  | 0, _, _, _, _ => rfl
  | k + 1, lo, T, y, h => by
    have p : (0 : ℤ) < 2 ^ k := by positivity
    simp only [Stab.askT, val_bind, val_appendL]
    rw [if_pos (by omega), if_pos (by omega), ask_below k lo T.left y h]

theorem ask_above : ∀ (k : ℕ) (lo : ℤ) (T : Stab) (y : ℤ), lo + 2 ^ k - 1 ≤ y → (Stab.askT k lo T y).val = (Stab.askT k lo T (lo + 2 ^ k - 1)).val
  | 0, _, _, _, _ => rfl
  | k + 1, lo, T, y, h => by
    have p : (0 : ℤ) < 2 ^ k := by positivity
    have e : (2 : ℤ) ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    simp only [Stab.askT, val_bind, val_appendL]
    rw [if_neg (by omega), if_neg (by omega), ask_above k (lo + 2 ^ k) T.right y (by omega), show lo + 2 ^ (k + 1) - 1 = lo + 2 ^ k + 2 ^ k - 1 by rw [e]; ring]

/-! ### The terms -/

theorem zip_pick {α : Type} (p : α → Bool) (d : α) (L : List α) : (((L.zipIdx 0).filter fun x => p x.1).map Prod.snd).map (fun m => L.toArray.getD m d) = L.filter p := by
  rw [List.map_map]
  have e : ((L.zipIdx 0).filter fun x => p x.1).map Prod.fst = L.filter p := by
    conv_rhs => rw [← List.zipIdx_map_fst 0 L, List.filter_map]
    rfl
  rw [← e]
  refine List.map_congr_left fun x hx => ?_
  have h := List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 hx).1
  simp only [Function.comp, Array.getD_eq_getD_getElem?, List.getElem?_toArray, h, Option.getD_some]

/-- **The terms at a label**, for intervals inside of `0 < … < 2^k - 1`. -/
theorem pick_spec {k : ℕ} (f : Term → ℤ × ℤ) (L : List Term) {c : ℕ} (y : ℤ) (h : (0 ≤ y ∧ y < 2 ^ k) ∨ ∀ C ∈ L, 0 < (f C).1 ∧ (f C).2 < 2 ^ k - 1)
    (hc : L.countP (fun C => decide ((f C).1 ≤ y ∧ y ≤ (f C).2)) ≤ c) :
    let r := pickT k L.toArray (Stab.fillT k f L 0 .nil).val y
    r.val = L.filter (fun C => decide ((f C).1 ≤ y ∧ y ≤ (f C).2)) ∧ r.cost ≤ (2 * k + 12 * lg c + 20) * (r.val.length + 1) := by
  have p0 : (0 : ℤ) < 2 ^ k := by positivity
  have P : (Stab.askT k 0 (Stab.fillT k f L 0 .nil).val y).val.Perm (((L.zipIdx 0).filter fun x => decide ((f x.1).1 ≤ y ∧ y ≤ (f x.1).2)).map Prod.snd) := by
    have key : ∀ y' : ℤ, 0 ≤ y' → y' < 2 ^ k → _ := fun y' a b => Stab.fill_ask f (y := y') a b L 0 .nil
    simp only [Stab.ask_nil, List.append_nil] at key
    have nil : ∀ y' : ℤ, (y' ≤ 0 ∨ 2 ^ k - 1 ≤ y') → (∀ C ∈ L, 0 < (f C).1 ∧ (f C).2 < 2 ^ k - 1) → ((L.zipIdx 0).filter fun x => decide ((f x.1).1 ≤ y' ∧ y' ≤ (f x.1).2)) = [] := fun y' o q => by
      rw [List.filter_eq_nil_iff]
      intro x hx
      have := q x.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hx))
      simp only [decide_eq_true_eq]; omega
    by_cases c1 : 0 ≤ y ∧ y < 2 ^ k
    · exact key y c1.1 c1.2
    · have q := h.resolve_left c1
      rcases not_and_or.1 c1 with c2 | c2
      · rw [ask_below k 0 _ y (by omega)]
        refine (key 0 le_rfl p0).trans ?_
        rw [nil 0 (Or.inl le_rfl) q, nil y (Or.inl (by omega)) q]
      · rw [ask_above k 0 _ y (by omega), zero_add]
        refine (key (2 ^ k - 1) (by omega) (by omega)).trans ?_
        rw [nil _ (Or.inr le_rfl) q, nil y (Or.inr (by omega)) q]
  obtain ⟨s1, s2, s3⟩ := sortT_spec (fun a b : ℕ => decide (a ≤ b)) (Stab.askT k 0 (Stab.fillT k f L 0 .nil).val y).val
  have s2 := s2 (fun a b c => by simp only [decide_eq_true_eq]; omega) fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  have so : ((L.zipIdx 0).filter fun x => decide ((f x.1).1 ≤ y ∧ y ≤ (f x.1).2)).map Prod.snd |>.Pairwise (· < ·) := by
    have : ((L.zipIdx 0).map Prod.snd).Pairwise (· < ·) := by rw [List.zipIdx_map_snd]; exact List.pairwise_lt_range'
    exact this.sublist (List.filter_sublist.map _)
  have e : (sortT (fun a b : ℕ => decide (a ≤ b)) (Stab.askT k 0 (Stab.fillT k f L 0 .nil).val y).val).val = ((L.zipIdx 0).filter fun x => decide ((f x.1).1 ≤ y ∧ y ≤ (f x.1).2)).map Prod.snd :=
    (s1.trans P).eq_of_pairwise (fun a b _ _ h h' => le_antisymm (of_decide_eq_true h) (of_decide_eq_true h')) s2 (so.imp fun h => decide_eq_true h.le)
  have v : (pickT k L.toArray (Stab.fillT k f L 0 .nil).val y).val = L.filter (fun C => decide ((f C).1 ≤ y ∧ y ≤ (f C).2)) := by
    simp only [pickT, val_bind, val_mapL, e]; exact zip_pick (fun C => decide ((f C).1 ≤ y ∧ y ≤ (f C).2)) noTerm L
  have l : (Stab.askT k 0 (Stab.fillT k f L 0 .nil).val y).val.length = (L.filter fun C => decide ((f C).1 ≤ y ∧ y ≤ (f C).2)).length := by
    rw [← s1.length_eq, ← v]; simp only [pickT, val_bind, val_mapL, List.length_map]
  intro r
  refine ⟨v, ?_⟩
  have c1 := Stab.ask_cost k 0 y (Stab.fillT k f L 0 .nil).val
  have c2 := s3 c (by rw [l, ← List.countP_eq_length_filter]; exact hc)
  have c3 : r.cost = (Stab.askT k 0 (Stab.fillT k f L 0 .nil).val y).cost + ((sortT (fun a b : ℕ => decide (a ≤ b)) (Stab.askT k 0 (Stab.fillT k f L 0 .nil).val y).val).cost + ((sortT (fun a b : ℕ => decide (a ≤ b)) (Stab.askT k 0 (Stab.fillT k f L 0 .nil).val y).val).val.length + 1)) := by
    show (pickT _ _ _ _).cost = _
    simp only [pickT, cost_bind, cost_mapL]
  rw [show r.val = _ from v, c3, s1.length_eq]
  rw [l] at c1 c2 ⊢
  generalize (L.filter fun C => decide ((f C).1 ≤ y ∧ y ≤ (f C).2)).length = x at *
  have e1 : (2 * k + 12 * lg c + 20) * (x + 1) = 2 * k * x + 2 * k + (12 * lg c + 13) * (x + 1) + 7 * (x + 1) := by ring
  have := Nat.zero_le (2 * k * x)
  omega

end RangeLIS.Curve.Ind.Logs
