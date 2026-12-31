import RangeLIS.PaperText.DBackEventS

/-! # "Every single assignment: copies in the background", 12: preprocessing, an assignment, the run

`initW_spec`: "preprocessing still takes `Õ(n)` time". `assignW_spec`: one assignment has at most two events and no build. `runW_spec`: on the event of the true history all stored objects and all
lengths are right after every assignment, and **every single assignment** takes at most `2·eventPrice + τ + 1` steps. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps Background DynLIS.CubeOuter.Slow

variable {c : Par} {Q τ b1 lam β β' B g : ℕ} {b2 : ℕ → ℕ → ℕ} {χ : Fin Q → ℕ} {Sc : Scores c.S c.M c.Y τ b1 b2} {Dc : Dict c.Y τ} {A : Arr}

/-- The second part of preprocessing: the trees of the cells, the empty logs, the orders. -/
theorem orderL_spec (Jb : RowBuilder c Q Sc Dc lam β) (hg : IsBudget c Q lam τ B β g) (hS : 1 ≤ c.S) (hA : Small c.n c.U A) {a : Array (Option ℤ)} (ha : Cells c A a) {tl : Array Dc.δ}
    (htl : ∀ j ≤ c.n', Dc.rep (c.tails A j) tl[j]!) : ∀ m k (rw : Array Row) (jb : Array (JobW Q Sc Dc)), k + m = c.n' → rw.size = c.n' + 1 → jb.size = c.n' + 1 →
    (∀ j, 1 ≤ j → j ≤ k → RowOk c A j rw[j]! ∧ JobInv c χ Sc Dc lam g ((c.skInitW A).job j) (cnt (c.tails A (j-1))) jb[j]!) →
    let r := orderL Jb χ a tl m k rw jb
    r.val.1.size = c.n' + 1 ∧ r.val.2.size = c.n' + 1 ∧
    (∀ j, 1 ≤ j → j ≤ c.n' → RowOk c A j r.val.1[j]! ∧ JobInv c χ Sc Dc lam g ((c.skInitW A).job j) (cnt (c.tails A (j-1))) r.val.2[j]!) ∧
    r.cost ≤ m * (6 * c.M + 9) + 1 := by
  intro m; induction m with
  | zero => intro k rw jb hk s1 s2 h; rw [add_zero] at hk; subst hk; exact ⟨s1, s2, h, by simp [orderL]⟩
  | succ m ih =>
    intro k rw jb hk s1 s2 h
    obtain ⟨u1, u2⟩ := row_init (k := k) ha hS
    rw [orderL]
    simp only [val_bind, cost_bind, cost_tick, val_writeA, cost_writeA, val_replicateL, cost_replicateL, val_toArrayL, cost_toArrayL, List.length_replicate]
    generalize rowS a (min ((k + 1) * c.M) c.n + 1) (rowH c) (2 ^ rowH c) (k * c.M + 1) = row at *
    have o := order_ok (χ := χ) Jb hg hA u1 (by omega) (by omega) (t := tl[k]!) (htl k (by omega)) (q := (List.replicate (c.M + 2) (default : Item Dc)).toArray) (by simp)
    have jc : (orderW Jb χ row.val (k+1) tl[k]! (List.replicate (c.M + 2) (default : Item Dc)).toArray).cnt = 0 := rfl
    generalize orderW Jb χ row.val (k+1) tl[k]! (List.replicate (c.M + 2) (default : Item Dc)).toArray = J at *
    obtain ⟨r1, r2, r3, r4⟩ := ih (k+1) (rw.setIfInBounds (k+1) row.val) (jb.setIfInBounds (k+1) J) (by omega) (by rw [Array.size_setIfInBounds, s1]) (by rw [Array.size_setIfInBounds, s2])
      (fun j j1 j2 => by
        rw [get_set _ _ _ _ (by omega), get_set _ _ _ _ (by omega)]
        by_cases e : j = k + 1
        · subst e; rw [ite_eq_left rfl, ite_eq_left rfl]
          exact ⟨u1, jc, _, o, Or.inr (by rw [jc, zero_mul, add_zero])⟩
        · rw [ite_eq_right e, ite_eq_right e]; exact h j j1 (by omega))
    refine ⟨r1, r2, r3, ?_⟩
    rw [add_mul]; omega

/-- **Preprocessing makes the right first state**, in `Õ(n'M)` steps. -/
theorem initW_spec (Bd : Builder c Q Sc Dc lam β') (Jb : RowBuilder c Q Sc Dc lam β) (hg : IsBudget c Q lam τ B β g) (hS : 1 ≤ c.S) (hA : Small c.n c.U A) {a : Array (Option ℤ)} (ha : Cells c A a) :
    RepW c χ Sc Dc lam g (c.skInitW A) (initW Bd Jb χ a).val ∧ (initW Bd Jb χ a).cost ≤ c.n' * (β' + c.M * (3 * τ + 1) + 8) + 9 + (c.n' * (6 * c.M + 9) + 4 * c.n' + 9) := by
  obtain ⟨h1, h2⟩ := initT_spec (χ := χ) Bd hS hA ha
  have eA : (initT Bd χ a).val.A = a := rfl
  unfold initW
  simp only [val_bind, cost_bind, val_pure, cost_pure, val_replicateL, cost_replicateL, val_toArrayL, cost_toArrayL, List.length_replicate, add_zero]
  generalize initT Bd χ a = T at *
  obtain ⟨r1, r2, r3, r4⟩ := orderL_spec (χ := χ) (Sc := Sc) (Q := Q) Jb hg hS hA ha (tl := T.val.tl) h1.tl c.n' 0 (List.replicate (c.n' + 1) (Row.cell none)).toArray
    (List.replicate (c.n' + 1) (default : JobW Q Sc Dc)).toArray (by omega) (by simp) (by simp) (fun j j1 j2 => by omega)
  exact ⟨⟨h1, r1, r2, fun j j1 j2 => (r3 j j1 j2).1, fun j j1 j2 => (r3 j j1 j2).2⟩, by omega⟩

/-- **One assignment on the stored state**: "an assignment has at most two events"; every step is counted, and no build is among them. -/
theorem assignW_spec (hS : 2 ≤ c.S) (hl : 1 ≤ lam) (hlam : c.Y + 1 ≤ 2 ^ lam) (hB1 : b1 ≤ B) (hB : ∀ D r, IsScale c.S c.M D → 2 * c.S ≤ D → r * D ≤ c.M → b2 D r ≤ B)
    (hg : IsBudget c Q lam τ B β g) (Jb : RowBuilder c Q Sc Dc lam β) {s : SkelW} (hs : SkInvW c s) {a : ℕ × ℤ} (h1 : 1 ≤ a.1) (h2 : a.1 ≤ c.n) (h3 : |a.2| ≤ c.U)
    (hcov : ∀ p ∈ (c.skAssignW s a).pairs, Covered c.S c.M c.Y p.1 χ p.2) {T : WSt c Q Sc Dc} (hT : RepW c χ Sc Dc lam g s T) :
    let R := assignW Jb χ (4 * c.S * Q + c.S + 2) g a T
    RepW c χ Sc Dc lam g (c.skAssignW s a) R.val.1 ∧ R.val.2 = lisArr c.n (c.skAssignW s a).A ∧ R.cost ≤ 2 * eventPrice c g + (τ + 1) := by
  have hS1 : 1 ≤ c.S := by omega
  obtain ⟨l1, l2⟩ := legal_one (s := s.toSkel) h1 h2 h3
  have eA : T.A[a.1]! = s.A a.1 := hT.main.cells.2 _ h1 h2
  have rep : ∀ {s' : SkelW} {T' : WSt c Q Sc Dc}, SkInvW c s' → RepW c χ Sc Dc lam g s' T' → (Dc.size T'.tl[c.n']!).val = lisArr c.n s'.A ∧ (Dc.size T'.tl[c.n']!).cost ≤ τ := fun hs' hT' => by
    obtain ⟨r1, r2⟩ := Dc.size_ok (hT'.main.tl c.n' le_rfl); exact ⟨r1.trans (report hS1 hs'.small), r2⟩
  intro R
  unfold Par.skAssignW at hcov ⊢
  simp only [R, assignW, val_bind, cost_bind, cost_tick, val_pure, cost_pure, add_zero, eA]
  by_cases h : (s.A a.1).isSome
  · rw [ite_eq_left h] at hcov ⊢; rw [ite_eq_left h]
    obtain ⟨i1, i2, i3, i4, -⟩ := skEventW_inv hS hs (l1 h).1
    have L2 : Legal c.n c.U (c.skEventW s a.1 none).A a.1 (some a.2) true := by rw [i4]; exact (l1 h).2
    obtain ⟨j1, j2, -⟩ := skEventW_inv hS i1 L2
    obtain ⟨u1, u2⟩ := eventW_spec (B := B) (β := β) hS hl hlam hB1 hB hg Jb hs (l1 h).1 (fun p hp => hcov p (j2 hp)) hT
    obtain ⟨w1, w2⟩ := eventW_spec (B := B) (β := β) hS hl hlam hB1 hB hg Jb i1 L2 hcov u1
    obtain ⟨r1, r2⟩ := rep j1 w1
    exact ⟨w1, r1, by omega⟩
  · rw [ite_eq_right h] at hcov ⊢; rw [ite_eq_right h]
    obtain ⟨j1, -⟩ := skEventW_inv hS hs (l2 h)
    obtain ⟨w1, w2⟩ := eventW_spec (B := B) (β := β) hS hl hlam hB1 hB hg Jb hs (l2 h) hcov hT
    obtain ⟨r1, r2⟩ := rep j1 w1
    exact ⟨w1, r1, by simp only [val_pure, cost_pure]; omega⟩

/-- **The run.** -/
theorem runW_spec (hS : 2 ≤ c.S) (hl : 1 ≤ lam) (hlam : c.Y + 1 ≤ 2 ^ lam) (hB1 : b1 ≤ B) (hB : ∀ D r, IsScale c.S c.M D → 2 * c.S ≤ D → r * D ≤ c.M → b2 D r ≤ B)
    (hg : IsBudget c Q lam τ B β g) (Jb : RowBuilder c Q Sc Dc lam β) (hA : Small c.n c.U A) {adv : List ℕ → ℕ × ℤ} (hadv : IsAdv c.n c.U adv) {t : ℕ} (hχ : c.AllCovW A adv t χ)
    {T0 : WSt c Q Sc Dc} (hT : RepW c χ Sc Dc lam g (c.skInitW A) T0) :
    let run := runW Jb χ (4 * c.S * Q + c.S + 2) g T0 adv
    (∀ i ≤ t, RepW c χ Sc Dc lam g (c.trueW A adv i).1 (run i).val.1 ∧ (run i).val.2 = (c.trueW A adv i).2) ∧
    ∀ i < t, (assignW Jb χ (4 * c.S * Q + c.S + 2) g (adv (run i).val.2) (run i).val.1).cost ≤ 2 * eventPrice c g + (τ + 1) := by
  intro run
  have step : ∀ i < t, RepW c χ Sc Dc lam g (c.trueW A adv i).1 (run i).val.1 ∧ (run i).val.2 = (c.trueW A adv i).2 →
      (RepW c χ Sc Dc lam g (c.trueW A adv (i+1)).1 (run (i+1)).val.1 ∧ (run (i+1)).val.2 = (c.trueW A adv (i+1)).2) ∧
      (assignW Jb χ (4 * c.S * Q + c.S + 2) g (adv (run i).val.2) (run i).val.1).cost ≤ 2 * eventPrice c g + (τ + 1) := fun i hi ⟨h1, h2⟩ => by
    obtain ⟨s1, -⟩ := trueW_inv hS hA hadv i
    obtain ⟨-, -, s3, -⟩ := trueW_inv hS hA hadv t
    obtain ⟨a1, a2, a3⟩ := hadv (c.trueW A adv i).2
    have hc : ∀ p ∈ (c.skAssignW (c.trueW A adv i).1 (adv (c.trueW A adv i).2)).pairs, Covered c.S c.M c.Y p.1 χ p.2 := fun p hp => hχ p (s3 (i+1) hi hp)
    obtain ⟨u1, u2, u3⟩ := assignW_spec (B := B) (β := β) hS hl hlam hB1 hB hg Jb s1 a1 a2 a3 hc h1
    rw [h2]
    refine ⟨?_, u3⟩
    have e : run (i+1) = (do
      let r ← run i
      let s ← assignW Jb χ (4 * c.S * Q + c.S + 2) g (adv r.2) r.1
      return (s.1, r.2 ++ [s.2])) := rfl
    rw [e]; simp only [val_bind, val_pure, h2]
    exact ⟨u1, by rw [u2]; rfl⟩
  have main : ∀ i ≤ t, RepW c χ Sc Dc lam g (c.trueW A adv i).1 (run i).val.1 ∧ (run i).val.2 = (c.trueW A adv i).2 := by
    intro i; induction i with
    | zero => intro _; exact ⟨hT, rfl⟩
    | succ i ih => intro hi; exact (step i (by omega) (ih (by omega))).1
  exact ⟨main, fun i hi => (step i hi (main i hi.le)).2⟩

end RangeLIS.PaperText.Cube
