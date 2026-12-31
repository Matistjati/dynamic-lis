module

public import RangeLIS.Corridor.CostJobSel
public import RangeLIS.Corridor.ValConv
public import RangeLIS.Corridor.ValJob

/-!
# The steps of one weighted box

`D * sig n` against the bounds of `CostJobSel.lean`. Proves `jobCostStmt`; `choose_cost`.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

open Steps

namespace W1

variable {n : ℕ}

/-! ### Numbers -/

/-- With `P = lg n * sig n`: everything is small beside `P`, and `6 P ≤ D * sig n`. -/
theorem numbers {K M D : ℕ} (h : ParOK n K M D) : 6 * (lg n * sig n) ≤ D * sig n ∧ 2 * sig n ≤ lg n * sig n ∧
    600 * (lg n * lg n) ≤ lg n * sig n ∧ 2 * lg n ≤ lg n * lg n ∧ 2 ≤ lg n := by
  have h1 := lg_ge_two n
  refine ⟨?_, Nat.mul_le_mul_right _ h1, ?_, Nat.mul_le_mul_right _ h1, h1⟩
  · rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h.Dlg
  · rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (sig_ge n).1

theorem sh_length {f : ℕ → ℤ} : ∀ {l : List Run} {lo hi : ℕ}, V1.Sh f l lo hi → l.length + lo ≤ hi + 1
  | [], _, _, h => by have h := le_of_eq h; simpa using h
  | r :: l, lo, hi, h => by
    have := sh_length h.2.2.2
    have := h.2.1
    simp only [List.length_cons]; omega

/-- A request has at least one and at most `n + 1` runs. -/
theorem runs_length {q : Req} (hq : ReqOK n q) : 1 ≤ q.runs.length ∧ q.runs.length ≤ n + 1 ∧ ∀ r ∈ q.runs, r.hi ≤ n := by
  obtain ⟨-, h1, h2, h3⟩ := hq
  have h4 := (V1.sh_runAt h3).1
  have h5 := sh_length h4
  refine ⟨?_, by omega, fun r hr => ((h4.mem r hr).2.2.1.trans h1).trans h2⟩
  cases h : q.runs with
  | nil => rw [h] at h3; exact h3.elim
  | cons r l => simp

end W1

/-! ### The statement -/

section Job

variable {n K M D : ℕ} {u w : Word} {q : Req}

theorem W1.cheap (hG : OnGrid n (u ++ w)) : W1.Cheap (splitBuild u w).val (sig n) := fun x y lo hi => W1.split_cost hG x y lo hi

theorem W1.mkJob_cost (hP : ParOK n K M D) (hG : OnGrid n (u ++ w)) (hq : ReqOK n q) :
    (mkJob (splitBuild u w).val q).cost ≤ 4 * (D * sig n) * q.runs.length ∧
      W1.selDepth (mkJob (splitBuild u w).val q).val.sel ≤ lg n := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := W1.numbers hP
  obtain ⟨h1, h2, h3⟩ := W1.runs_length hq
  obtain ⟨m, hm⟩ : ∃ m, q.runs.length = m + 1 := ⟨q.runs.length - 1, by omega⟩
  have hl := log_lt_lg (m := q.runs.length) (n := n) (by omega)
  obtain ⟨c1, c2, -⟩ := W1.mkSel_cost (H := lg n) (n := n) (W1.cheap hG) q.y (Nat.log 2 q.runs.length + 1) q.runs m hl hm
    (by rw [← hm]; exact (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le) h3
  have hj : (mkJob (splitBuild u w).val q).val.sel = (mkSel (splitBuild u w).val q.y (Nat.log 2 q.runs.length + 1 + 1) q.runs).val := by
    simp only [mkJob, val_bind, val_lenL, val_pure, (SqrtAlg.log2S_spec _).1]
  refine ⟨?_, by rw [hj]; exact c2.trans hl⟩
  simp only [mkJob, cost_bind, cost_tick, cost_lenL, val_lenL, cost_pure, (SqrtAlg.log2S_spec _).1, (SqrtAlg.log2S_spec _).2]
  change 1 + (q.runs.length + 1 + (Nat.log 2 q.runs.length + 1 + ((mkSel (splitBuild u w).val q.y (Nat.log 2 q.runs.length + 1 + 1)
    q.runs).cost + 0))) ≤ _
  have g : 2 * (m + 1) * (Nat.log 2 q.runs.length + 1) ≤ 2 * (m + 1) * lg n := Nat.mul_le_mul_left _ hl
  have e1 : lg n * (2 * sig n + 2 * lg n + 6) = 2 * (lg n * sig n) + 2 * (lg n * lg n) + 6 * lg n := by ring
  have e2 : 2 * (m + 1) * lg n = m * (2 * lg n) + 2 * lg n := by ring
  rw [e1] at c1
  have g2 : m * (2 * (lg n * sig n) + 2 * (lg n * lg n) + 6 * lg n + 7) + m * (2 * lg n) + m ≤ m * (4 * (D * sig n)) := by
    rw [← Nat.mul_add, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have e3 : 4 * (D * sig n) * (m + 1) = m * (4 * (D * sig n)) + 4 * (D * sig n) := by ring
  rw [hm, e3]
  rw [hm] at c1 g hl
  omega

theorem W1.job_best_cost (hP : ParOK n K M D) (hG : OnGrid n (u ++ w)) (hq : ReqOK n q) (x lo hi : ℕ) :
    ((mkJob (splitBuild u w).val q).val.best (splitBuild u w).val x lo hi).cost ≤ 4 * (D * sig n) := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := W1.numbers hP
  obtain ⟨-, hd⟩ := W1.mkJob_cost hP hG hq
  have hu := transferStmt u (hG.1.sublist (List.sublist_append_left _ _))
  have hw := transferStmt w (hG.1.sublist (List.sublist_append_right _ _))
  have h := W1.best_cost (y := q.y) (W1.cheap hG) x (max x lo) hi _ _ _ (V1.mkJob_ok hu hw hq) hd
  refine (show _ ≤ _ from h).trans ?_
  have g : borders (max x lo) (hi + 1) q.box.z0 q.box.z1 * W1.selDepth (mkJob (splitBuild u w).val q).val.sel ≤ 2 * lg n :=
    Nat.mul_le_mul (borders_le _ _ _ _) hd
  have g' := Nat.mul_le_mul_right (lg n + sig n + 4) g
  have e : 2 * lg n * (lg n + sig n + 4) = 2 * (lg n * lg n) + 2 * (lg n * sig n) + 8 * lg n := by ring
  omega

theorem W1.convert_cost (hP : ParOK n K M D) (hG : OnGrid n (u ++ w)) (hq : ReqOK n q) {β : ℕ}
    (hβ : ((mkJob (splitBuild u w).val q).val.convert (splitBuild u w).val).val.length ≤ 2 * q.runs.length + β) :
    ((mkJob (splitBuild u w).val q).val.convert (splitBuild u w).val).cost ≤
      8 * (D * sig n) * q.runs.length + 3 * (D * sig n) * β := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := W1.numbers hP
  obtain ⟨-, hd⟩ := W1.mkJob_cost hP hG hq
  obtain ⟨h1, -, -⟩ := W1.runs_length hq
  have hx : q.box.x1 ≤ n := (hq.1.2.2.2.trans hq.2.1).trans hq.2.2.1
  have h := W1.convGo_cost (n := n) (W1.cheap hG) (mkJob (splitBuild u w).val q).val hd hx q.runs q.box.x0
  refine (show _ ≤ _ from h).trans ?_
  change (convGo (splitBuild u w).val (mkJob (splitBuild u w).val q).val q.runs q.box.x0).val.length ≤ _ at hβ
  have g := Nat.mul_le_mul_right ((lg n + 1) * (2 * sig n + 3) + 2) hβ
  generalize (convGo (splitBuild u w).val (mkJob (splitBuild u w).val q).val q.runs q.box.x0).val.length = c at g ⊢
  generalize q.runs.length = m at *
  have e1 : (lg n + 1) * (2 * sig n + 3) + 2 = 2 * (lg n * sig n) + 3 * lg n + 2 * sig n + 5 := by ring
  have e2 : lg n * (lg n + 2) + lg n * (sig n + 1) + 7 = lg n * lg n + 3 * lg n + lg n * sig n + 7 := by ring
  rw [e1] at g ⊢
  rw [e2]
  have g1 : m * (lg n * lg n + 3 * lg n + lg n * sig n + 7) + 2 * m * (2 * (lg n * sig n) + 3 * lg n + 2 * sig n + 5) + m ≤
      8 * (D * sig n) * m := by
    have e : m * (lg n * lg n + 3 * lg n + lg n * sig n + 7) + 2 * m * (2 * (lg n * sig n) + 3 * lg n + 2 * sig n + 5) + m =
      (lg n * lg n + 3 * lg n + lg n * sig n + 7 + 2 * (2 * (lg n * sig n) + 3 * lg n + 2 * sig n + 5) + 1) * m := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (by omega)
  have g2 : β * (2 * (lg n * sig n) + 3 * lg n + 2 * sig n + 5) ≤ 3 * (D * sig n) * β := by
    rw [Nat.mul_comm β]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul] at g
  omega

end Job

/-- **the steps of one weighted box.** -/
theorem jobCostStmt : JobCostStmt := by
  intro n K M D hP u w q hG hq S J g
  have hl := V9.convert_length runsAlgStmt jobStmt (hG.1.sublist (List.sublist_append_left _ _))
    (hG.1.sublist (List.sublist_append_right _ _)) hq
  refine ⟨(W1.mkJob_cost hP hG hq).1, W1.job_best_cost hP hG hq, fun x => ?_, W1.convert_cost hP hG hq hl, hl⟩
  have h1 := W1.job_best_cost hP hG hq x q.box.z0 q.box.z1
  have h2 := W1.numbers hP
  change 1 + ((J.best S x q.box.z0 q.box.z1).cost + 0) ≤ _
  change (J.best S x q.box.z0 q.box.z1).cost ≤ _ at h1
  omega

end RangeLIS.Corridor.Alg
