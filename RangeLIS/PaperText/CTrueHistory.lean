import RangeLIS.PaperText.CTrue

/-! # §"The true history": the run, and `lem:true-history` -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

variable {c : Par} {Q : ℕ} {A : Arr}

/-- The events of an assignment are legal. -/
theorem legal_one {s : Skel} {a : ℕ × ℤ} (h1 : 1 ≤ a.1) (h2 : a.1 ≤ c.n) (h3 : |a.2| ≤ c.U) :
    ((s.A a.1).isSome → Legal c.n c.U s.A a.1 none false ∧ Legal c.n c.U (Function.update s.A a.1 none) a.1 (some a.2) true) ∧
    (¬ (s.A a.1).isSome → Legal c.n c.U s.A a.1 (some a.2) true) :=
  ⟨fun h => ⟨⟨h1, h2, Or.inr ⟨rfl, h, rfl⟩⟩, ⟨h1, h2, Or.inl ⟨rfl, Function.update_self .., _, rfl, h3⟩⟩⟩,
    fun h => ⟨h1, h2, Or.inl ⟨rfl, by simpa using h, _, rfl, h3⟩⟩⟩

theorem skAssign_inv (hS : 2 ≤ c.S) {s : Skel} (hs : SkInv c s) {a : ℕ × ℤ} (h1 : 1 ≤ a.1) (h2 : a.1 ≤ c.n) (h3 : |a.2| ≤ c.U) :
    SkInv c (c.skAssign s a) ∧ s.pairs ⊆ (c.skAssign s a).pairs ∧ (c.skAssign s a).pairs.length ≤ s.pairs.length + 4 ∧
    (c.skAssign s a).A = Function.update s.A a.1 (some a.2) := by
  obtain ⟨l1, l2⟩ := legal_one (s := s) h1 h2 h3
  unfold Par.skAssign
  by_cases h : (s.A a.1).isSome
  · rw [ite_eq_left h]
    obtain ⟨i1, i2, i3, i4, -⟩ := skEvent_inv hS hs (l1 h).1
    obtain ⟨j1, j2, j3, j4, -⟩ := skEvent_inv hS i1 (by rw [i4]; exact (l1 h).2)
    exact ⟨j1, fun p hp => j2 (i2 hp), by omega, by rw [j4, i4, Function.update_idem]⟩
  · rw [ite_eq_right h]
    obtain ⟨i1, i2, i3, i4, -⟩ := skEvent_inv hS hs (l2 h)
    exact ⟨i1, i2, by omega, i4⟩

/-- One assignment of the procedure. -/
theorem assign_inv {o : Ops Q} (ho : Right c.S c.M c.Y o) {χ : Fin Q → ℕ} (hS : 2 ≤ c.S) {s : St} (hs : RunInv c χ s) {a : ℕ × ℤ}
    (h1 : 1 ≤ a.1) (h2 : a.1 ≤ c.n) (h3 : |a.2| ≤ c.U)
    (hcov : ∀ p ∈ (c.skAssign s.toSkel a).pairs, Covered c.S c.M c.Y p.1 χ p.2) :
    RunInv c χ (c.assign o χ s a) ∧ (c.assign o χ s a).toSkel = c.skAssign s.toSkel a := by
  obtain ⟨l1, l2⟩ := legal_one (s := s.toSkel) h1 h2 h3
  unfold Par.skAssign at hcov ⊢; unfold Par.assign
  by_cases h : (s.A a.1).isSome
  · rw [ite_eq_left h] at hcov ⊢; rw [ite_eq_left h]
    obtain ⟨i1, i2, i3, i4, -⟩ := skEvent_inv hS hs.sk (l1 h).1
    have L2 : Legal c.n c.U (c.skEvent s.toSkel a.1 none).A a.1 (some a.2) true := by rw [i4]; exact (l1 h).2
    have j2 := (skEvent_inv hS i1 L2).2.1
    have r1 := event_inv ho hS hs (l1 h).1 fun p hp => hcov p (j2 hp)
    exact ⟨event_inv ho hS r1 L2 hcov, rfl⟩
  · rw [ite_eq_right h] at hcov ⊢; rw [ite_eq_right h]
    exact ⟨event_inv ho hS hs (l2 h) hcov, rfl⟩

theorem true_inv (hS : 2 ≤ c.S) (hA : Small c.n c.U A) {adv : List ℕ → ℕ × ℤ} (hadv : IsAdv c.n c.U adv) (i : ℕ) :
    SkInv c (c.true A adv i).1 ∧ (c.true A adv i).1.pairs.length ≤ c.n' + 4 * i ∧
    ∀ j ≤ i, (c.true A adv j).1.pairs ⊆ (c.true A adv i).1.pairs := by
  induction i with
  | zero =>
    refine ⟨skInit_inv hS hA, by simp [Par.true, Par.skInit], fun j hj => ?_⟩
    rw [Nat.le_zero.1 hj]
  | succ i ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨a1, a2, a3⟩ := hadv (c.true A adv i).2
    obtain ⟨b1, b2, b3, -⟩ := skAssign_inv hS h1 a1 a2 a3
    refine ⟨b1, ?_, fun j hj => ?_⟩
    · change (c.skAssign (c.true A adv i).1 (adv (c.true A adv i).2)).pairs.length ≤ _; omega
    · rcases hj.eq_or_lt with rfl | hj
      · exact fun _ h => h
      · exact fun p hp => b2 (h3 j (by omega) hp)

/-- The number of tails at the last boundary is the length of the array. -/
theorem report (hS : 1 ≤ c.S) (hA : Small c.n c.U A) : #(c.tails A c.n') = lisArr c.n A := by
  have hP := isPts_all hS hA
  have e : #(c.tails A c.n') = prof c.M (pts c.n c.U A) c.n' c.Y := card_tailsOf (isProf_prof hP c.n')
  rw [e, ← len_pts hA, prof, filter_true_of_mem fun p hp => ⟨(hP.pos p hp).2, (hP.key p hp).2⟩]

end RangeLIS.PaperText.Cube

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube

/-- **`lem:true-history`** (§"The true history"): "With probability at least `1-(n'+4t)(2M)²(31/32)^Q`, all point sets in the true history are covered
by their copies. If this is so, then all `t` reported lengths are right, and all operations stay within the time bounds of `thm:block`."
First part: the choice of the numbers is uniform, the array and the adversary are fixed before it. Second part: for each choice for which all pairs are
covered, after each `i ≤ t` assignments the reported lengths and the arrays are those of the true history, and every call of an operation
meets the hypotheses of `thm:block` (`Call.Good`); this is the text's reason for the time bounds. `o` is any pair of operations with the
results of `thm:block`; `lem_true_history_text` takes those of the text. The adversary chooses each assignment from all lengths reported so far.
Difference: the last claim is about the hypotheses of `thm:block` and not about steps; for the numbers of probes, seams and rebuilt rows see `CCountCube.lean`. -/
theorem lem_true_history (c : Par) (hS : 2 ≤ c.S) {A : Arr} (hA : Small c.n c.U A) {adv : List ℕ → ℕ × ℤ} (hadv : IsAdv c.n c.U adv) (t Q : ℕ) :
    1 - (c.n' + 4 * t : ℝ) * (2 * c.M) ^ 2 * (31 / 32) ^ Q ≤ Pr (fun χ : Rnd c.M Q => c.AllCov A adv t fun q => (χ q : ℕ)) ∧
    ∀ (o : Ops Q), Right c.S c.M c.Y o → ∀ χ : Fin Q → ℕ, c.AllCov A adv t χ →
      ∀ i ≤ t, (c.run o χ A adv i).2 = (c.true A adv i).2 ∧ (c.run o χ A adv i).1.toSkel = (c.true A adv i).1 ∧
        ∀ q ∈ (c.run o χ A adv i).1.calls, q.Good c.S c.M c.Y χ := by
  classical
  obtain ⟨t1, t2, t3⟩ := true_inv hS hA hadv t
  constructor
  · have h1 : Pr (fun χ : Rnd c.M Q => ¬ c.AllCov A adv t fun q => (χ q : ℕ)) ≤ (c.n' + 4 * t : ℝ) * ((2 * c.M) ^ 2 * (31 / 32) ^ Q) := by
      calc _ ≤ Pr (fun χ : Rnd c.M Q => ∃ p ∈ (c.true A adv t).1.pairs.toFinset, ¬ Covered c.S c.M c.Y p.1 (fun q => (χ q : ℕ)) p.2) :=
            Pr_mono fun χ h => by
              unfold Par.AllCov at h; push Not at h; obtain ⟨p, h2, h3⟩ := h; exact ⟨p, List.mem_toFinset.2 h2, h3⟩
        _ ≤ ∑ p ∈ (c.true A adv t).1.pairs.toFinset, Pr (fun χ : Rnd c.M Q => ¬ Covered c.S c.M c.Y p.1 (fun q => (χ q : ℕ)) p.2) := Pr_exists_le _ _
        _ ≤ ∑ _p ∈ (c.true A adv t).1.pairs.toFinset, ((2 * c.M : ℝ) ^ 2 * (31 / 32) ^ Q) := sum_le_sum fun p hp => by
            obtain ⟨H, h2, h3, h4⟩ := t1.pairs p (List.mem_toFinset.1 hp)
            rw [← h2]; exact thm_sampling hS rfl h4.pts h4.ev h4.age h3
        _ = (#(c.true A adv t).1.pairs.toFinset : ℝ) * ((2 * c.M) ^ 2 * (31 / 32) ^ Q) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (List.toFinset_card_le _).trans t2
    rw [Pr_not]; linarith
  · intro o ho χ hcov
    have main : ∀ i ≤ t, RunInv c χ (c.run o χ A adv i).1 ∧ (c.run o χ A adv i).2 = (c.true A adv i).2 ∧
        (c.run o χ A adv i).1.toSkel = (c.true A adv i).1 := by
      intro i; induction i with
      | zero => intro _; exact ⟨⟨skInit_inv hS hA, fun k _ => rfl, fun H hH => by simp [Par.run, Par.init] at hH⟩, rfl, rfl⟩
      | succ i ih =>
        intro hi
        obtain ⟨r1, r2, r3⟩ := ih (by omega)
        obtain ⟨a1, a2, a3⟩ := hadv (c.run o χ A adv i).2
        have hp : (c.skAssign (c.run o χ A adv i).1.toSkel (adv (c.run o χ A adv i).2)) = (c.true A adv (i+1)).1 := by rw [r2, r3]; rfl
        obtain ⟨s1, s2⟩ := assign_inv ho hS r1 a1 a2 a3 fun p h => hcov p (t3 (i+1) hi (by rw [← hp]; exact h))
        have s3 : (c.run o χ A adv (i+1)).1.toSkel = (c.true A adv (i+1)).1 := s2.trans hp
        refine ⟨s1, ?_, s3⟩
        change (c.run o χ A adv i).2 ++ [#((c.run o χ A adv (i+1)).1.tl c.n')] = (c.true A adv i).2 ++ [lisArr c.n (c.true A adv (i+1)).1.A]
        have e1 : (c.run o χ A adv (i+1)).1.tl c.n' = c.tails (c.run o χ A adv (i+1)).1.A c.n' := s1.tl _ le_rfl
        have e2 := report (c := c) (by omega) s1.sk.small
        change #(c.tails (c.run o χ A adv (i+1)).1.A c.n') = lisArr c.n (c.run o χ A adv (i+1)).1.A at e2
        rw [e1, e2, r2, s3]
    exact fun i hi => ⟨(main i hi).2.1, (main i hi).2.2, (main i hi).1.calls⟩

end RangeLIS.PaperText
