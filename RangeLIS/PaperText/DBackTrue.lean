import RangeLIS.PaperText.DBackHist
import RangeLIS.PaperText.CCubeText

/-! # "Every single assignment: copies in the background", 5: `lem:true-history` with `2n'+6t` in place of `n'+4t`

"In the true history of `t` assignments there are at most `2n'+2t` copies, and each event gives a new set of points to at most two of them. So in `lem:true-history` we have to replace `n'+4t` by
`2n'+6t`." And "the age of a copy is at most `S`": `SkInvW` has the ages, by the counters of `lem:background`. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Background

variable {c : Par} {Q : ℕ} {A : Arr} {h : ℕ} {v : Option ℤ} {up : Bool}

/-- What is known of the point sets `H` of a copy of block `k`: the newest one is the present set of the block, each is one event from the one before, and all pairs are in the list. -/
structure CopyInv (c : Par) (A : Arr) (L : List (Finset (ℕ × ℕ) × Finset (ℕ × ℕ))) (k : ℕ) (H : Hist) : Prop where
  head : H.head? = some (blk c.M (pts c.n c.U A) k)
  plain : Plain c H
  pairs : ∀ P ∈ H, (Hist.base H, P) ∈ L

theorem CopyInv.ne {L : List (Finset (ℕ × ℕ) × Finset (ℕ × ℕ))} {k : ℕ} {H : Hist} (h : CopyInv c A L k H) : H ≠ [] := fun e => by have := h.head; rw [e] at this; simp at this

theorem CopyInv.mono {L L' : List (Finset (ℕ × ℕ) × Finset (ℕ × ℕ))} {k : ℕ} {H : Hist} (h : CopyInv c A L k H) (hL : L ⊆ L') : CopyInv c A L' k H :=
  ⟨h.head, h.plain, fun P hP => hL (h.pairs P hP)⟩

/-- **The invariant of the true history.** `young`: a job has seen fewer than `q` local events. `age`: the present copy has seen `q` before the order, and those since. -/
structure SkInvW (c : Par) (s : SkelW) : Prop where
  small : Small c.n c.U s.A
  cop : ∀ k, 1 ≤ k → k ≤ c.n' → CopyInv c s.A s.pairs k (s.cop k)
  job : ∀ k, 1 ≤ k → k ≤ c.n' → CopyInv c s.A s.pairs k (s.job k)
  young : ∀ k, 1 ≤ k → k ≤ c.n' → (s.job k).length ≤ qq c.S
  age : ∀ k, 1 ≤ k → k ≤ c.n' → (s.cop k).length ≤ qq c.S + (s.job k).length
  pairs : ∀ p ∈ s.pairs, ∃ H, Hist.base H = p.1 ∧ H.head? = some p.2 ∧ Plain c H

theorem skInitW_inv (hS : 2 ≤ c.S) (hA : Small c.n c.U A) : SkInvW c (c.skInitW A) := by
  have h := skInit_inv hS hA
  have q : 1 ≤ qq c.S := by unfold qq; omega
  exact ⟨h.small, fun k h1 h2 => ⟨(h.cop k h1 h2).1, (h.cop k h1 h2).2.1, (h.cop k h1 h2).2.2.2⟩, fun k h1 h2 => ⟨(h.cop k h1 h2).1, (h.cop k h1 h2).2.1, (h.cop k h1 h2).2.2.2⟩,
    fun k _ _ => q, fun k _ _ => Nat.le_add_left _ _, h.pairs⟩

/-- The point sets of a copy after an event in its block. -/
theorem CopyInv.event {s : SkelW} {L L' : List (Finset (ℕ × ℕ) × Finset (ℕ × ℕ))} {H : Hist} (hS : 1 ≤ c.S) (hsm : Small c.n c.U s.A) (hl : Legal c.n c.U s.A h v up)
    (hH : CopyInv c s.A L (c.blockOf h) H) (hlen : H.length ≤ c.S) (hL : L ⊆ L') (hp : (Hist.base (c.newSet s.toSkel h v :: H), c.newSet s.toSkel h v) ∈ L') :
    CopyInv c (Function.update s.A h v) L' (c.blockOf h) (c.newSet s.toSkel h v :: H) := by
  obtain ⟨k1, -, -, -⟩ := Par.blockOf_spec c hS hl.1 hl.2.1
  refine ⟨rfl, ⟨fun P hP => ?_, ?_, by rw [List.length_cons]; omega⟩, fun P hP => ?_⟩
  · rcases List.mem_cons.1 hP with rfl | hP
    · exact isPts_block hS (hl.small hsm) k1
    · exact hH.plain.pts P hP
  · refine List.isChain_cons.2 ⟨fun y hy => ?_, hH.plain.ev⟩
    rw [hH.head] at hy; rw [← Option.some.inj hy]; exact (hl.blocks hS).2
  · rcases List.mem_cons.1 hP with rfl | hP
    · exact hp
    · rw [base_cons hH.ne]; exact hL (hH.pairs P hP)

/-- **One event keeps the invariant**, and at most three pairs are new. `C` and `J` are the point sets of the present copy and of the copy of the job, at the event. -/
theorem skEventW_inv (hS : 2 ≤ c.S) {s : SkelW} (hs : SkInvW c s) (hl : Legal c.n c.U s.A h v up) :
    let C := c.newSet s.toSkel h v :: s.cop (c.blockOf h); let J := c.newSet s.toSkel h v :: s.job (c.blockOf h); let s' := c.skEventW s h v
    SkInvW c s' ∧ s.pairs ⊆ s'.pairs ∧ s'.pairs.length ≤ s.pairs.length + 3 ∧ s'.A = Function.update s.A h v ∧
    CopyInv c s'.A s'.pairs (c.blockOf h) C ∧ CopyInv c s'.A s'.pairs (c.blockOf h) J := by
  classical
  have hS1 : 1 ≤ c.S := by omega
  have q2 : 2 * qq c.S ≤ c.S := by unfold qq; omega
  have q1 : 1 ≤ qq c.S := by unfold qq; omega
  obtain ⟨k1, k2, -, -⟩ := Par.blockOf_spec c hS1 hl.1 hl.2.1
  obtain ⟨e1, -⟩ := hl.blocks hS1
  have hsm := hl.small hs.small
  have y := hs.young _ k1 k2; have ag := hs.age _ k1 k2
  have lC := fun {L'} => (hs.cop _ k1 k2).event (L' := L') hS1 hs.small hl (by omega)
  have lJ := fun {L'} => (hs.job _ k1 k2).event (L' := L') hS1 hs.small hl (by omega)
  have other : ∀ {H : ℕ → Hist} {H' : Hist} {L}, (∀ k, 1 ≤ k → k ≤ c.n' → CopyInv c s.A s.pairs k (H k)) → s.pairs ⊆ L → ∀ k, 1 ≤ k → k ≤ c.n' → k ≠ c.blockOf h →
      CopyInv c (Function.update s.A h v) L k (Function.update H (c.blockOf h) H' k) := fun hH hL k h1 h2 h3 => by
    rw [Function.update_of_ne h3]
    have := hH k h1 h2
    exact ⟨by rw [e1 k h1 h3]; exact this.head, this.plain, fun P hP => hL (this.pairs P hP)⟩
  intro C J s'
  change ∀ {L'}, _ → _ → CopyInv c _ L' _ C at lC; change ∀ {L'}, _ → _ → CopyInv c _ L' _ J at lJ
  have pp : ∀ {L : List (Finset (ℕ × ℕ) × Finset (ℕ × ℕ))}, (∀ p ∈ L, ∃ H, Hist.base H = p.1 ∧ H.head? = some p.2 ∧ Plain c H) → ∀ {H}, CopyInv c (Function.update s.A h v) ((Hist.base H, c.newSet s.toSkel h v) :: L) (c.blockOf h) H →
      ∀ p ∈ (Hist.base H, c.newSet s.toSkel h v) :: L, ∃ H, Hist.base H = p.1 ∧ H.head? = some p.2 ∧ Plain c H := fun hL H hH p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨H, rfl, hH.head, hH.plain⟩
    · exact hL p hp
  have P1 := pp hs.pairs (lC (List.subset_cons_self _ _) List.mem_cons_self)
  have P2 := pp P1 (lJ (fun p hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)) List.mem_cons_self)
  by_cases hr : J.length - 1 = qq c.S
  · have e : s' = ⟨⟨Function.update s.A h v, Function.update s.cop (c.blockOf h) J, (c.newSet s.toSkel h v, c.newSet s.toSkel h v) :: (Hist.base J, c.newSet s.toSkel h v) :: (Hist.base C, c.newSet s.toSkel h v) :: s.pairs⟩,
        Function.update s.job (c.blockOf h) [c.newSet s.toSkel h v]⟩ := by
      change c.skEventW s h v = _; unfold Par.skEventW; dsimp only; rw [ite_eq_left hr]
    have one : ∀ {L'}, (c.newSet s.toSkel h v, c.newSet s.toSkel h v) ∈ L' → CopyInv c (Function.update s.A h v) L' (c.blockOf h) [c.newSet s.toSkel h v] := fun hp =>
      ⟨rfl, ⟨fun P hP => by rw [List.mem_singleton.1 hP]; exact isPts_block hS1 hsm k1, List.isChain_singleton _, by simp⟩, fun P hP => by rw [List.mem_singleton.1 hP]; exact hp⟩
    rw [e]
    have sub : s.pairs ⊆ (c.newSet s.toSkel h v, c.newSet s.toSkel h v) :: (Hist.base J, c.newSet s.toSkel h v) :: (Hist.base C, c.newSet s.toSkel h v) :: s.pairs :=
      fun p hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
    refine ⟨⟨hsm, fun k h1 h2 => ?_, fun k h1 h2 => ?_, fun k h1 h2 => ?_, fun k h1 h2 => ?_, ?_⟩, sub, by simp, rfl, lC sub (by simp [C, J]), lJ sub (by simp [C, J])⟩
    · by_cases h3 : k = c.blockOf h
      · subst h3; dsimp only; rw [Function.update_self]; exact lJ sub (by simp [C, J])
      · exact other hs.cop sub k h1 h2 h3
    · by_cases h3 : k = c.blockOf h
      · subst h3; dsimp only; rw [Function.update_self]; exact one (by simp)
      · exact other hs.job sub k h1 h2 h3
    · dsimp only; by_cases h3 : k = c.blockOf h
      · subst h3; rw [Function.update_self]; exact q1
      · rw [Function.update_of_ne h3]; exact hs.young k h1 h2
    · dsimp only; by_cases h3 : k = c.blockOf h
      · subst h3; rw [Function.update_self, Function.update_self]
        have : 1 ≤ J.length := by simp [J]
        simp only [List.length_singleton]; omega
      · rw [Function.update_of_ne h3, Function.update_of_ne h3]; exact hs.age k h1 h2
    · exact pp P2 (H := [c.newSet s.toSkel h v]) (one List.mem_cons_self)
  · have e : s' = ⟨⟨Function.update s.A h v, Function.update s.cop (c.blockOf h) C, (Hist.base J, c.newSet s.toSkel h v) :: (Hist.base C, c.newSet s.toSkel h v) :: s.pairs⟩,
        Function.update s.job (c.blockOf h) J⟩ := by
      change c.skEventW s h v = _; unfold Par.skEventW; dsimp only; rw [ite_eq_right hr]
    rw [e]
    have sub : s.pairs ⊆ (Hist.base J, c.newSet s.toSkel h v) :: (Hist.base C, c.newSet s.toSkel h v) :: s.pairs := fun p hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)
    have lj : J.length = (s.job (c.blockOf h)).length + 1 := rfl
    have lc : C.length = (s.cop (c.blockOf h)).length + 1 := rfl
    refine ⟨⟨hsm, fun k h1 h2 => ?_, fun k h1 h2 => ?_, fun k h1 h2 => ?_, fun k h1 h2 => ?_, P2⟩, sub, by simp, rfl, lC sub (by simp [C, J]), lJ sub (by simp [C, J])⟩
    · by_cases h3 : k = c.blockOf h
      · subst h3; dsimp only; rw [Function.update_self]; exact lC sub (by simp [C, J])
      · exact other hs.cop sub k h1 h2 h3
    · by_cases h3 : k = c.blockOf h
      · subst h3; dsimp only; rw [Function.update_self]; exact lJ sub (by simp [C, J])
      · exact other hs.job sub k h1 h2 h3
    · dsimp only; by_cases h3 : k = c.blockOf h
      · subst h3; rw [Function.update_self]; omega
      · rw [Function.update_of_ne h3]; exact hs.young k h1 h2
    · dsimp only; by_cases h3 : k = c.blockOf h
      · subst h3; rw [Function.update_self, Function.update_self]; omega
      · rw [Function.update_of_ne h3, Function.update_of_ne h3]; exact hs.age k h1 h2

theorem skAssignW_inv (hS : 2 ≤ c.S) {s : SkelW} (hs : SkInvW c s) {a : ℕ × ℤ} (h1 : 1 ≤ a.1) (h2 : a.1 ≤ c.n) (h3 : |a.2| ≤ c.U) :
    SkInvW c (c.skAssignW s a) ∧ s.pairs ⊆ (c.skAssignW s a).pairs ∧ (c.skAssignW s a).pairs.length ≤ s.pairs.length + 6 ∧ (c.skAssignW s a).A = Function.update s.A a.1 (some a.2) := by
  obtain ⟨l1, l2⟩ := legal_one (s := s.toSkel) h1 h2 h3
  unfold Par.skAssignW
  by_cases h : (s.A a.1).isSome
  · rw [ite_eq_left h]
    obtain ⟨i1, i2, i3, i4, -⟩ := skEventW_inv hS hs (l1 h).1
    obtain ⟨j1, j2, j3, j4, -⟩ := skEventW_inv hS i1 (by rw [i4]; exact (l1 h).2)
    exact ⟨j1, fun p hp => j2 (i2 hp), by omega, by rw [j4, i4, Function.update_idem]⟩
  · rw [ite_eq_right h]
    obtain ⟨i1, i2, i3, i4, -⟩ := skEventW_inv hS hs (l2 h)
    exact ⟨i1, i2, by omega, i4⟩

/-- After `i` assignments: the invariant; at most `n'+6i` pairs; the pairs before; and the array and the reports are those of `Par.true`. -/
theorem trueW_inv (hS : 2 ≤ c.S) (hA : Small c.n c.U A) {adv : List ℕ → ℕ × ℤ} (hadv : IsAdv c.n c.U adv) (i : ℕ) :
    SkInvW c (c.trueW A adv i).1 ∧ (c.trueW A adv i).1.pairs.length ≤ c.n' + 6 * i ∧ (∀ j ≤ i, (c.trueW A adv j).1.pairs ⊆ (c.trueW A adv i).1.pairs) ∧
    (c.trueW A adv i).1.A = (c.true A adv i).1.A ∧ (c.trueW A adv i).2 = (c.true A adv i).2 := by
  induction i with
  | zero =>
    refine ⟨skInitW_inv hS hA, by simp [Par.trueW, Par.skInitW, Par.skInit], fun j hj => ?_, rfl, rfl⟩
    rw [Nat.le_zero.1 hj]
  | succ i ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨a1, a2, a3⟩ := hadv (c.trueW A adv i).2
    obtain ⟨b1, b2, b3, b4⟩ := skAssignW_inv hS h1 a1 a2 a3
    have b5 := (skAssign_inv hS (true_inv hS hA hadv i).1 a1 a2 a3).2.2.2
    have eA : (c.trueW A adv (i+1)).1.A = (c.true A adv (i+1)).1.A := by
      change (c.skAssignW (c.trueW A adv i).1 (adv (c.trueW A adv i).2)).A = (c.skAssign (c.true A adv i).1 (adv (c.true A adv i).2)).A
      rw [b4, ← h5, b5, h4]
    refine ⟨b1, ?_, fun j hj => ?_, eA, ?_⟩
    · change (c.skAssignW (c.trueW A adv i).1 (adv (c.trueW A adv i).2)).pairs.length ≤ _; omega
    · rcases hj.eq_or_lt with rfl | hj
      · exact fun _ h => h
      · exact fun p hp => b2 (h3 j (by omega) hp)
    · change (c.trueW A adv i).2 ++ [lisArr c.n (c.trueW A adv (i+1)).1.A] = (c.true A adv i).2 ++ [lisArr c.n (c.true A adv (i+1)).1.A]
      rw [eA, h5]

/-- **`lem:true-history` for the copies in the background**: "we have to replace `n'+4t` by `2n'+6t`". With at least this probability all point sets in the true history are covered by their copies, the
unfinished ones included. Difference: none. -/
theorem lem_true_history_background (hS : 2 ≤ c.S) (hA : Small c.n c.U A) {adv : List ℕ → ℕ × ℤ} (hadv : IsAdv c.n c.U adv) (t Q : ℕ) :
    1 - (2 * c.n' + 6 * t : ℝ) * (2 * c.M) ^ 2 * (31 / 32) ^ Q ≤ Pr (fun χ : Rnd c.M Q => c.AllCovW A adv t fun q => (χ q : ℕ)) := by
  classical
  obtain ⟨t1, t2, -⟩ := trueW_inv hS hA hadv t
  have h1 : Pr (fun χ : Rnd c.M Q => ¬ c.AllCovW A adv t fun q => (χ q : ℕ)) ≤ (2 * c.n' + 6 * t : ℝ) * ((2 * c.M) ^ 2 * (31 / 32) ^ Q) := by
    calc _ ≤ Pr (fun χ : Rnd c.M Q => ∃ p ∈ (c.trueW A adv t).1.pairs.toFinset, ¬ Covered c.S c.M c.Y p.1 (fun q => (χ q : ℕ)) p.2) :=
          Pr_mono fun χ h => by
            unfold Par.AllCovW at h; push Not at h; obtain ⟨p, h2, h3⟩ := h; exact ⟨p, List.mem_toFinset.2 h2, h3⟩
      _ ≤ ∑ p ∈ (c.trueW A adv t).1.pairs.toFinset, Pr (fun χ : Rnd c.M Q => ¬ Covered c.S c.M c.Y p.1 (fun q => (χ q : ℕ)) p.2) := Pr_exists_le _ _
      _ ≤ ∑ _p ∈ (c.trueW A adv t).1.pairs.toFinset, ((2 * c.M : ℝ) ^ 2 * (31 / 32) ^ Q) := sum_le_sum fun p hp => by
          obtain ⟨H, h2, h3, h4⟩ := t1.pairs p (List.mem_toFinset.1 hp)
          rw [← h2]; exact thm_sampling hS rfl h4.pts h4.ev h4.age h3
      _ = (#(c.trueW A adv t).1.pairs.toFinset : ℝ) * ((2 * c.M) ^ 2 * (31 / 32) ^ Q) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : #(c.trueW A adv t).1.pairs.toFinset ≤ 2 * c.n' + 6 * t := (List.toFinset_card_le _).trans (by omega)
          exact_mod_cast this
  rw [Pr_not]; linarith

end RangeLIS.PaperText.Cube
