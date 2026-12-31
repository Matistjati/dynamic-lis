import RangeLIS.PaperText.CCubeText

/-! # §"The total cost, amortised": the counts of the operations

"By `thm:block` one event takes … in its own block, and … in each of the at most `n'` later blocks and at each boundary. A block is built again after
`⌊S/2⌋` local events. We charge the `M` time to these events." The numbers of calls and of builds; no cost model. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

variable {c : Par} {Q : ℕ}

theorem loop_calls (o : Ops Q) (χ : Fin Q → ℕ) (cop : ℕ → Hist) (up : Bool) : ∀ m k I tl, k ≤ c.n' →
    (c.loop o χ cop up m k I tl).2.length ≤ c.n' - k := by
  intro m; induction m with
  | zero => intro k I tl _; exact Nat.zero_le _
  | succ m ih =>
    intro k I tl hk
    rcases I with _ | ⟨a, b⟩
    · exact Nat.zero_le _
    · rw [Par.loop, ite_eq_left hk]; dsimp only
      by_cases h : k + 1 ≤ c.n'
      · rw [ite_eq_left h, List.length_cons]
        have := ih (k+1) (o.ext χ (cop (k+1)) (cnt (tl k)) (cnt (Function.update tl k (moveTail c.Y up a b (tl k)) k)))
          (Function.update tl k (moveTail c.Y up a b (tl k))) h
        omega
      · rw [ite_eq_right h]; exact Nat.zero_le _

/-- One event calls one `Local` and at most `n'-1` times `External`. This holds for every choice of the random numbers. -/
theorem event_calls (hS : 1 ≤ c.S) (o : Ops Q) (χ : Fin Q → ℕ) (s : St) {h : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ c.n) (v : Option ℤ) (up : Bool) :
    (c.event o χ s h v up).calls.length ≤ s.calls.length + c.n' := by
  obtain ⟨k1, k2, -, -⟩ := Par.blockOf_spec c hS h1 h2
  have := loop_calls (c := c) o χ s.cop up (c.n' + 1) (c.blockOf h)
    (o.loc χ (c.newSet s.toSkel h v :: s.cop (c.blockOf h)) (cnt (s.tl (c.blockOf h - 1)))) s.tl k2
  unfold Par.event; dsimp only; rw [List.length_append, List.length_cons]; omega

/-- "An assignment has at most two events": the first `i` assignments call at most `2 i n'` operations of copies. -/
theorem run_calls (hS : 1 ≤ c.S) (o : Ops Q) (χ : Fin Q → ℕ) (A : Arr) {adv : List ℕ → ℕ × ℤ} (hadv : IsAdv c.n c.U adv) (i : ℕ) :
    (c.run o χ A adv i).1.calls.length ≤ 2 * i * c.n' := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    obtain ⟨a1, a2, -⟩ := hadv (c.run o χ A adv i).2
    change (c.assign o χ (c.run o χ A adv i).1 (adv (c.run o χ A adv i).2)).calls.length ≤ _
    have e : 2 * (i+1) * c.n' = 2 * i * c.n' + c.n' + c.n' := by ring
    unfold Par.assign; split_ifs
    · have h1 := event_calls hS o χ (c.run o χ A adv i).1 a1 a2 none false
      have h2 := event_calls hS o χ (c.event o χ (c.run o χ A adv i).1 (adv (c.run o χ A adv i).2).1 none false) a1 a2
        (some (adv (c.run o χ A adv i).2).2) true
      omega
    · have h1 := event_calls hS o χ (c.run o χ A adv i).1 a1 a2 (some (adv (c.run o χ A adv i).2).2) true
      omega

/-- The sum of the ages of all copies. -/
def ages (c : Par) (s : Skel) : ℕ := ∑ k ∈ Icc 1 c.n', ((s.cop k).length - 1)

/-- One event: it adds one pair and one to the ages, or it builds the block again (`b = 1`), which adds another pair and takes away `⌊S/2⌋`. -/
theorem event_ages {s : Skel} {h : ℕ} {v : Option ℤ} (hk : c.blockOf h ∈ Icc 1 c.n') (hne : s.cop (c.blockOf h) ≠ []) :
    ∃ b, (c.skEvent s h v).pairs.length = s.pairs.length + 1 + b ∧ ages c (c.skEvent s h v) + b * (c.S / 2) = ages c s + 1 := by
  have upd : ∀ H : Hist, ∑ k ∈ Icc 1 c.n', ((Function.update s.cop (c.blockOf h) H k).length - 1) + ((s.cop (c.blockOf h)).length - 1) =
      ages c s + (H.length - 1) := fun H => by
    unfold ages
    rw [← add_sum_erase _ _ hk, ← add_sum_erase (Icc 1 c.n') (fun k => (s.cop k).length - 1) hk, Function.update_self,
      sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]]
    omega
  have hl : 1 ≤ (s.cop (c.blockOf h)).length := List.length_pos_iff.2 hne
  by_cases hr : (c.newSet s h v :: s.cop (c.blockOf h)).length - 1 = c.S / 2
  · refine ⟨1, by unfold Par.skEvent; dsimp only; rw [ite_eq_left hr]; rfl, ?_⟩
    have := upd [c.newSet s h v]
    have e : ages c (c.skEvent s h v) = ∑ k ∈ Icc 1 c.n', ((Function.update s.cop (c.blockOf h) [c.newSet s h v] k).length - 1) := by
      unfold Par.skEvent ages; dsimp only; rw [ite_eq_left hr]
    rw [e]; rw [List.length_cons] at hr; rw [List.length_singleton] at this; omega
  · refine ⟨0, by unfold Par.skEvent; dsimp only; rw [ite_eq_right hr]; rfl, ?_⟩
    have := upd (c.newSet s h v :: s.cop (c.blockOf h))
    have e : ages c (c.skEvent s h v) = ∑ k ∈ Icc 1 c.n', ((Function.update s.cop (c.blockOf h) (c.newSet s h v :: s.cop (c.blockOf h)) k).length - 1) := by
      unfold Par.skEvent ages; dsimp only; rw [ite_eq_right hr]
    rw [e]; rw [List.length_cons] at this; omega

/-- **The builds after preprocessing**: `i` assignments of the true history have `e ≤ 2i` events and `b` builds with `b ⌊S/2⌋ ≤ e`; so the builds, `M` for
each, cost at most `3 S` for each event ("`M/S` to each"). The list of pairs of a copy and a point set has exactly `n' + e + b` entries. -/
theorem builds_le (hS : 2 ≤ c.S) {A : Arr} (hA : Small c.n c.U A) {adv : List ℕ → ℕ × ℤ} (hadv : IsAdv c.n c.U adv) (i : ℕ) :
    ∃ e b, e ≤ 2 * i ∧ (c.true A adv i).1.pairs.length = c.n' + e + b ∧ b * (c.S / 2) ≤ e ∧ b * c.M ≤ 3 * e * c.S := by
  have main : ∃ e b, e ≤ 2 * i ∧ (c.true A adv i).1.pairs.length = c.n' + e + b ∧ ages c (c.true A adv i).1 + b * (c.S / 2) = e := by
    induction i with
    | zero =>
      refine ⟨0, 0, le_rfl, by simp [Par.true, Par.skInit], ?_⟩
      simp [ages, Par.true, Par.skInit]
    | succ i ih =>
      obtain ⟨e, b, h1, h2, h3⟩ := ih
      have hs := (true_inv hS hA hadv i).1
      obtain ⟨a1, a2, a3⟩ := hadv (c.true A adv i).2
      obtain ⟨l1, l2⟩ := legal_one (s := (c.true A adv i).1) a1 a2 a3
      obtain ⟨k1, k2, -, -⟩ := Par.blockOf_spec c (by omega) a1 a2
      have ne : ∀ {s : Skel}, SkInv c s → s.cop (c.blockOf (adv (c.true A adv i).2).1) ≠ [] := fun hs e => by
        have := (hs.cop _ k1 k2).1; rw [e] at this; simp at this
      change ∃ e b, e ≤ 2 * (i+1) ∧ (c.skAssign (c.true A adv i).1 (adv (c.true A adv i).2)).pairs.length = c.n' + e + b ∧
        ages c (c.skAssign (c.true A adv i).1 (adv (c.true A adv i).2)) + b * (c.S / 2) = e
      unfold Par.skAssign
      by_cases h : ((c.true A adv i).1.A (adv (c.true A adv i).2).1).isSome
      · rw [ite_eq_left h]
        obtain ⟨b1, p1, p2⟩ := event_ages (v := none) (mem_Icc.2 ⟨k1, k2⟩) (ne hs)
        obtain ⟨b2, q1, q2⟩ := event_ages (v := some (adv (c.true A adv i).2).2) (mem_Icc.2 ⟨k1, k2⟩) (ne (skEvent_inv hS hs (l1 h).1).1)
        exact ⟨e + 2, b + b1 + b2, by omega, by omega, by rw [add_mul, add_mul]; omega⟩
      · rw [ite_eq_right h]
        obtain ⟨b1, p1, p2⟩ := event_ages (v := some (adv (c.true A adv i).2).2) (mem_Icc.2 ⟨k1, k2⟩) (ne hs)
        exact ⟨e + 1, b + b1, by omega, by omega, by rw [add_mul]; omega⟩
  obtain ⟨e, b, h1, h2, h3⟩ := main
  refine ⟨e, b, h1, h2, by omega, ?_⟩
  have h4 : c.S ≤ 3 * (c.S / 2) := by omega
  calc b * c.M = b * c.S * c.S := by unfold Par.M; ring
    _ ≤ b * (3 * (c.S / 2)) * c.S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4)
    _ = 3 * (b * (c.S / 2)) * c.S := by ring
    _ ≤ 3 * e * c.S := Nat.mul_le_mul_right _ (by omega)

/-- "The product of the three terms is `n`, so their sum is never less than `n^{1/3}`." -/
theorem sum_ge {S M n : ℝ} (hS : 0 < S) (hM : 0 < M) (hn : 0 ≤ n) : n ^ (1/3 : ℝ) ≤ S + M / S + n / M := by
  have h1 : 0 < M / S := div_pos hM hS
  have h2 : 0 ≤ n / M := div_nonneg hn hM.le
  have h3 : n = S * (M / S) * (n / M) := by field_simp
  have h4 : n ≤ (S + M / S + n / M) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc n = S * (M / S) * (n / M) := h3
      _ ≤ (S + M / S + n / M) * (S + M / S + n / M) * (S + M / S + n / M) :=
        mul_le_mul (mul_le_mul (by linarith) (by linarith) h1.le (by linarith)) (by linarith) h2 (by positivity)
      _ = _ := by ring
  calc n ^ (1/3 : ℝ) ≤ ((S + M / S + n / M) ^ (3 : ℝ)) ^ (1/3 : ℝ) := Real.rpow_le_rpow hn h4 (by norm_num)
    _ = _ := by rw [← Real.rpow_mul (by linarith)]; norm_num

/-! ## The hypotheses are possible -/

/-- If the copy was built from the empty set, then every set is covered, by a short window. -/
theorem covered_empty {S M Y : ℕ} (hS : 1 ≤ S) (hSM : S ≤ M) (χ : Fin Q → ℕ) (P : Finset (ℕ × ℕ)) : Covered S M Y ∅ χ P := fun x z h1 h2 => by
  have h0 : T M ∅ x z < 400 * S := by
    have : T M ∅ x z ≤ 0 := by
      rw [T_eq_len h1.le]; have : box ∅ (0, x) (M, z) = ∅ := by simp [box]
      rw [this, len_empty]; rfl
    have : (0 : ℤ) < 400 * S := by positivity
    omega
  obtain ⟨W, hW, a, b⟩ := (lem_windows hS (by omega) ⟨by simp, by simp, by simp, by simp⟩ ⟨0, by simp, hSM⟩).2.2 x z h1 h2 h0
  exact ⟨S, ⟨0, by simp, hSM⟩, W, hW, a, b, Or.inl rfl⟩

/-- A copy that was built from no points and has seen one local event: `GoodHist` is possible, and `IsPair` too. -/
example (χ : Fin Q → ℕ) : GoodHist 2 4 1 χ [{(1, 1)}, ∅] ∧ IsPair (viewOf 2 4 1 χ [{(1, 1)}, ∅] ∅ fun _ => 0) (1, 1) := by
  have h : GoodHist 2 4 1 χ [{(1, 1)}, ∅] := by
    refine ⟨by simp, fun P hP => ?_, ?_, by simp, fun P _ => covered_empty (by norm_num) (by norm_num) χ P⟩
    · rcases List.mem_cons.1 hP with rfl | hP
      · constructor <;> simp
      · rw [List.mem_singleton.1 hP]; constructor <;> simp
    · refine List.isChain_cons_cons.2 ⟨⟨(1, 1), Or.inl ⟨by simp, rfl⟩⟩, List.isChain_singleton _⟩
  exact ⟨h, h.pair (by norm_num) (by norm_num) (by norm_num) (by simp) (by simp) (by simp) ⟨rfl, fun z _ => ⟨le_rfl, by simp⟩⟩⟩

end RangeLIS.PaperText.Cube
