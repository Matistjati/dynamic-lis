import RangeLIS.PaperText.SweepSpec

/-!
# cor:single for range queries: the proof

**`cor_single`** (`CorSingle`), from thm:worst (`RangeLIS.Headline.CorridorWorst`), as `XGap.cor_indel`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep
open Steps Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.PaperText.XGap

variable {n : ℕ}

theorem lg_pow_eps (e : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, (lg n : ℝ) ^ e ≤ K * ((n : ℝ) + 1) ^ ε := by
  obtain ⟨K, h⟩ := Corridor.phiStmt (0 + 4 * e) ε hε
  refine ⟨|K|, abs_nonneg K, fun n => ?_⟩
  have h1 : lg n ^ e * Corridor.Phi 0 n ≤ Corridor.Phi (0 + 4 * e) n := Corridor.lg_pow_mul_phi e 0 n
  have h2 : Corridor.Phi 0 n = 1 := by rw [Corridor.Phi, Nat.zero_mul, pow_zero]
  rw [h2, Nat.mul_one] at h1
  have h3 : (lg n : ℝ) ^ e ≤ Corridor.Phi (0 + 4 * e) n := by exact_mod_cast h1
  exact h3.trans ((h n).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)))

/-- "These factors go into `ε`." -/
theorem sweep_sizes (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ (x : ℝ) (n : ℕ), 0 ≤ x → x ≤ 1 →
    800000 * (lg n : ℝ) ^ 6 * (|K| * ((sizeW n : ℝ) + 1) ^ (x + ε / 2) + ((n : ℝ) + 1) ^ x) ≤ R * ((n : ℝ) + 1) ^ (x + ε) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (1 + ε)
  obtain ⟨G, G0, hG⟩ := lg_pow_eps (6 + 2 * m) (show 0 < ε / 2 by linarith)
  refine ⟨800000 * (|K| * 769 ^ m + 1) * G, fun x n h0 h1 => ?_⟩
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs : ((sizeW n : ℝ) + 1) ≤ 769 * (lg n : ℝ) ^ 2 * ((n : ℝ) + 1) := by
    have h1 := sizeW_le n
    have h2 : 1 ≤ lg n ^ 2 * (n + 1) := Nat.mul_pos (Nat.pow_pos (by have := two_le_lg n; omega)) (Nat.succ_pos n)
    have h3 : sizeW n + 1 ≤ 769 * lg n ^ 2 * (n + 1) := by
      have : 769 * lg n ^ 2 * (n + 1) = 768 * lg n ^ 2 * (n + 1) + lg n ^ 2 * (n + 1) := by ring
      omega
    exact_mod_cast h3
  have l1 : (1 : ℝ) ≤ lg n := by exact_mod_cast (show 1 ≤ lg n by have := two_le_lg n; omega)
  have hG := hG n
  generalize (lg n : ℝ) = Λ at *
  set M : ℝ := (n : ℝ) + 1
  have M1 : 1 ≤ M := by change 1 ≤ (n : ℝ) + 1; linarith
  have Mpos : 0 < M := by linarith
  have b1 : 1 ≤ 769 * Λ ^ 2 := by have := one_le_pow₀ l1 (n := 2); linarith
  have b2 : 1 ≤ Λ ^ (2 * m) := one_le_pow₀ l1
  have c1 : ((sizeW n : ℝ) + 1) ^ (x + ε / 2) ≤ 769 ^ m * Λ ^ (2 * m) * M ^ (x + ε / 2) := by
    calc _ ≤ (769 * Λ ^ 2 * M) ^ (x + ε / 2) := Real.rpow_le_rpow (by positivity) hs (by linarith)
      _ = (769 * Λ ^ 2) ^ (x + ε / 2) * M ^ (x + ε / 2) := Real.mul_rpow (by positivity) Mpos.le
      _ ≤ (769 * Λ ^ 2) ^ (m : ℝ) * M ^ (x + ε / 2) := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le b1 (by linarith)) (by positivity)
      _ = _ := by rw [Real.rpow_natCast, mul_pow, ← pow_mul]
  have c2 : M ^ x ≤ Λ ^ (2 * m) * M ^ (x + ε / 2) := by
    calc M ^ x ≤ 1 * M ^ (x + ε / 2) := by rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le M1 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right b2 (by positivity)
  calc 800000 * Λ ^ 6 * (|K| * ((sizeW n : ℝ) + 1) ^ (x + ε / 2) + M ^ x)
      ≤ 800000 * Λ ^ 6 * (|K| * (769 ^ m * Λ ^ (2 * m) * M ^ (x + ε / 2)) + Λ ^ (2 * m) * M ^ (x + ε / 2)) := by gcongr
    _ = 800000 * (|K| * 769 ^ m + 1) * Λ ^ (6 + 2 * m) * M ^ (x + ε / 2) := by ring
    _ ≤ 800000 * (|K| * 769 ^ m + 1) * (G * M ^ (ε / 2)) * M ^ (x + ε / 2) := by gcongr
    _ = 800000 * (|K| * 769 ^ m + 1) * G * (M ^ (ε / 2) * M ^ (x + ε / 2)) := by ring
    _ = _ := by rw [← Real.rpow_add Mpos]; congr 2; ring

theorem layS_holds : ∀ (qs : List (Op Edit)) (G : SwSt) (xs : List (Option ℤ)), SHolds n xs G → ∃ xs', SHolds n xs' (layS G qs)
  | [], _, xs, h => ⟨xs, h⟩
  | .edit e :: qs, _, _, h => layS_holds qs _ _ (editT_spec h e).1
  | .ask _ _ :: qs, G, _, h => layS_holds qs G _ h

theorem sum_edit {L4 L6 U m : ℝ} (h4 : L4 ≤ L6) (h6 : 1 ≤ L6) (hU : 0 ≤ U) (hm : 1 ≤ m) : 910 * L4 * (U + 1) + 750000 * L6 + 2 ≤ 800000 * L6 * (U + m) := by
  have k1 : L4 * (U + 1) ≤ L6 * (U + 1) := mul_le_mul_of_nonneg_right h4 (by linarith)
  have k2 : 0 ≤ L6 * U := mul_nonneg (by linarith) hU
  have k3 : L6 * 1 ≤ L6 * m := mul_le_mul_of_nonneg_left hm (by linarith)
  linarith [mul_add L6 U 1, mul_add L6 U m]

theorem sum_ask {L3 L6 Q m : ℝ} (h3 : L3 ≤ L6) (h6 : 1 ≤ L6) (hQ : 0 ≤ Q) (hm : 1 ≤ m) : Q + 2701 * L3 + 1 ≤ 800000 * L6 * (Q + m) := by
  have k2 : 1 * Q ≤ L6 * Q := mul_le_mul_of_nonneg_right h6 hQ
  have k3 : L6 * 1 ≤ L6 * m := mul_le_mul_of_nonneg_left hm (by linarith)
  linarith [mul_add L6 Q m]

theorem sum_start {L2 L3 L6 Z m s c c' : ℝ} (h2 : L2 ≤ L6) (h3 : L3 ≤ L6) (h6 : 1 ≤ L6) (hZ : 0 ≤ Z) (hm : 1 ≤ m) (hs : s ≤ 768 * L2 * m) (hc : c ≤ 2300 * L3 * m) (hc' : c' ≤ 10 * s) :
    1 + (c + (c' + (Z + 0))) ≤ 800000 * L6 * (Z + m) ∧ Z + (4 * s + 6 + 750000 * L6) ≤ 800000 * L6 * (Z + m) := by
  have k2 : 1 * Z ≤ L6 * Z := mul_le_mul_of_nonneg_right h6 hZ
  have k3 : L6 * 1 ≤ L6 * m := mul_le_mul_of_nonneg_left hm (by linarith)
  have k4 : L2 * m ≤ L6 * m := mul_le_mul_of_nonneg_right h2 (by linarith)
  have k5 : L3 * m ≤ L6 * m := mul_le_mul_of_nonneg_right h3 (by linarith)
  constructor <;> linarith [mul_add L6 Z m]

/-- **cor:single for range queries.** -/
theorem cor_single : CorSingle := by
  intro ε hε
  obtain ⟨K, h⟩ := Headline.CorridorWorst.2.2 (ε / 2) (by linarith)
  obtain ⟨R, hR⟩ := sweep_sizes K hε
  refine ⟨R, fun a n h0 h1 hn => ?_⟩
  intro E L xs hx adv t
  have up : ∀ x : ℝ, K * ((sizeW n : ℝ) + 1) ^ x ≤ |K| * ((sizeW n : ℝ) + 1) ^ x := fun x => mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
  obtain ⟨g1, g2⟩ := startW_spec hx
  set G := (startW n xs).val with hGdef
  have hA : (cellsOf G).length = sizeW n := g1.length_cells
  have H := h a h0 h1 (cellsOf G) _ E hA rfl
  set U : ℝ := |K| * ((sizeW n : ℝ) + 1) ^ (1 - a + ε / 2) with hU
  set Q : ℝ := |K| * ((sizeW n : ℝ) + 1) ^ (a + ε / 2) with hQ
  set Z : ℝ := |K| * ((sizeW n : ℝ) + 1) ^ (1 + ε / 2) with hZ
  have U0 : 0 ≤ U := by positivity
  have Q0 : 0 ≤ Q := by positivity
  have Z0 : 0 ≤ Z := by positivity
  have l1 : (1 : ℝ) ≤ lg n := by exact_mod_cast (show 1 ≤ lg n by have := two_le_lg n; omega)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have M1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have p6 : ∀ e : ℕ, e ≤ 6 → (lg n : ℝ) ^ e ≤ (lg n : ℝ) ^ 6 := fun e he => pow_le_pow_right₀ l1 he
  have p1 : (1 : ℝ) ≤ (lg n : ℝ) ^ 6 := one_le_pow₀ l1
  have r1 := hR (1 - a) n (by linarith) (by linarith)
  have r2 := hR a n h0 h1
  have r3 := hR 1 n (by linarith) le_rfl
  rw [← hU] at r1; rw [← hQ] at r2; rw [← hZ, Real.rpow_one] at r3
  have m1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 - a) := Real.one_le_rpow M1 (by linarith)
  have m2 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ a := Real.one_le_rpow M1 h0
  have szR : (sizeW n : ℝ) ≤ 768 * (lg n : ℝ) ^ 2 * ((n : ℝ) + 1) := by exact_mod_cast sizeW_le n
  have run0 := run_all (worV E) (n := n) (a := cellsOf G) (U := U) (Q := Q) (W := 910 * (lg n : ℝ) ^ 4) (c := 750000 * (lg n : ℝ) ^ 6) (d := 2701 * (lg n : ℝ) ^ 3)
    (fun hG e => by obtain ⟨a1, a2⟩ := editT_cost hG e; exact ⟨by exact_mod_cast a2, by exact_mod_cast a1⟩) (fun hG l r => by exact_mod_cast rangeW_cost hG l r) U0 Q0
    (fun ops o => ((H.2 ops).2.1 o.1 o.2).trans (up _)) (fun ops l r => ⟨((H.2 ops).1 l r).1, ((H.2 ops).1 l r).2.trans (up _)⟩)
  have st : ((sweepV (worV E) n).start () xs).val = (G, afterV (worV E) (cellsOf G) []) ∧ ((sweepV (worV E) n).start () xs).cost = 1 + ((startW n xs).cost + ((arrW G).cost + (((worV E).start () (cellsOf G)).cost + 0))) := by
    rw [← g2]; exact ⟨rfl, rfl⟩
  have pe := play_eq (sweepV (worV E) n) (listW n) adv t ((sweepV (worV E) n).start () xs).val xs []
  rw [st.1] at pe
  obtain ⟨t1, t2, t3⟩ := run0 (List.map Done.op (play (sweepV (worV E) n) (listW n) adv t (G, afterV (worV E) (cellsOf G) []) xs [])) G [] xs g1 rfl
  rw [← pe] at t1 t2 t3
  have eU := (sum_edit (p6 4 (by norm_num)) p1 U0 m1).trans r1
  have eQ := (sum_ask (p6 3 (by norm_num)) p1 Q0 m2).trans r2
  have run_eq : play L (listW n) adv t (L.start () xs).val xs [] = play (sweepV (worV E) n) (listW n) adv t (G, afterV (worV E) (cellsOf G) []) xs [] := by
    show play (sweepV (worV E) n) (listW n) adv t ((sweepV (worV E) n).start () xs).val xs [] = _
    rw [st.1]
  rw [run_eq]
  refine ⟨⟨t1, ?_, ?_, fun x hx l r hl => (t3 x hx l r hl).trans eQ⟩, fun x hx e he => (t2 x hx e he).trans eU⟩
  · have s1 : ((startW n xs).cost : ℝ) ≤ 2300 * (lg n : ℝ) ^ 3 * ((n : ℝ) + 1) := by exact_mod_cast startW_cost hx
    have s2 : ((arrW G).cost : ℝ) ≤ 10 * sizeW n := by exact_mod_cast arrW_cost g1
    have s3 : (((worV E).start () (cellsOf G)).cost : ℝ) ≤ Z := H.1.trans (up _)
    show (((sweepV (worV E) n).start () xs).cost : ℝ) ≤ _
    refine le_trans ?_ ((sum_start (p6 2 (by norm_num)) (p6 3 (by norm_num)) p1 Z0 M1 szR s1 s2).1.trans r3)
    rw [st.2]; push_cast; linarith
  · obtain ⟨xs', g3⟩ := layS_holds (List.map Done.op (play (sweepV (worV E) n) (listW n) adv t (G, afterV (worV E) (cellsOf G) []) xs [])) G xs g1
    refine ⟨⌊Z⌋₊ + (4 * sizeW n + 6 + 750000 * lg n ^ 6), ?_, fun e ms _ => ⟨⌊Z⌋₊, ?_, ?_⟩⟩
    · refine le_trans ?_ ((sum_start (p6 2 (by norm_num)) (p6 3 (by norm_num)) p1 Z0 M1 szR (c := 0) (c' := 10 * sizeW n) (by positivity) le_rfl).2.trans r3)
      have := Nat.floor_le Z0
      push_cast; linarith
    · rw [g2]
      exact Nat.le_floor (((H.2 _).2.2).trans (up _))
    · have c1 := (editT_cost g3 e).1
      have c2 := g3.words_le
      exact (Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_right c2 6) _) c1).trans (by omega)

end RangeLIS.PaperText.Sweep
