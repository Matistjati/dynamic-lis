import RangeLIS.Curve.KAboveNums
import RangeLIS.Curve.ETopReady

/-!
# Above one third: one run of the induction, uniformly in `S`

**Paper:** `thm:above-third`.

**`above_run`**: from the parts of one step there are `T`, `k`, `n₀` such that for all `n ≥ n₀` and all `S` with `n^(1/3+8e/3) ≤ S ≤ √n`, on every history with the dense sample: setup and the first `m` assignments cost at most `T lg^k n (n + m S)`, one epoch at most `T lg^k n · n`, and every query returns the score of the file for at most `T lg^k n · ⌈√(n/S)⌉`.

`plan_run` and `outer_of` say the same for a plan (powers of `R`, one function `S = ⌈n^α⌉`); here all estimates are inequalities between natural numbers, for each `n` and `S`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Above

open DynLIS.CubeOuter (lg)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Rates
open RangeLIS.Curve.Top

theorem Same.free {A R : Run} (S : Same A R) : (∀ m, A.assign m = R.assign m) ∧ ∀ t x j, A.ask t x j = R.ask t x j := by
  have e1 : ∀ k, (A.epoch k).build = (R.epoch k).build := fun k => (S.epoch k).2.1
  have e2 : ∀ k, (A.epoch k).event = (R.epoch k).event := fun k => (S.epoch k).2.2.1
  refine ⟨fun m => ?_, fun t x j => ?_⟩
  · simp only [Run.assign, Run.work, Run.date, S.file.1, S.file.2, S.E, e1, e2]
  · unfold Run.ask; rw [S.E, (S.epoch _).2.2.2]

/-- The specification of the group program. -/
noncomputable def aboveSpec (Φ : ℕ → Step) (Ψ : ∀ b, Sense (Φ b)) (N : Nums) (n S : ℕ) : Spec (aboveMaker Φ N n S) :=
  rootSpec (Ψ N.b) (abovePar N.e n S) noSpec (Stage.right (abovePar N.e n S) (aboveJs n S) N.b)

/-- **The run**, with `M + 1` epochs of `S R` events. -/
noncomputable def aboveRun (Φ : ℕ → Step) (Ψ : ∀ b, Sense (Φ b)) (N : Nums) (n S : ℕ) (W : Truth) (M : ℕ) : Run :=
  rootRun (aboveMaker Φ N n S) (aboveSpec Φ Ψ N n S) W (fun _ => noAccounts) (S * aboveR n S) M (fun _ => 20 * lg n ^ 2) fun _ => 0

/-- The three bounds, with one factor `T`. -/
structure Bounds (R : Run) (W : Truth) (n S M T : ℕ) : Prop where
  assign : ∀ m, (R.epoch 0).build + R.assign m ≤ T * (n + m * S)
  epoch : ∀ i, (R.epoch i).build + ∑ t ∈ Finset.range R.E, (R.epoch i).event t ≤ T * n
  ask : ∀ t < (M + 1) * R.E, ∀ x j, 0 ≤ x → x ≤ j → j ≤ (n : ℤ) → (R.ask t x j).val = (rootPlace W 0).score W t x j ∧ (R.ask t x j).cost ≤ T * aboveQ n S

/-- From the claims of the epochs to the bounds. -/
theorem bounds_of {A : Run} {n S Ep K : ℕ} (z : Sizes n S) (hE : A.E = S * aboveR n S) (hEp : Ep ≤ 2 * aboveJs n S) (h : A.Claims n S (aboveJs n S) Ep (aboveQ n S) K) :
    (∀ m, (A.epoch 0).build + A.assign m ≤ 640 * (K + 1) ^ 5 * (n + m * S)) ∧ (∀ i, (A.epoch i).build + ∑ t ∈ Finset.range A.E, (A.epoch i).event t ≤ 640 * (K + 1) ^ 5 * n) ∧
    ∀ (N : ℕ) (x j : ℤ), let e := A.epoch (N / A.E); e.G.d ≤ x → x ≤ j → j ≤ e.G.e → (A.ask N x j).val = e.G.T (N % A.E) x j ∧ (A.ask N x j).cost ≤ 640 * (K + 1) ^ 5 * aboveQ n S := by
  have hS := z.S2
  have E1 : 1 ≤ A.E := by rw [hE]; exact Nat.mul_pos (by omega) z.R1
  have En : A.E ≤ n := by rw [hE]; exact z.epoch
  have Sn : S ≤ n := (Nat.le_mul_of_pos_right _ z.R1).trans z.epoch
  have SE : S * A.E = S ^ 2 * aboveR n S := by rw [hE]; ring
  have p45 : (K + 1) ^ 4 ≤ (K + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  refine ⟨fun m => ?_, fun i => ?_, fun N x j => ?_⟩
  · refine (Proved.run_price h E1 (c := 1) (by rw [one_mul, SE]; exact z.grid) m).trans ?_
    have : n + S + S * m ≤ 2 * (n + m * S) := by have := Nat.mul_comm S m; omega
    calc 100 * (1 + 1) * (K + 1) ^ 5 * (n + S + S * m) ≤ 100 * (1 + 1) * (K + 1) ^ 5 * (2 * (n + m * S)) := Nat.mul_le_mul_left _ this
      _ = 400 * ((K + 1) ^ 5 * (n + m * S)) := by ring
      _ ≤ 640 * ((K + 1) ^ 5 * (n + m * S)) := Nat.mul_le_mul_right _ (by norm_num)
      _ = _ := by ring
  · refine (Proved.epoch_price (h.epochs i) le_rfl).trans ?_
    have : n + S + S * A.E ≤ 4 * n := by have := z.twice; omega
    calc 40 * (K + 1) ^ 4 * (n + S + S * A.E) ≤ 40 * (K + 1) ^ 5 * (4 * n) := Nat.mul_le_mul (Nat.mul_le_mul_left _ p45) this
      _ = 160 * ((K + 1) ^ 5 * n) := by ring
      _ ≤ 640 * ((K + 1) ^ 5 * n) := Nat.mul_le_mul_right _ (by norm_num)
      _ = _ := by ring
  · intro e h1 h2 h3
    have he := h.epochs (N / A.E)
    have ht : N % A.E ≤ A.E := (Nat.mod_lt N E1).le
    have hd := he.door _ ht
    refine ⟨Proved.query_right hd h1 h2 h3, ?_⟩
    obtain ⟨w, hw⟩ := he.good
    obtain ⟨Qs, hr, -⟩ := he.ruled
    refine (Proved.query_price_at (B := 2 * aboveR n S) (by omega) z.Js1 hd he.priced (fun g hg => ?_) h1 h2 h3).trans ?_
    · have c1 := records_le hr g.birth
      have c2 := he.start
      have c3 : g.birth ≤ _ := hw.birth_le hg
      have c4 := z.grid
      calc _ ≤ S ^ 2 * aboveR n S + S ^ 2 * aboveR n S := by omega
        _ = _ := by ring
    · have q1 := z.q1
      have a1 : Ep * (2 * aboveR n S) ≤ 12 * aboveQ n S := by
        calc _ ≤ 2 * aboveJs n S * (2 * aboveR n S) := Nat.mul_le_mul_right _ hEp
          _ = 4 * (aboveJs n S * aboveR n S) := by ring
          _ ≤ 4 * (3 * aboveQ n S) := Nat.mul_le_mul_left _ z.price
          _ = _ := by ring
      have a2 : 1 + aboveQ n S + S / aboveJs n S + Ep * (2 * aboveR n S) ≤ 16 * aboveQ n S := by have := z.piv; omega
      calc _ ≤ 40 * (K + 1) ^ 5 * (16 * aboveQ n S) := Nat.mul_le_mul (Nat.mul_le_mul_left _ p45) a2
        _ = _ := by ring

variable {Φ : ℕ → Step} {Ψ : ∀ b, Sense (Φ b)}

/-- **The run for all `S` at once.** -/
theorem above_run {N : Nums} (Q : Ind.Parts N.b (Φ N.b) (Ψ N.b)) (he : 0 < N.e) (he' : N.e ≤ 1 / 16) (hb : 1 < N.b * (N.e ^ 2 / 100)) : ∃ T k n₀ : ℕ, 1 ≤ T ∧ 2 ≤ n₀ ∧ ∀ n S : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 / 3 + 8 * N.e / 3) ≤ S → S ^ 2 ≤ n →
    Sizes n S ∧ ∀ (W : Truth) (M : ℕ), W.Ok N.b → W.n = n → (M + 1) * (S * aboveR n S) ≤ W.es.length → Bounds (aboveRun Φ Ψ N n S W M) W n S M (T * lg n ^ k) := by
  obtain ⟨b, hH⟩ := top_holds Q
  obtain ⟨e, hKh⟩ := Kh_pow b (N.b + 1)
  obtain ⟨n₀, n2, fit⟩ := above_fits he he' hb (c := 14 ^ (b + 1)) ((by norm_num : 2 ≤ 14 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) (by omega))) b
  refine ⟨640 * (2 * (14 ^ e + 20)) ^ 5, (e + 2) * 5, n₀, Nat.mul_pos (by norm_num) (Nat.pow_pos (by positivity)), n2, fun n S hn hx hS => ?_⟩
  have f := fit n S hn hx hS
  refine ⟨f.sizes, fun W M hW hWn hM => ?_⟩
  have lg1 : 1 ≤ lg n := Nat.le_add_left _ _
  have hbits : 1 ≤ bits n := by
    unfold bits PaperText.Below.NN; exact Nat.clog_pos (by norm_num) (by omega)
  have slack : (2 * bits n) ^ b ≤ 14 ^ (b + 1) * lg n ^ b := (bits_pow n b).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
  obtain ⟨κ₀, H⟩ := hH (abovePar N.e n S) noMaker noSpec (Stage.right (abovePar N.e n S) (aboveJs n S) N.b) N.b hbits (f.par.mono slack) f.deep (f.stage.mono slack) (fun k hk => by
    rcases hk with hk | hk
    · replace hk : (if 0 < (abovePar N.e n S).d then some (N.b, 1) else none) = some k := hk
      split_ifs at hk
      rw [← Option.some.inj hk]
    · rw [← Option.some.inj (show some (N.b, 0) = some k from hk)])
  have ok := f.par.mono (Nat.one_le_iff_ne_zero.2 (Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos lg1)).ne')
  have hE : S * aboveR n S ≤ (abovePar N.e n S).n := f.sizes.epoch
  obtain ⟨K, hK⟩ : ∃ K, K = (14 ^ e + 20) * lg n ^ (e + 2) := ⟨_, rfl⟩
  obtain ⟨a, C⟩ := root_run H f.stage.num.same.1 ok hW hWn hE hM f.rank (events := fun _ => 0) (file := fun _ => 0) fun m => by simp
  have k1 : Kh (bits (abovePar N.e n S).n) b (N.b + 1) ≤ K := by
    rw [hKh, hK]; exact (bits_pow n e).trans (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right lg1 (Nat.le_add_right _ _)))
  have k2 : 20 * lg n ^ 2 ≤ K := by rw [hK]; exact Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_right lg1 (Nat.le_add_left _ _))
  let A : Run := rootRun (aboveMaker Φ N n S) (aboveSpec Φ Ψ N n S) W a (S * aboveR n S) M (fun _ => 20 * lg n ^ 2) fun _ => 0
  have same : Same A (aboveRun Φ Ψ N n S W M) := ⟨rfl, ⟨rfl, rfl⟩, fun k => ⟨rfl, rfl, rfl, rfl⟩⟩
  have claims : A.Claims n S (aboveJs n S) (max (Stage.right (abovePar N.e n S) (aboveJs n S) N.b).N.hi (Stage.right (abovePar N.e n S) (aboveJs n S) N.b).N.lo) (aboveQ n S) K := by
    refine ⟨fun k => (C.epochs k).mono k1, fun m => ⟨?_, ?_⟩⟩
    · show ∑ _i ∈ Finset.range m, 0 ≤ _
      rw [Finset.sum_const_zero]; exact Nat.zero_le _
    · show ∑ _i ∈ Finset.range m, 20 * lg n ^ 2 ≤ _
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]; exact Nat.mul_le_mul_right _ k2
  have Ep : max (Stage.right (abovePar N.e n S) (aboveJs n S) N.b).N.hi (Stage.right (abovePar N.e n S) (aboveJs n S) N.b).N.lo ≤ 2 * aboveJs n S := by
    have i := f.inner
    have i' : (abovePar N.e n S).J 0 ≤ (abovePar N.e n S).F ^ 3 * (abovePar N.e n S).J 0 := Nat.le_mul_of_pos_left _ (Nat.pow_pos f.par.one.2.1)
    refine max_le ?_ ?_
    · show (abovePar N.e n S).J 0 ≤ _
      omega
    · show aboveJs n S + (abovePar N.e n S).F ^ 3 * (abovePar N.e n S).J 0 ≤ _
      omega
  obtain ⟨b1, b2, b3⟩ := bounds_of f.sizes (A := A) rfl Ep claims
  have big : 640 * (K + 1) ^ 5 ≤ 640 * (2 * (14 ^ e + 20)) ^ 5 * lg n ^ ((e + 2) * 5) := by
    have K1 : 1 ≤ K := by rw [hK]; exact Nat.mul_pos (by positivity) (Nat.pow_pos lg1)
    calc 640 * (K + 1) ^ 5 ≤ 640 * (2 * K) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)
      _ = _ := by rw [hK, pow_mul]; ring
  obtain ⟨s1, s2⟩ := Same.free same
  refine ⟨fun m => ?_, fun i => (b2 i).trans (Nat.mul_le_mul_right _ big), fun t ht x j h1 h2 h3 => ?_⟩
  · rw [← s1]; exact (b1 m).trans (Nat.mul_le_mul_right _ big)
  · have E1 : 0 < S * aboveR n S := Nat.mul_pos (by have := f.sizes.S2; omega) f.sizes.R1
    have ht' : t < (M + 1) * (S * aboveR n S) := ht
    have hi : t / (S * aboveR n S) ≤ M := Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul E1).2 ht')
    have hi' : (t / (S * aboveR n S) + 1) * (S * aboveR n S) ≤ W.es.length := (Nat.mul_le_mul_right _ (by omega)).trans hM
    have ei : A.epoch (t / A.E) = rootEpoch (aboveMaker Φ N n S) (aboveSpec Φ Ψ N n S) W (a (t / (S * aboveR n S))) (S * aboveR n S) (t / (S * aboveR n S)) := by
      show rootEpoch _ _ _ _ _ (min (t / (S * aboveR n S)) M) = _; rw [min_eq_left hi]; rfl
    have s := fun u (hu : u ≤ S * aboveR n S) x j h1 h2 h3 => root_shows H ok hW hWn hE hi' f.rank hu (x := x) (j := j) h1 h2 h3
    obtain ⟨-, g1, g2⟩ := s 0 (Nat.zero_le _) 0 0 le_rfl le_rfl (Int.natCast_nonneg _)
    have q := b3 t x j
    dsimp only at q
    rw [ei] at q
    obtain ⟨v, w⟩ := q (g1.le.trans h1) h2 (h3.trans ((Int.ofNat_le.2 hWn.ge).trans g2.ge))
    rw [← s2]
    refine ⟨v.trans ?_, w.trans (Nat.mul_le_mul_right _ big)⟩
    refine (s _ (Nat.mod_lt _ E1).le x j h1 h2 (by rw [hWn]; exact h3)).1.trans ?_
    show (rootPlace W 0).score W (t / (S * aboveR n S) * (S * aboveR n S) + t % (S * aboveR n S)) x j = _
    rw [Nat.mul_comm, Nat.div_add_mod]

end RangeLIS.Curve.Above
