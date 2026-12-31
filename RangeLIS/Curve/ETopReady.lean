import RangeLIS.Curve.ETopRun
import RangeLIS.Curve.ERightRoot

/-!
# The whole structure, part 8: the numbers, from `rates_full`

**Paper:** a statement of the longer text (`thm:main`), `sec:epochs`.

`ready_of`: for one history with enough events the limits `C' n^a`, `C' n^(1+ε)`, `C' n^(curve a + ε)` with `C' = C + 260 L + 13` are never reached.  The walk through the slots at each new epoch is what `L` pays.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Top

open DynLIS.CubeOuter (lg)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Rates (Plan Run noAccounts curve)

/-- `noMaker` is never run, so nothing is claimed for it. -/
def noSpec : Spec noMaker := ⟨fun _ _ => ⟨⟨0, 0, fun _ => 0, fun _ => [], fun _ _ _ => 0⟩, fun _ => ∅, fun _ => 0, fun _ => 0, fun _ => false, fun _ _ _ _ => False⟩, fun _ _ _ _ => False⟩

theorem work_mono (R : Run) {D D' : ℕ} (h : D ≤ D') : R.work D ≤ R.work D' :=
  Nat.add_le_add (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)) (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.div_le_div_right h)))

/-- The accounts of the frame are those of the run, and one walk through the slots for each epoch. -/
theorem total_run (A : Maker) (Z : Spec A) (W : Truth) (E N : ℕ) (events file : ℕ → ℕ) {D : ℕ} (hD : D / E ≤ N) : let R := rootRun A Z W (fun _ => noAccounts) E N events file
    totalC A W E D = (R.epoch 0).build + R.work D + (D / E + 1) * (W.X + 1) := by
  intro R
  have b : ∀ k ≤ N, buildC A W E k = W.X + 1 + (R.epoch k).build := fun k hk => by
    show _ = W.X + 1 + (rootEpoch A Z W noAccounts E (min k N)).build
    rw [min_eq_left hk]; rfl
  have e : ∀ t < D, eventC A W E t = (R.epoch (t / R.E)).event (t % R.E) := fun t ht => by
    show _ = (rootEpoch A Z W noAccounts E (min (t / E) N)).event (t % E)
    rw [min_eq_left ((Nat.div_le_div_right ht.le).trans hD)]; rfl
  unfold totalC Run.work
  rw [Finset.sum_congr rfl fun k hk => b k (by have := Finset.mem_range.1 hk; omega), Finset.sum_congr rfl fun t ht => e t (Finset.mem_range.1 ht), Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_range_succ']
  show (D / E + 1) * (W.X + 1) + (∑ k ∈ Finset.range (D / E), (R.epoch (k + 1)).build + (R.epoch 0).build) + _ = _ + (_ + ∑ k ∈ Finset.range (D / E), (R.epoch (k + 1)).build) + _
  omega

theorem le_ceil {x y : ℝ} {k : ℕ} (h : (k : ℝ) ≤ x) (h' : x ≤ y) : k ≤ ⌈y⌉₊ := by exact_mod_cast (h.trans h').trans (Nat.le_ceil y)

variable {P : Plan} {Φ : Step} {Ψ : Sense Φ} {b n c k N : ℕ} {C L a ε : ℝ}

/-- **The limits are never reached.** -/
theorem ready_of (hC : 0 < C) (hL : 0 < L) (hε : 0 < ε) (hn : 1 ≤ n) (e1 : 1 ≤ P.E (c * lg n ^ k) n) (e3 : (n : ℝ) * lg n ^ 2 ≤ L * (n : ℝ) ^ a * P.E (c * lg n ^ k) n)
    {W : Truth} (hW : W.Ok b) (hWn : W.n = n) (hN : (N + 1) * P.E (c * lg n ^ k) n ≤ W.es.length)
    (H : let E := P.E (c * lg n ^ k) n; let R := P.run Ψ b n noSpec W E N (fun _ => 20 * lg n ^ 2) (fun _ => 0)
      (∀ m : ℕ, (((R.epoch 0).build + R.assign m : ℕ) : ℝ) ≤ C * ((n : ℝ) ^ (1 + ε) + m * (n : ℝ) ^ a)) ∧
      (∀ t < (N + 1) * E, ∀ x j, 0 ≤ x → x ≤ j → j ≤ (n : ℤ) → (R.ask t x j).val = (rootPlace W 0).score W t x j ∧ ((R.ask t x j).cost : ℝ) ≤ C * (n : ℝ) ^ (curve a + ε)) ∧
      ∀ i, (((R.epoch i).build + ∑ t ∈ Finset.range R.E, (R.epoch i).event t : ℕ) : ℝ) ≤ C * (n : ℝ) ^ (1 + ε)) :
    Ready (rootMaker Φ (P.par n) noMaker (P.stage n b)) (capsOf P c k (C + 260 * L + 13) a ε n) W b N (20 * lg n ^ 2) := by
  obtain ⟨r1, r2, r3⟩ := H
  have hE : (capsOf P c k (C + 260 * L + 13) a ε n).E = P.E (c * lg n ^ k) n := rfl
  have hV : (capsOf P c k (C + 260 * L + 13) a ε n).V = ⌈(C + 260 * L + 13) * (n : ℝ) ^ (1 + ε)⌉₊ := rfl
  have hU : (capsOf P c k (C + 260 * L + 13) a ε n).U = ⌈(C + 260 * L + 13) * (n : ℝ) ^ a⌉₊ := rfl
  have hQ : (capsOf P c k (C + 260 * L + 13) a ε n).Q = ⌈(C + 260 * L + 13) * (n : ℝ) ^ (curve a + ε)⌉₊ := rfl
  obtain ⟨E, qE⟩ : ∃ E, E = P.E (c * lg n ^ k) n := ⟨_, rfl⟩
  rw [← qE] at hE e1 e3 hN r1 r2 r3
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have E0 : (0 : ℝ) < E := by exact_mod_cast e1
  have p1 : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
  have pa : (0 : ℝ) ≤ (n : ℝ) ^ a := by positivity
  have pq : (0 : ℝ) ≤ (n : ℝ) ^ (curve a + ε) := by positivity
  have X1 : ((W.X + 1 : ℕ) : ℝ) ≤ 13 * n := by
    have := hW.pos.2; rw [hWn] at this
    have : W.X + 1 ≤ 13 * n := by omega
    exact_mod_cast this
  refine ⟨⟨hW, by rw [hE]; exact e1, by rw [hE]; exact hN, fun i hi => ?_⟩, fun D m hD hDN => ?_, fun D m hDN F hF x j h1 h2 h3 => ?_⟩
  · -- one epoch
    have h := r3 i
    rw [hE, hV]
    have e : buildC (rootMaker Φ (P.par n) noMaker (P.stage n b)) W E i + ∑ t ∈ Finset.range E, (rootScript (rootMaker Φ (P.par n) noMaker (P.stage n b)) W E i).price W.seed t =
        (W.X + 1) + (((P.run Ψ b n noSpec W E N (fun _ => 20 * lg n ^ 2) (fun _ => 0)).epoch i).build + ∑ t ∈ Finset.range E, ((P.run Ψ b n noSpec W E N (fun _ => 20 * lg n ^ 2) (fun _ => 0)).epoch i).event t) := by
      show _ = (W.X + 1) + ((rootEpoch _ _ W noAccounts E (min i N)).build + ∑ t ∈ Finset.range E, (rootEpoch _ _ W noAccounts E (min i N)).event t)
      rw [min_eq_left hi, ← Nat.add_assoc]; rfl
    rw [e]
    refine le_ceil (x := (C + 13) * (n : ℝ) ^ (1 + ε)) ?_ (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    rw [Nat.cast_add]
    have h' : (((((P.run Ψ b n noSpec W E N (fun _ => 20 * lg n ^ 2) (fun _ => 0)).epoch i).build + ∑ t ∈ Finset.range E, ((P.run Ψ b n noSpec W E N (fun _ => 20 * lg n ^ 2) (fun _ => 0)).epoch i).event t : ℕ)) : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) := h
    linarith
  · -- the budget
    rw [hE] at hDN ⊢
    rw [hV, hU]
    have t := total_run (rootMaker Φ (P.par n) noMaker (P.stage n b)) (rootSpec Ψ (P.par n) noSpec (P.stage n b)) W E N (fun _ => 20 * lg n ^ 2) (fun _ => 0) hDN
    have h := r1 m
    have w : (P.run Ψ b n noSpec W E N (fun _ => 20 * lg n ^ 2) (fun _ => 0)).work D ≤ (P.run Ψ b n noSpec W E N (fun _ => 20 * lg n ^ 2) (fun _ => 0)).assign m := by
      refine (work_mono _ (hD.trans_eq ?_)).trans (Nat.le_add_left _ _)
      show _ = ∑ i ∈ Finset.range m, 20 * lg n ^ 2
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have d1 : ((D / E : ℕ) : ℝ) * n ≤ 20 * m * (L * (n : ℝ) ^ a) := by
      have a1 : ((D / E : ℕ) : ℝ) * E ≤ m * (20 * lg n ^ 2) := by exact_mod_cast (Nat.div_mul_le_self D E).trans hD
      refine le_of_mul_le_mul_right ?_ E0
      calc ((D / E : ℕ) : ℝ) * n * E = ((D / E : ℕ) : ℝ) * E * n := by ring
        _ ≤ m * (20 * lg n ^ 2) * n := mul_le_mul_of_nonneg_right a1 (by linarith)
        _ = 20 * m * (n * lg n ^ 2) := by ring
        _ ≤ 20 * m * (L * (n : ℝ) ^ a * E) := mul_le_mul_of_nonneg_left e3 (by positivity)
        _ = _ := by ring
    have d2 : (((D / E + 1) * (W.X + 1) : ℕ) : ℝ) ≤ 13 * (n : ℝ) ^ (1 + ε) + m * (260 * L * (n : ℝ) ^ a) := by
      rw [Nat.cast_mul]
      calc ((D / E + 1 : ℕ) : ℝ) * ((W.X + 1 : ℕ) : ℝ) ≤ ((D / E + 1 : ℕ) : ℝ) * (13 * n) := mul_le_mul_of_nonneg_left X1 (Nat.cast_nonneg _)
        _ = 13 * n + 13 * (((D / E : ℕ) : ℝ) * n) := by rw [Nat.cast_succ]; ring
        _ ≤ 13 * (n : ℝ) ^ (1 + ε) + 13 * (20 * m * (L * (n : ℝ) ^ a)) := by linarith
        _ = _ := by ring
    have w' : (((((P.run Ψ b n noSpec W E N (fun _ => 20 * lg n ^ 2) (fun _ => 0)).epoch 0).build + (P.run Ψ b n noSpec W E N (fun _ => 20 * lg n ^ 2) (fun _ => 0)).work D : ℕ)) : ℝ) ≤ C * ((n : ℝ) ^ (1 + ε) + m * (n : ℝ) ^ a) :=
      le_trans (by exact_mod_cast Nat.add_le_add_left w _) h
    have t' : totalC (rootMaker Φ (P.par n) noMaker (P.stage n b)) W E D = ((P.run Ψ b n noSpec W E N (fun _ => 20 * lg n ^ 2) (fun _ => 0)).epoch 0).build + (P.run Ψ b n noSpec W E N (fun _ => 20 * lg n ^ 2) (fun _ => 0)).work D + (D / E + 1) * (W.X + 1) := t
    have c1 := Nat.le_ceil ((C + 260 * L + 13) * (n : ℝ) ^ (1 + ε))
    have c2 := mul_le_mul_of_nonneg_left (Nat.le_ceil ((C + 260 * L + 13) * (n : ℝ) ^ a)) (Nat.cast_nonneg (α := ℝ) m)
    have g : ((totalC (rootMaker Φ (P.par n) noMaker (P.stage n b)) W E D : ℕ) : ℝ) ≤ ((⌈(C + 260 * L + 13) * (n : ℝ) ^ (1 + ε)⌉₊ + m * ⌈(C + 260 * L + 13) * (n : ℝ) ^ a⌉₊ : ℕ) : ℝ) := by
      have z1 : 0 ≤ L * (n : ℝ) ^ (1 + ε) := by positivity
      have z2 : 0 ≤ (m : ℝ) * (n : ℝ) ^ a := by positivity
      rw [t', Nat.cast_add _ ((D / E + 1) * (W.X + 1)), Nat.cast_add ⌈_⌉₊, Nat.cast_mul m]
      linarith
    exact_mod_cast g
  · -- a query
    rw [hE] at hDN
    rw [hWn] at h3
    have lt : D < (N + 1) * E := (Nat.div_lt_iff_lt_mul e1).1 (Nat.lt_succ_of_le hDN)
    obtain ⟨v, co⟩ := r2 D lt x j h1 h2 h3
    have q : ((P.run Ψ b n noSpec W E N (fun _ => 20 * lg n ^ 2) (fun _ => 0)).ask D x j).cost ≤ (capsOf P c k (C + 260 * L + 13) a ε n).Q := by
      rw [hQ]; exact le_ceil co (mul_le_mul_of_nonneg_right (by linarith) pq)
    subst qE
    rw [read_good hF (rootSpec Ψ (P.par n) noSpec (P.stage n b)) (fun _ => noAccounts) (fun _ => 20 * lg n ^ 2) (fun _ => 0) hDN q]
    refine (congrArg (fun z : ℤ => ((z.toNat : ℕ) : ℤ)) v).trans ?_
    unfold Place.score
    simp only [Int.toNat_natCast]

end RangeLIS.Curve.Top
