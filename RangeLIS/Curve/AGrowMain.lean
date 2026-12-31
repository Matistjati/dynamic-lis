import RangeLIS.Curve.AGrowRates

/-!
# Lists for the whole curve, part 5: the theorems

**Paper:** `cor:lists`, `cor:growth`.

**`curve_lists`** (cor:lists for thm:main), **`third_lists`** (for cor:third), **`curve_grow`** (cor:growth): each from `CurveText Φ` alone.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.BelowHalf (Service)
open RangeLIS.BelowHalf.Odds (tapes mem_tapes)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.Below.Trade (Stored)
open RangeLIS.Curve.Top

/-! ### At most `n` places, against an adversary -/

theorem Facts.lists {V : Dyn (List Bool) Arr Edit} {mem : Mem (List Bool) Arr Edit} {z : ℤ} {nb n : ℕ} {B D X U Q : ℝ} (hU : 0 ≤ D * U) (F : Facts V mem z nb ⌊(n : ℝ) ^ B⌋₊ n ((n : ℝ) ^ (-B)) (D * X) (D * U) (D * Q)) : ListsBounds V mem z B D nb n X U Q := by
  intro xs hx hv adv hadv
  have ops := fun (w : List Bool) (t : ℕ) => play_ok V (listW n) adv hadv t (V.start w xs).val xs []
  refine ⟨fun t ht => ?_, fun w hw => ⟨F.fixed.start w hw xs ⟨hx, hv⟩, fun t => ⟨F.space w hw xs hx hv _ (ops w t), fun x hx' l r hl => ?_, fun m => ?_⟩⟩⟩
  · obtain ⟨h1, h2⟩ := ideal_facts (listW n) adv hadv t xs []
    refine (F.fixed.right xs ⟨hx, hv⟩ _ h2 (h1.trans_le (Nat.le_floor ht))).trans (prob_up _ fun w h => ?_)
    change AllRight (listW n) (play V (listW n) adv t _ xs [])
    rwa [play_ideal V (listW n) adv t _ xs [] h]
  · have e := play_eq V (listW n) adv t (V.start w xs).val xs []
    dsimp only at hx'
    rw [e] at hx'
    exact F.fixed.asks w hw xs ⟨hx, hv⟩ _ (ops w t) x hx' l r hl
  · exact (F.extra.against hU hw ⟨hx, hv⟩ hadv t m).trans (le_of_eq (by ring))

theorem ListsBounds.mono {V : Dyn (List Bool) Arr Edit} {mem : Mem (List Bool) Arr Edit} {z : ℤ} {nb n : ℕ} {B D X U Q X' Q' : ℝ} (hD : 0 ≤ D) (h : ListsBounds V mem z B D nb n X U Q) (hX : X ≤ X') (hQ : Q ≤ Q') : ListsBounds V mem z B D nb n X' U Q' := by
  have x1 := mul_le_mul_of_nonneg_left hX hD
  have x2 := mul_le_mul_of_nonneg_left hQ hD
  intro xs hx hv adv hadv
  obtain ⟨h1, h2⟩ := h xs hx hv adv hadv
  refine ⟨h1, fun w hw => ⟨(h2 w hw).1.trans x1, fun t => ?_⟩⟩
  obtain ⟨⟨M, m1, m2⟩, h3, h4⟩ := (h2 w hw).2 t
  exact ⟨⟨M, m1.trans x1, m2⟩, fun x hx' l r hl => (h3 x hx' l r hl).trans x2, fun m => (h4 m).trans (by linarith)⟩

/-! ### Any length -/

/-- `(n^B + 1) (2n)^(-2B) ≤ n^(-B)`: "some answer is wrong with probability at most `2 n^B (2n)^(-2B) ≤ n^(-B)`". -/
theorem odds_sum {n t : ℕ} {B : ℝ} (hn : 2 ≤ n) (hB : 1 ≤ B) (ht : (t : ℝ) ≤ (n : ℝ) ^ B) : ((t : ℝ) + 1) * ((2 * n : ℕ) : ℝ) ^ (-(2 * B)) ≤ (n : ℝ) ^ (-B) := by
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have e1 : ((2 * n : ℕ) : ℝ) ^ (-(2 * B)) ≤ 1 / 2 * ((n : ℝ) ^ (-B) * (n : ℝ) ^ (-B)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) n0.le, ← Real.rpow_add n0, show -B + -B = -(2 * B) by ring]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (2 : ℝ) ^ (-(2 * B)) ≤ 2 ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have e2 : (n : ℝ) ^ B * (n : ℝ) ^ (-B) = 1 := by rw [← Real.rpow_add n0, add_neg_cancel, Real.rpow_zero]
  have e3 : (1 : ℝ) ≤ (n : ℝ) ^ B := Real.one_le_rpow (by linarith) (by linarith)
  calc _ ≤ (2 * (n : ℝ) ^ B) * (1 / 2 * ((n : ℝ) ^ (-B) * (n : ℝ) ^ (-B))) := mul_le_mul (by linarith) e1 (by positivity) (by positivity)
    _ = ((n : ℝ) ^ B * (n : ℝ) ^ (-B)) * (n : ℝ) ^ (-B) := by ring
    _ = _ := by rw [e2, one_mul]

/-- The random bits at hand are enough for `t + 2` builds. -/
theorem bits_enough {n t M : ℕ} {D E : ℝ} (hn : 2 ≤ n) (hD : 0 ≤ D) (hE : 8192 * D ≤ E) (hM : ((t : ℝ) + 1) * (E * Real.logb 2 ((n + t : ℕ) : ℝ) ^ 6) ≤ M) : (t + 2) * ⌊64 * D * Real.logb 2 ((n + t + 1 : ℕ) : ℝ) ^ 6⌋₊ ≤ M := by
  have f := Nat.floor_le (a := 64 * D * Real.logb 2 ((n + t + 1 : ℕ) : ℝ) ^ 6) (by positivity)
  have g : Real.logb 2 ((n + t + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 ((n + t : ℕ) : ℝ) := by
    have x2 : (2 : ℝ) ≤ ((n + t : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + t)
    calc _ ≤ Real.logb 2 (((n + t : ℕ) : ℝ) ^ 2) := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by rw [Nat.cast_succ]; nlinarith)
      _ = _ := by rw [Real.logb_pow]; norm_num
  have g0 : 0 ≤ Real.logb 2 ((n + t + 1 : ℕ) : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n + t + 1))
  have L0 : 0 ≤ Real.logb 2 ((n + t : ℕ) : ℝ) ^ 6 := by positivity
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have : ((t + 2 : ℕ) : ℝ) * ((⌊64 * D * Real.logb 2 ((n + t + 1 : ℕ) : ℝ) ^ 6⌋₊ : ℕ) : ℝ) ≤ M := by
    refine le_trans ?_ hM
    calc _ ≤ (2 * ((t : ℝ) + 1)) * (64 * D * (2 * Real.logb 2 ((n + t : ℕ) : ℝ)) ^ 6) := by
          refine mul_le_mul (by rw [Nat.cast_add, Nat.cast_ofNat]; linarith) (f.trans (by gcongr)) (Nat.cast_nonneg _) (by positivity)
      _ = ((t : ℝ) + 1) * (8192 * D * Real.logb 2 ((n + t : ℕ) : ℝ) ^ 6) := by ring
      _ ≤ _ := by gcongr
  exact_mod_cast this

/-- **Building again**, for any structures with the bounds of `lists_facts`. -/
theorem grow_facts {S : ℕ → Service (List Bool)} {St : ℕ → Stored} {b : ℕ} {B D c a θ q : ℝ} (hB : 1 ≤ B) (hD : 0 ≤ D) (hc : 0 ≤ c) (log6 : ∀ x : ℝ, 1 ≤ x → Real.logb 2 x ^ 6 ≤ c * x ^ (1 : ℝ))
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (ha : θ ≤ a) (ha' : a ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 2) {n : ℕ} (hn : 2 ≤ n) (z : ℤ)
    (H : ∀ m : ℕ, 2 ≤ m → (tapeBits b (2 * slotN m) : ℝ) ≤ D * Real.logb 2 m ^ 6 ∧
      Facts (listOf S m z) (listMem St m z) z (tapeBits b (2 * slotN m)) ⌊(m : ℝ) ^ (2 * B)⌋₊ m ((m : ℝ) ^ (-(2 * B))) (D * (m : ℝ) ^ (1 + θ)) (D * (m : ℝ) ^ a) (D * (m : ℝ) ^ q)) :
    GrowBounds (growOf S b n z) (growMem S St b n z) z B (growC D c) n (1 + θ) a q := by
  intro xs hx hv adv hadv t M hM run bound
  obtain ⟨G, Sh⟩ := grows_of hB hD hc log6 hθ hθ' ha ha' hq hq' hn z (n + t + 1) H
  have pc := payC_nonneg hD hc hθ hθ'
  have mx : max n xs.length = n := max_eq_left hx
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have δ0 : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (-(2 * B)) := by positivity
  have hM' := bits_enough hn hD (E := growC D c) (by unfold growC; linarith) hM
  have hM1 := le_trans (Nat.mul_le_mul_right _ (by omega : t + 1 ≤ t + 2)) hM'
  obtain ⟨r1, r2⟩ := grow_all G δ0 hv hadv (t := t) (m := M) (by rw [mx]; omega) hM1
  rw [mx] at r2
  refine ⟨fun ht => le_trans ?_ (r1 (Nat.le_floor ht)), fun w hw => ⟨(r2 w hw).1.trans ?_, ⟨(r2 w hw).2.asks, ?_⟩, ?_⟩⟩
  · linarith [odds_sum hn hB ht]
  · -- the first build
    have p := Sh.pay n n le_rfl le_rfl (by omega)
    have half : ((n / 2 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n / 2 + 1 ≤ n)
    have f : (n : ℝ) ^ (1 + θ) = n * (n : ℝ) ^ θ := by rw [Real.rpow_add (by linarith), Real.rpow_one]
    have g : ((n / 2 + 1 : ℕ) : ℝ) * (payC D c * (n : ℝ) ^ θ) ≤ payC D c * (n : ℝ) ^ (1 + θ) := by
      rw [f]
      calc _ ≤ (n : ℝ) * (payC D c * (n : ℝ) ^ θ) := mul_le_mul_of_nonneg_right half (by positivity)
        _ = _ := by ring
    have h : payC D c * (n : ℝ) ^ (1 + θ) ≤ growC D c * (n : ℝ) ^ (1 + θ) := mul_le_mul_of_nonneg_right (by unfold growC; linarith) (by positivity)
    have P0 : 0 ≤ D * ((2 * n : ℕ) : ℝ) ^ (1 + θ) := by positivity
    linarith
  · -- all updates together
    have l : ((run w).map Done.op).length = t := by rw [List.length_map]; exact length_play _ _ adv t _ xs []
    have s := grow_sum G Sh t ((run w).map Done.op) l.le w xs hv (play_ok _ freeW adv hadv t _ xs []) (by rw [l, mx]; omega) (by rw [l, mem_tapes.1 hw]; exact hM1)
    have e : playOn (growOf S b n z) freeW ((growOf S b n z).start w xs).val xs ((run w).map Done.op) = run w := (play_eq (growOf S b n z) freeW adv t _ xs []).symm
    dsimp only at s
    change psum every (fun d => (d.steps : ℝ)) (playOn (growOf S b n z) freeW ((growOf S b n z).start w xs).val xs ((run w).map Done.op)) ≤ _ + psum every _ (playOn (growOf S b n z) freeW ((growOf S b n z).start w xs).val xs ((run w).map Done.op)) at s
    rw [e, mx] at s
    refine s.trans (add_le_add ?_ le_rfl)
    have p := mul_le_mul_of_nonneg_left (pow_scale (s := 2) (x := 1 + θ) (N := ((2 * n : ℕ) : ℝ)) (n := n) (by norm_num) (by linarith) (by linarith) (Nat.cast_nonneg _) (by push_cast; exact le_rfl) (by linarith)) hD
    have : 4 * D * (n : ℝ) ^ (1 + θ) ≤ growC D c * (n : ℝ) ^ (1 + θ) := mul_le_mul_of_nonneg_right (by unfold growC; linarith) (by positivity)
    linarith
  · -- the memory
    intro qs
    have len : qs.length = t := by simp only [qs, List.length_map]; exact length_play _ _ adv t _ xs []
    obtain ⟨ℓ, Z, m1, m2, m3⟩ := grow_mem (PM := fun ℓ => D * ((2 * ℓ : ℕ) : ℝ) ^ (1 + θ)) (mem := fun ℓ => listMem St (2 * ℓ) z) G
      (fun ℓ hℓ _ u hu ys hy hvy rs hrs => by
        rw [(bitsC_spec b (by omega)).1] at hu
        exact (H (2 * ℓ) (by omega)).2.space u hu ys hy hvy rs hrs) t qs len.le w xs hv (play_ok _ freeW adv hadv t _ xs []) (by rw [len, mx]) (by rw [len, mem_tapes.1 hw]; exact hM')
    refine ⟨Z, m2.trans ?_, m3⟩
    obtain ⟨g1, g2, -⟩ := near_le hD hc hθ hθ' (by omega) m1 (x := 1 + θ) (by linarith) (by linarith)
    obtain ⟨-, -, g3⟩ := near_le hD hc hθ hθ' (by omega) m1 (x := θ) hθ (by linarith)
    have g4 := g3 le_rfl
    set m := (dataOn freeW xs qs).length
    have x1 : (1 : ℝ) ≤ ((max n m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ max n m)
    have w3 : ((ℓ / 2 + 1 : ℕ) : ℝ) ≤ 2 * ((max n m : ℕ) : ℝ) := by exact_mod_cast (by have := m1.2; omega : ℓ / 2 + 1 ≤ 2 * max n m)
    have f : ((max n m : ℕ) : ℝ) ^ (1 + θ) = ((max n m : ℕ) : ℝ) * ((max n m : ℕ) : ℝ) ^ θ := by rw [Real.rpow_add (by linarith), Real.rpow_one]
    have e3 : ((ℓ / 2 + 1 : ℕ) : ℝ) * (payC D c * (ℓ : ℝ) ^ θ) ≤ 32 * payC D c * ((max n m : ℕ) : ℝ) ^ (1 + θ) := by
      rw [f]
      calc _ ≤ (2 * ((max n m : ℕ) : ℝ)) * (16 * payC D c * ((max n m : ℕ) : ℝ) ^ θ) := mul_le_mul w3 g4 (by positivity) (by positivity)
        _ = _ := by ring
    have : (16 * D + 3 + 32 * payC D c) * ((max n m : ℕ) : ℝ) ^ (1 + θ) ≤ growC D c * ((max n m : ℕ) : ℝ) ^ (1 + θ) := mul_le_mul_of_nonneg_right (by unfold growC; linarith) (by positivity)
    simp only [bound]
    linarith

/-- Greater exponents. -/
theorem GrowBounds.mono {V : Dyn (List Bool) Arr Edit} {mem : Mem (List Bool) Arr Edit} {z : ℤ} {n : ℕ} {B D x u q x' q' : ℝ} (hD : 0 ≤ D) (hn : 1 ≤ n) (h : GrowBounds V mem z B D n x u q) (hx : x ≤ x') (hq : q ≤ q') : GrowBounds V mem z B D n x' u q' := by
  have up : ∀ {e e' : ℝ}, e ≤ e' → ∀ m : ℕ, 1 ≤ m → D * (m : ℝ) ^ e ≤ D * (m : ℝ) ^ e' := fun he m hm => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) he) hD
  have mx : ∀ m : ℕ, 1 ≤ max n m := fun m => hn.trans (le_max_left _ _)
  intro xs hl hv adv hadv t M hM
  obtain ⟨h1, h2⟩ := h xs hl hv adv hadv t M hM
  refine ⟨h1, fun w hw => ?_⟩
  obtain ⟨k1, k2, Z, k3, k4⟩ := h2 w hw
  exact ⟨k1.trans (up hx n hn), ⟨fun d hd l r hl => (k2.asks d hd l r hl).trans (up hq _ (mx _)), k2.sum.trans (add_le_add (up hx n hn) le_rfl)⟩, Z, k3.trans (up hx _ (mx _)), k4⟩

end RangeLIS.PaperText.XGap

namespace RangeLIS.Curve.Top

open RangeLIS.BelowHalf (Service)
open RangeLIS.PaperText.Below.Trade (Stored)
open RangeLIS.PaperText.XGap
open RangeLIS.Gap (slotN)
open RangeLIS.Curve.Ind (Step)

theorem CurveBounds.up {S : Service (List Bool)} {St : Stored} {B D D' X U V : ℝ} {nb n : ℕ} (h : CurveBounds S St B D nb n X U V) (hD : D ≤ D') (hX : 0 ≤ X) (hU : 0 ≤ U) (hV : 0 ≤ V) : CurveBounds S St B D' nb n X U V := by
  have x1 := mul_le_mul_of_nonneg_right hD hX
  have x2 := mul_le_mul_of_nonneg_right hD hV
  intro A adv ha
  obtain ⟨h1, h2⟩ := h A adv ha
  refine ⟨h1, fun w hw => ⟨(h2 w hw).1.trans x1, fun t => ?_⟩⟩
  obtain ⟨⟨M, m1, m2⟩, h3, h4⟩ := (h2 w hw).2 t
  exact ⟨⟨M, m1.trans x1, m2⟩, fun x hx l r hl => (h3 x hx l r hl).trans x2, fun m => (h4 m).trans (mul_le_mul_of_nonneg_right hD (by positivity))⟩

/-- The exponents of the text: "`β(α') ≤ β(α) + 2 (α - α')`". -/
theorem exps {a ε : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 < ε) : 0 < lessA a ε ∧ lessA a ε ≤ 1 ∧ 0 < halfE a ε ∧ halfE a ε ≤ 1 ∧ halfE a ε ≤ a ∧ halfE a ε ≤ ε ∧ lessA a ε + min ε a / 4 = a ∧ min ε a / 4 ≤ Rates.curve (lessA a ε) + halfE a ε ∧
    Rates.curve (lessA a ε) + halfE a ε ≤ 2 ∧ Rates.curve (lessA a ε) + halfE a ε ≤ Rates.curve a + ε := by
  have e0 : 0 < min ε a := lt_min hε ha
  have e1 := min_le_left ε a
  have e2 := min_le_right ε a
  unfold lessA halfE Rates.curve
  have c0 : 0 ≤ (1 - (a - min ε a / 4)) / 2 := by linarith
  have c1 := le_max_right (1 - 2 * (a - min ε a / 4)) ((1 - (a - min ε a / 4)) / 2)
  have c2 : max (1 - 2 * (a - min ε a / 4)) ((1 - (a - min ε a / 4)) / 2) ≤ 1 := max_le (by linarith) (by linarith)
  have c3 : max (1 - 2 * (a - min ε a / 4)) ((1 - (a - min ε a / 4)) / 2) ≤ max (1 - 2 * a) ((1 - a) / 2) + min ε a / 2 :=
    max_le (by linarith [le_max_left (1 - 2 * a) ((1 - a) / 2)]) (by linarith [le_max_right (1 - 2 * a) ((1 - a) / 2)])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- `CurveText` for the exponents of the text and the number `B + 3`, with a constant `≥ 0`, and the lists that follow. -/
theorem curve_facts {Φ : ℕ → Step} (h : CurveText Φ) {a ε B : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 < ε) (hB : 1 ≤ B) : ∃ (P : Rates.Plan) (b c k : ℕ) (C D : ℝ) (n₀ : ℕ), let Z := innerText Φ P b c k C a ε n₀
    0 ≤ D ∧ ∀ n : ℕ, 2 ≤ n → (tapeBits b (2 * slotN n) : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧ ∀ z : ℤ,
      Facts (listOf (fun N => (Z N).S) n z) (listMem (fun N => (Z N).stored) n z) z (tapeBits b (2 * slotN n)) ⌊(n : ℝ) ^ B⌋₊ n ((n : ℝ) ^ (-B)) (D * (n : ℝ) ^ (1 + halfE a ε)) (D * (n : ℝ) ^ a) (D * (n : ℝ) ^ (Rates.curve (lessA a ε) + halfE a ε)) := by
  obtain ⟨x1, x2, x3, x4, -, -, x7, x8, x9, -⟩ := exps ha ha' hε
  obtain ⟨P, b, c, k, C, D, n₀, H⟩ := h (lessA a ε) (halfE a ε) (B + 3) x1 x2 x3 (by linarith)
  obtain ⟨D', d0, F⟩ := lists_facts (S := fun N => (innerText Φ P b c k C a ε n₀ N).S) (St := fun N => (innerText Φ P b c k C a ε n₀ N).stored) (b := b) (D := |D|) hB (abs_nonneg D) x1.le (by linarith) x3.le x4 (η := min ε a / 4) (by have := lt_min hε ha; linarith) x8 x9
    fun N hN => ⟨(H N hN).1.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)), (H N hN).2.up (le_abs_self D) (by positivity) (by positivity) (by positivity)⟩
  rw [x7] at F
  exact ⟨P, b, c, k, C, D', n₀, d0, F⟩

/-- **cor:lists for the whole curve.** -/
theorem curve_lists {Φ : ℕ → Step} (h : CurveText Φ) : CurveLists Φ := by
  intro a ε B ha ha' hε hB
  obtain ⟨P, b, c, k, C, D, n₀, d0, F⟩ := curve_facts h ha ha' hε hB
  obtain ⟨-, -, -, -, -, x6, -, -, -, x10⟩ := exps ha ha' hε
  refine ⟨P, b, c, k, C, D, n₀, fun n hn => ⟨(F n hn).1, fun z => ?_⟩⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  exact ListsBounds.mono d0 (((F n hn).2 z).lists (by positivity)) (Real.rpow_le_rpow_of_exponent_le n1 (by linarith)) (Real.rpow_le_rpow_of_exponent_le n1 x10)

/-- **cor:lists for the point `(1/3, 1/3)`.** -/
theorem third_lists {Φ : ℕ → Step} (h : CurveText Φ) : ThirdLists Φ := by
  intro ε B hε hB
  have e : Rates.curve (1 / 3) = 1 / 3 := by unfold Rates.curve; norm_num
  have := curve_lists h (1 / 3) ε B (by norm_num) (by norm_num) hε hB
  rwa [e] at this

/-- **cor:growth.** -/
theorem curve_grow {Φ : ℕ → Step} (h : CurveText Φ) : CurveGrow Φ := by
  intro a ε B ha ha' hε hB
  obtain ⟨P, b, c, k, C, D, n₀, d0, F⟩ := curve_facts h ha ha' hε (B := 2 * B) (by linarith)
  obtain ⟨-, -, x3, x4, x5, x6, -, x8, x9, x10⟩ := exps ha ha' hε
  obtain ⟨c₆, c0, log6⟩ := log_pow_le (k := 6) (by norm_num) one_pos
  have pc := payC_nonneg d0 c0 x3.le x4
  refine ⟨P, b, c, k, C, growC D c₆, n₀, fun n hn z => ?_⟩
  exact GrowBounds.mono (by unfold growC; linarith) (by omega) (grow_facts hB d0 c0 log6 x3.le x4 x5 ha' (le_trans (by have := lt_min hε ha; linarith) x8) x9 hn z fun m hm => ⟨(F m hm).1, (F m hm).2 z⟩) (by linarith) x10

end RangeLIS.Curve.Top
