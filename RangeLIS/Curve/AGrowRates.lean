import RangeLIS.Curve.AGrowSum
import RangeLIS.Curve.AGrowLists

/-!
# Lists for the whole curve, part 4: the numbers for building again

**Paper:** `cor:lists`, `cor:growth`.

`bitsC_spec`: the number of random bits is computed.  **`grows_of`**: the structures of `lists_facts` for `2 ℓ` places have what `Grows` and `Sharp` ask for, if `θ ≤ a`: "This is `O(ξ^ε) = O(ξ^α)` for each insertion and deletion since the last build."
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap SqrtIndel
open RangeLIS.PivotAlg (lg)
open RangeLIS.BelowHalf (Service)
open RangeLIS.BelowHalf.Odds (tapes wordBits)
open RangeLIS.PaperText.Below.Trade (Stored)
open RangeLIS.Curve.Top (tapeBits listOf listMem bitsC growOf)

theorem bitsC_spec (b : ℕ) {m : ℕ} (hm : 1 ≤ m) : (bitsC b m).val = tapeBits b (2 * slotN m) ∧ (bitsC b m).cost ≤ 2000 * m := by
  obtain ⟨a1, a2⟩ := slotNums_spec m
  obtain ⟨b1, b2⟩ := powS_spec (slotH m)
  obtain ⟨c1, c2⟩ := digitsS_spec (64 * (2 * (slotS m * 2 ^ slotH m)) + 127)
  have e : 2 * (slotS m * 2 ^ slotH m) = 2 * slotN m := rfl
  rw [e, BelowHalf.Odds.size_eq] at c1 c2
  constructor
  · simp only [bitsC, val_bind, val_pure, a1, b1, e, c1]
    change 16 * (3 * b + 20) * (wordBits (2 * slotN m) * wordBits (2 * slotN m) * wordBits (2 * slotN m) * wordBits (2 * slotN m) * wordBits (2 * slotN m)) * wordBits (2 * slotN m) = 16 * (3 * b + 20) * wordBits (2 * slotN m) ^ 5 * wordBits (2 * slotN m)
    ring
  · simp only [bitsC, cost_bind, cost_tick, cost_pure, a1, b1, b2, e, c2]
    have h1 := lg_le m
    have h2 : slotH m < 2 ^ slotH m := Nat.lt_two_pow_self
    have h3 : 2 ^ slotH m ≤ slotN m := Nat.le_mul_of_pos_left _ (by have := two_le_lg m; unfold slotS; omega)
    have h4 := slotN_le' hm
    have h5 : wordBits (2 * slotN m) ≤ 64 * (2 * slotN m + 2) := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    omega

/-- The constant for what an insertion or deletion pays. -/
def payC (D c : ℝ) : ℝ := 2 * (32 * D + 8200 + 8 * D * c)

section numbers
variable {D c θ : ℝ} (hD : 0 ≤ D) (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
include hD hc hθ hθ'

/-- "The insertions and deletions since the last build pay" for the next build and for the first term of the next structure. -/
theorem curve_pay (log6 : ∀ x : ℝ, 1 ≤ x → Real.logb 2 x ^ 6 ≤ c * x ^ (1 : ℝ)) {ℓ ℓ' cost β : ℕ} (h1 : 1 ≤ ℓ) (h1' : 1 ≤ ℓ') (h : ℓ' ≤ 2 * ℓ) (hcost : cost ≤ 2000 * (2 * ℓ')) (hβ : (β : ℝ) ≤ D * Real.logb 2 ((2 * ℓ' : ℕ) : ℝ) ^ 6) :
    120 * (ℓ : ℝ) + (D * ((2 * ℓ' : ℕ) : ℝ) ^ (1 + θ) + (ℓ' + cost + 2 * β + 4)) + D * ((2 * ℓ' : ℕ) : ℝ) ^ (1 + θ) ≤ ((ℓ / 2 + 1 : ℕ) : ℝ) * (payC D c * (ℓ : ℝ) ^ θ) := by
  have l1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast h1
  have l2 : (ℓ' : ℝ) ≤ 2 * ℓ := by exact_mod_cast h
  have l4 : ((2 * ℓ' : ℕ) : ℝ) ≤ 4 * ℓ := by exact_mod_cast (by omega : 2 * ℓ' ≤ 4 * ℓ)
  have c2 : (cost : ℝ) ≤ 8000 * ℓ := by exact_mod_cast (by omega : cost ≤ 8000 * ℓ)
  have half : (ℓ : ℝ) ≤ 2 * ((ℓ / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ℓ ≤ 2 * (ℓ / 2 + 1))
  have p := mul_le_mul_of_nonneg_left (pow_scale (s := 4) (x := 1 + θ) (by norm_num) (by linarith) (by linarith) (Nat.cast_nonneg _) l4 (by linarith)) hD
  have b := log6 ((2 * ℓ' : ℕ) : ℝ) (by exact_mod_cast (by omega : 1 ≤ 2 * ℓ'))
  rw [Real.rpow_one] at b
  have b1 : (β : ℝ) ≤ D * (c * (4 * ℓ)) := hβ.trans (mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left l4 hc)) hD)
  have w : (1 : ℝ) ≤ (ℓ : ℝ) ^ θ := Real.one_le_rpow l1 hθ
  have f : (ℓ : ℝ) ^ (1 + θ) = ℓ * (ℓ : ℝ) ^ θ := by rw [Real.rpow_add (by linarith), Real.rpow_one]
  rw [f] at p
  have g : (ℓ : ℝ) ≤ ℓ * (ℓ : ℝ) ^ θ := le_mul_of_one_le_right (by linarith) w
  have cD : 0 ≤ D * c := mul_nonneg hD hc
  have g2 := mul_le_mul_of_nonneg_left g cD
  calc _ ≤ (32 * D + 8200 + 8 * D * c) * (ℓ * (ℓ : ℝ) ^ θ) := by linarith
    _ ≤ (32 * D + 8200 + 8 * D * c) * (2 * ((ℓ / 2 + 1 : ℕ) : ℝ) * (ℓ : ℝ) ^ θ) := by gcongr
    _ = _ := by rw [payC]; ring

theorem payC_nonneg : 0 ≤ payC D c := by unfold payC; positivity

/-- A bound with `2 ℓ` in terms of `max(n, m)`. -/
theorem near_le {n ℓ m : ℕ} (hn : 1 ≤ n) (h : Near n ℓ m) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) : D * ((2 * ℓ : ℕ) : ℝ) ^ x ≤ 16 * D * ((max n m : ℕ) : ℝ) ^ x ∧ (1 : ℝ) ≤ ((max n m : ℕ) : ℝ) ^ x ∧
    (θ ≤ x → payC D c * (ℓ : ℝ) ^ θ ≤ 16 * payC D c * ((max n m : ℕ) : ℝ) ^ x) := by
  have m1 : (1 : ℝ) ≤ ((max n m : ℕ) : ℝ) := by exact_mod_cast hn.trans (le_max_left _ _)
  have h4 : ((2 * ℓ : ℕ) : ℝ) ≤ 4 * ((max n m : ℕ) : ℝ) := by exact_mod_cast (by have := h.2; omega : 2 * ℓ ≤ 4 * max n m)
  have h5 : (ℓ : ℝ) ≤ 4 * ((max n m : ℕ) : ℝ) := by exact_mod_cast (by have := h.2; omega : ℓ ≤ 4 * max n m)
  have pc := payC_nonneg hD hc hθ hθ'
  refine ⟨?_, Real.one_le_rpow m1 hx, fun hh => ?_⟩
  · have := mul_le_mul_of_nonneg_left (pow_scale (s := 4) (by norm_num) hx hx' (Nat.cast_nonneg _) h4 (by linarith)) hD
    linarith
  · have h6 := pow_scale (s := 4) (by norm_num) hθ (by linarith) (Nat.cast_nonneg _) h5 (by linarith)
    have h7 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le m1 hh) (by norm_num : (0 : ℝ) ≤ 4 ^ 2)
    have := mul_le_mul_of_nonneg_left (h6.trans h7) pc
    linarith

end numbers

/-- "All logarithms grow by a constant factor." -/
theorem log6_le {D : ℝ} (hD : 0 ≤ D) {ℓ K : ℕ} (h : 1 ≤ ℓ) (h' : ℓ ≤ K) (hK : 2 ≤ K) : D * Real.logb 2 ((2 * ℓ : ℕ) : ℝ) ^ 6 ≤ 64 * D * Real.logb 2 (K : ℝ) ^ 6 := by
  have K2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have l1 : (1 : ℝ) ≤ ((2 * ℓ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * ℓ)
  have l2 : ((2 * ℓ : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 := by
    have : (ℓ : ℝ) ≤ K := by exact_mod_cast h'
    push_cast; nlinarith
  have g : Real.logb 2 ((2 * ℓ : ℕ) : ℝ) ≤ 2 * Real.logb 2 K := by
    calc _ ≤ Real.logb 2 ((K : ℝ) ^ 2) := Real.logb_le_logb_of_le (by norm_num) (by linarith) l2
      _ = _ := by rw [Real.logb_pow]; norm_num
  calc _ ≤ D * (2 * Real.logb 2 (K : ℝ)) ^ 6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.logb_nonneg (by norm_num) l1) g 6) hD
    _ = _ := by ring

/-- The constant of cor:growth. -/
def growC (D c : ℝ) : ℝ := 8192 * D + 10 + 40 * payC D c

/-- **The structures that are built.** -/
theorem grows_of {S : ℕ → Service (List Bool)} {St : ℕ → Stored} {b : ℕ} {B D c a θ q : ℝ} (hB : 1 ≤ B) (hD : 0 ≤ D) (hc : 0 ≤ c) (log6 : ∀ x : ℝ, 1 ≤ x → Real.logb 2 x ^ 6 ≤ c * x ^ (1 : ℝ))
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (ha : θ ≤ a) (ha' : a ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 2) {n : ℕ} (hn : 2 ≤ n) (z : ℤ) (K : ℕ)
    (H : ∀ m : ℕ, 2 ≤ m → (tapeBits b (2 * slotN m) : ℝ) ≤ D * Real.logb 2 m ^ 6 ∧
      Facts (listOf S m z) (listMem St m z) z (tapeBits b (2 * slotN m)) ⌊(m : ℝ) ^ (2 * B)⌋₊ m ((m : ℝ) ^ (-(2 * B))) (D * (m : ℝ) ^ (1 + θ)) (D * (m : ℝ) ^ a) (D * (m : ℝ) ^ q)) :
    let W := fun ℓ => botV (ofService (S (2 * slotN (2 * ℓ)))) z; let bits := fun ℓ => bitsC b (2 * ℓ); let P := fun ℓ : ℕ => D * ((2 * ℓ : ℕ) : ℝ) ^ (1 + θ); let R := fun ℓ : ℕ => payC D c * (ℓ : ℝ) ^ θ; let bound := fun (e : ℝ) (m : ℕ) => growC D c * ((max n m : ℕ) : ℝ) ^ e
    Grows W bits n (z < ·) every K ⌊(n : ℝ) ^ B⌋₊ ⌊64 * D * Real.logb 2 (K : ℝ) ^ 6⌋₊ (((2 * n : ℕ) : ℝ) ^ (-(2 * B))) P (fun ℓ => P ℓ + D * ((2 * ℓ : ℕ) : ℝ) ^ a) (fun ℓ => D * ((2 * ℓ : ℕ) : ℝ) ^ q) R (bound (1 + θ)) (bound q) ∧
      Sharp W bits n (z < ·) K P R P (fun ℓ => D * ((2 * ℓ : ℕ) : ℝ) ^ a) (bound a) := by
  intro W bits P R bound
  have bs : ∀ ℓ : ℕ, n ≤ ℓ → (bits ℓ).val = tapeBits b (2 * slotN (2 * ℓ)) ∧ (bits ℓ).cost ≤ 2000 * (2 * ℓ) := fun ℓ hℓ => bitsC_spec b (by omega)
  have pc := payC_nonneg hD hc hθ hθ'
  have pay : ∀ ℓ ℓ' : ℕ, n ≤ ℓ → n ≤ ℓ' → ℓ' ≤ 2 * ℓ → 120 * ℓ + (P ℓ' + (ℓ' + (bits ℓ').cost + 2 * (bits ℓ').val + 4)) + P ℓ' ≤ ((ℓ / 2 + 1 : ℕ) : ℝ) * R ℓ := fun ℓ ℓ' h h' hh =>
    curve_pay hD hc hθ hθ' log6 (by omega) (by omega) hh (bs ℓ' h').2 (by rw [(bs ℓ' h').1]; exact (H (2 * ℓ') (by omega)).1)
  have P0 : ∀ ℓ : ℕ, 0 ≤ P ℓ := fun ℓ => by positivity
  refine ⟨⟨by omega, fun ℓ h _ => ?_, fun ℓ h hK => ?_, fun _ _ => rfl, fun ℓ => by positivity, fun ℓ ℓ' h h' hh => by linarith [pay ℓ ℓ' h h' hh, P0 ℓ'], fun ℓ m hm => ?_, fun ℓ m hm => ?_⟩, ⟨fun ℓ h _ => ?_, pay, fun ℓ m hm => ?_⟩⟩
  · have F := (H (2 * ℓ) (by omega)).2.fixed
    rw [(bs ℓ h).1]
    have I := inner_of_fixed F
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have nl : ((2 * n : ℕ) : ℝ) ≤ ((2 * ℓ : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * n ≤ 2 * ℓ)
    have nl' : (n : ℝ) ≤ ((2 * ℓ : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * ℓ)
    have T : ⌊(n : ℝ) ^ B⌋₊ ≤ ⌊((2 * ℓ : ℕ) : ℝ) ^ (2 * B)⌋₊ := Nat.floor_le_floor ((Real.rpow_le_rpow_of_exponent_le n1 (by linarith : B ≤ 2 * B)).trans (Real.rpow_le_rpow (by linarith) nl' (by linarith)))
    refine ⟨fun xs hx hv qs hq hl => le_trans ?_ (I.right xs hx hv qs hq (hl.trans T)), I.start, I.asks, I.rest, I.sum⟩
    have : ((2 * ℓ : ℕ) : ℝ) ^ (-(2 * B)) ≤ ((2 * n : ℕ) : ℝ) ^ (-(2 * B)) := Real.rpow_le_rpow_of_nonpos (by push_cast; linarith) nl (by linarith)
    linarith
  · rw [(bs ℓ h).1]
    exact Nat.le_floor ((H (2 * ℓ) (by omega)).1.trans (log6_le hD (by omega) hK (by omega)))
  · obtain ⟨g1, g2, g3⟩ := near_le hD hc hθ hθ' (by omega) hm (x := 1 + θ) (by linarith) (by linarith)
    obtain ⟨k1, -, -⟩ := near_le hD hc hθ hθ' (by omega) hm (x := a) (by linarith) (by linarith)
    have m1 : (1 : ℝ) ≤ ((max n m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ max n m)
    have k2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le m1 (by linarith : a ≤ 1 + θ)) hD
    have g4 := g3 (by linarith)
    have : (32 * D + 1 + 16 * payC D c) * ((max n m : ℕ) : ℝ) ^ (1 + θ) ≤ growC D c * ((max n m : ℕ) : ℝ) ^ (1 + θ) := mul_le_mul_of_nonneg_right (by unfold growC; linarith) (by positivity)
    simp only [P, R, bound]
    linarith
  · obtain ⟨g1, g2, -⟩ := near_le hD hc hθ hθ' (by omega) hm hq hq'
    have : (16 * D + 1) * ((max n m : ℕ) : ℝ) ^ q ≤ growC D c * ((max n m : ℕ) : ℝ) ^ q := mul_le_mul_of_nonneg_right (by unfold growC; linarith) (by positivity)
    simp only [bound]
    linarith
  · rw [(bs ℓ h).1]
    exact (H (2 * ℓ) (by omega)).2.extra
  · obtain ⟨g1, g2, g3⟩ := near_le hD hc hθ hθ' (by omega) hm (x := a) (by linarith) (by linarith)
    have g4 := g3 ha
    have : (16 * D + 1 + 16 * payC D c) * ((max n m : ℕ) : ℝ) ^ a ≤ growC D c * ((max n m : ℕ) : ℝ) ^ a := mul_le_mul_of_nonneg_right (by unfold growC; linarith) (by positivity)
    simp only [R, bound]
    linarith

end RangeLIS.PaperText.XGap
