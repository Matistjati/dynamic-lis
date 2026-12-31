import RangeLIS.Short.SweepKitCold

/-!
# Short proof: **`lowKit_ok`** (lem:sweep and lem:cold-desk (a) for a low calculation)

**Paper:** `lem:sweep`: "*Sweep* computes … the profiles at all cuts, a desk and at most `2V'+1` signed rectangles of the scores … It takes `≲ ψ + (1 + t)(1 + V')` time."

| words of the text | here |
|---|---|
| everything together | `lowKit_ok : lowKit.Ok`, the statement of the contract |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Low (famReadT)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L pow_mono)
open Pass (Term)

/-- What a sweep has made is a right state, with all terms. -/
theorem swept_inv {S : LowSt} {W : Truth} {I : Place} {Cd : CalcData} {μ : ℤ} {u V a₀ a' π ω : ℕ} {G : ℕ → GView} (h : Swept S W I Cd μ u V a₀ a' G) (hC : (lowCalc W I Cd μ).Ok W u) (ht : Cd.t ≤ W.n) (hμ : I.d < μ ∧ μ ≤ I.e) (hA : Cd.AllFirst I.d μ)
    (h0 : L W.n ^ a₀ ≤ π) (h2 : L W.n ^ a' ≤ π) (h1 : L W.n ^ a' ≤ ω) : KitInv π ω (lowCalc W I Cd μ) W u G (fun f j => ((G f).term j).val ≠ none) ⟨W.n, Cd.t, S⟩ := by
  obtain ⟨r1, r2, r3⟩ := place_range hC.place.1
  have r2 : 0 ≤ I.d := r2
  have r3 : I.e ≤ W.n := r3
  refine ⟨⟨rfl, rfl, ht⟩, hC, fun f hf => ?_, fun f hf => ?_, fun f f1 f2 j τ _ e => ?_⟩
  · show Cd.i₁ - Cd.fst f ≤ W.n
    rw [hA.1, hA.2 f hf]; omega
  · have sh : (lowCalc W I Cd μ).shape I f = full I.d μ I.d I.e := by
      show full (Cd.fst f) Cd.i₁ I.d I.e = _
      rw [hA.1, hA.2 f hf]
    show (KitSt.prof ⟨W.n, Cd.t, S⟩ f).Reads ((lowCalc W I Cd μ).shape I f) _ π
    rw [sh]
    unfold KitSt.prof
    dsimp only
    split_ifs with c
    · obtain ⟨g, g1, g2, -⟩ := h.group f c
      rw [g1]; exact g2.mono h2
    · obtain rfl : f = Cd.t := le_antisymm hf (not_lt.1 c)
      exact h.last.mono h0
  · obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' f1
    obtain ⟨g, g1, -, g3⟩ := h.group f f2
    obtain ⟨E, e1, e2⟩ := g3 j τ e
    refine ⟨E, ?_, ?_⟩
    · unfold KitSt.find
      simp only [h.cold, val_bind, Dic.getT_nil, Nat.add_sub_cancel, g1]
      exact e1
    · have a : (lowCalc W I Cd μ).fst (f + 1 - 1) = I.d := hA.2 f (Nat.le_of_succ_le f2)
      have b : (lowCalc W I Cd μ).i₁ = μ := hA.1
      rw [a, b]
      exact e2.congr h1 fun _ _ _ _ _ _ => rfl

/-- **lem:sweep, and lem:cold-desk (a) for a low calculation, as in the contract.** -/
theorem lowKit_ok : lowKit.Ok := by
  intro b
  obtain ⟨a₀, sw⟩ := lem_sweep
  refine ⟨a₀, fun a => ?_⟩
  obtain ⟨s, hs⟩ := sw a
  -- the price `L ^ c` of the profiles is that of the sweep; the price `L ^ e` of a cold start depends on it, and the price of the desks is `L ^ (s + e)`
  obtain ⟨c, hc⟩ : ∃ c, c = a₀ + s := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := kit_cold a c
  obtain ⟨m, hm⟩ : ∃ m, m = a + c + e := ⟨_, rfl⟩
  have up : ∀ (n : ℕ) {x : ℕ}, x ≤ m → L n ^ x ≤ L n ^ m := fun n x h => pow_mono _ h
  have big : ∀ n : ℕ, 216 * L n ^ m ≤ L n ^ (m + 3) := fun n => by
    have L6 := Text.six_le n
    have := Nat.mul_le_mul (Nat.mul_le_mul L6 L6) L6
    calc 216 * L n ^ m ≤ (L n * L n * L n) * L n ^ m := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have lin : ∀ n : ℕ, 7 * L n + 3 ≤ 8 * L n := fun n => by have := Text.six_le n; omega
  have big' : ∀ n : ℕ, 8 * L n + 3 * L n ^ m ≤ L n ^ (m + 3) := fun n => by
    have L6 := Text.six_le n
    have a1 := Text.one_le_pow n m
    have a2 : L n ^ (m + 3) = L n * (L n * L n * L n ^ m) := by ring
    have a3 : 36 * L n ^ m ≤ L n * L n * L n ^ m := Nat.mul_le_mul_right _ (Nat.mul_le_mul L6 L6)
    rw [a2]
    have a4 := Nat.mul_le_mul_left (L n) a3
    have a5 : L n * 1 ≤ L n * L n ^ m := Nat.mul_le_mul_left _ a1
    have a6 : 6 * L n ^ m ≤ L n * L n ^ m := Nat.mul_le_mul_right _ L6
    have a7 : L n * (36 * L n ^ m) = 36 * (L n * L n ^ m) := by ring
    omega
  refine ⟨m + 3, by omega, fun C W => KitInv (L W.n ^ c) (L W.n ^ m) C W, fun C W u G T S h hG hT => ?_, fun C W u G G' T T' S h hF hT => kit_follows h hF hT, fun C W u G T S f j τ h hW _ hG _ h1 h2 hj _ hf => ?_, ?_⟩
  · refine kit_desk h hG hT ?_
    have := big' W.n; have := lin W.n; have := up W.n (x := a) (by omega); have := up W.n (x := c) (by omega)
    omega
  · obtain ⟨g1, g2, g3⟩ := he b _ _ C W u G T S f j τ hW h le_rfl (up W.n (by omega)) hG h1 h2 hj hf
    refine ⟨g1, ⟨congrArg famReadT g2.1, g2.2⟩, g3.trans ?_⟩
    have a1 := big' W.n
    have a2 := Nat.mul_le_mul_right (1 + τ.size + τ.points) (up W.n (x := e) (by omega))
    have a3 := Nat.mul_le_mul_right (1 + τ.size + τ.points) a1
    rw [Nat.add_mul] at a3
    have a4 : 8 * L W.n * 1 ≤ 8 * L W.n * (1 + τ.size + τ.points) := Nat.mul_le_mul_left _ (by omega)
    have a5 : 3 * L W.n ^ m * (1 + τ.size + τ.points) = 3 * (L W.n ^ m * (1 + τ.size + τ.points)) := by ring
    have := lin W.n
    omega
  · intro W I Cd μ u V dv G C hW _ ht hC h1 h2 hA hu hG hdv hV
    obtain ⟨w, k⟩ := hs b W I Cd μ u V dv G hW hC.place.1 hC.cuts h1 h2 hG hdv hV
    refine ⟨swept_inv w hC ht ⟨h1, h2⟩ hA (pow_mono _ (by omega)) (pow_mono _ (by omega)) (up W.n (by omega)), fun x z f => ?_, ⟨w.rects.1, w.rects.2.1, fun x z f => ?_⟩, ?_⟩
    · obtain ⟨⟨f1, f2⟩, f3, f4⟩ := feas_full.1 f
      obtain ⟨v, c⟩ := w.last x z (feas_full.2 ⟨⟨f1, by omega⟩, by omega, f4⟩)
      refine ⟨v.trans ?_, c⟩
      have z0 : I.d ≤ z := by omega
      have x1 : (lowCalc W I Cd μ).F u Cd.t x z = lowF W I Cd μ u Cd.t x z := sweep_fam hW hC.place.1 hC.cuts ⟨h1, h2⟩ le_rfl ⟨f1, by omega⟩ ⟨z0, f4⟩
      exact x1.trans (low_last hW hC.cuts ⟨h1, h2⟩ ⟨f1, by omega⟩ ⟨f3, f4⟩)
    · obtain ⟨⟨f1, f2⟩, f3, f4⟩ := feas_full.1 f
      exact w.rects.2.2 x z f1 (by omega) f3 f4
    · refine le_trans (le_of_eq ?_) (k.trans (Nat.mul_le_mul_right _ (pow_mono _ (by omega))))
      show (lowSweepT W.n Cd.t I μ dv G >>= fun S => (return ⟨W.n, Cd.t, S⟩ : Steps KitSt)).cost = _
      rw [cost_bind, cost_pure, add_zero]

end RangeLIS.Short
