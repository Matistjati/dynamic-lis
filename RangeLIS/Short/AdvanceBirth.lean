import RangeLIS.Short.AdvanceInv

/-!
# Short proof: the birth

**Paper:** `lem:static-scores`: "A calculation with `p` sources has its profiles at all cuts readable … after `≲ 1 + m + p` time".  The change of every profile is empty, no term is prepared.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Place wide
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (wide wide_spec)

/-- The number of digits: a power of two above `n + 1`. -/
theorem digits_ok (n : ℕ) (hn : 1 ≤ n) : 
    (2 * (wide (n + 1)).val.2).toNat = 2 ^ (wide (n + 1)).val.1 ∧ n + 1 < (2 * (wide (n + 1)).val.2).toNat ∧ (wide (n + 1)).val.1 ≤ 2 * L n ∧ (wide (n + 1)).cost ≤ 2 * L n := by
  obtain ⟨a, b, c, d⟩ := wide_spec (n + 1)
  have l1 : lg (n + 1) ≤ lg n + 1 := by
    unfold lg
    refine Nat.add_le_add_right ?_ 1
    calc Nat.log 2 (n + 1 + 2) ≤ Nat.log 2 ((n + 2) * 2) := Nat.log_mono_right (by omega)
      _ = _ := Nat.log_mul_base (by norm_num) (by omega)
  have l2 := Text.lg_le_L n
  have l3 := Text.six_le n
  refine ⟨?_, ?_, by omega, by omega⟩
  · rw [b]; exact_mod_cast Int.toNat_natCast (2 ^ (wide (n + 1)).val.1)
  · push_cast at a; omega

/-- **The birth.** -/
theorem birth_ok : ∃ β, ∀ (b K : ℕ) (C : Calc) (W : Truth) (now : ℕ) (trans : Bool) (src : List PaperText.Below.Pt) (i₀ : ℤ) (G : ℕ → GView), W.Ok b → 2 ^ 64 ≤ W.n → C.Ok W now → C.toCalcData.CutsOk C.I → OfKind C W trans src i₀ → src.length ≤ W.n → C.t ≤ W.n →
    let r := aBirth W.n trans C.toCalcData C.I (ptsOf W C.I C.I.D₀) src i₀
    AInv b β K C W C.I.D₀ G (fun _ _ => False) r.val ∧ r.cost ≤ L W.n ^ (β + 2) * (1 + C.t + (C.I.pop W C.I.D₀).card + src.length) := by
  obtain ⟨a₁, h₁⟩ := born_leg
  obtain ⟨a₂, h₂⟩ := born_trans
  refine ⟨a₁ + a₂, fun b K C W now trans src i₀ G hW hn ok cuts kind hs ht => ?_⟩
  have hI := ok.place.1
  obtain ⟨-, -, rg⟩ := place_long hW hI
  obtain ⟨q1, q2, q3, q4⟩ := digits_ok W.n (by omega)
  have L6 := Text.six_le W.n
  have u1 : L W.n ^ a₁ ≤ L W.n ^ (a₁ + a₂) := Text.pow_mono _ (by omega)
  have u2 : L W.n ^ a₂ ≤ L W.n ^ (a₁ + a₂) := Text.pow_mono _ (by omega)
  set y := L W.n ^ (a₁ + a₂) with ey
  obtain ⟨m, em⟩ : ∃ m, m = (C.I.pop W C.I.D₀).card := ⟨_, rfl⟩
  have pm : (ptsOf W C.I C.I.D₀).length = m := by rw [em]; exact Clock.pts_len
  set B := if trans then bornTransT (Om W.n) (ptsOf W C.I C.I.D₀) else bornLegT C.I (Om W.n) (ptsOf W C.I C.I.D₀) src i₀ with eB
  have key : C.i₁ - C.fst C.t ≤ W.n ∧ B.cost ≤ y * (1 + m + src.length) ∧ ∀ f ≤ C.t, ∀ i z, C.fst f ≤ i → i ≤ C.i₁ → C.I.d ≤ z → z ≤ C.I.e → (B.val (C.cut f) i z).val = C.F C.I.D₀ f i z ∧ (B.val (C.cut f) i z).cost ≤ y := by
    cases trans with
    | true =>
      simp only [OfKind, if_true] at kind
      obtain ⟨-, eC, n1, n2⟩ := kind
      simp only [if_true] at eB
      obtain ⟨c1, c2⟩ := h₂ C.I.D₀ hW hI
      rw [← eB] at c1 c2
      rw [pm] at c1
      refine ⟨by rw [n1, n2 _ le_rfl]; exact rg, c1.trans (Nat.mul_le_mul u2 (by omega)), fun f hf i z i1 i2 z1 z2 => ?_⟩
      obtain ⟨s1, s2⟩ := cuts.inside hf
      rw [n2 f hf] at i1; rw [n1] at i2
      obtain ⟨v1, v2⟩ := c2 (C.cut f) i z s1 s2 i1 i2 z1 z2
      refine ⟨?_, v2.trans u2⟩
      have eF : C.F C.I.D₀ f = transAt W ⟨C.I.g, C.I.a, C.cut f, C.I.d, C.I.e, C.I.D₀⟩ C.I.D₀ := by
        conv_lhs => rw [eC]
        rfl
      rw [v1, eF, trans_part hW (I := C.I) (J := ⟨C.I.g, C.I.a, C.cut f, C.I.d, C.I.e, C.I.D₀⟩) ⟨rfl, rfl, rfl⟩ le_rfl s2]
    | false =>
      simp only [OfKind, Bool.false_eq_true, if_false] at kind
      obtain ⟨sr, eC, last, s0, s1, s2, s3⟩ := kind
      simp only [Bool.false_eq_true, if_false] at eB
      obtain ⟨c1, c2⟩ := h₁ i₀ C.I.D₀ hW hI sr
      rw [← eB] at c1 c2
      rw [pm] at c1
      refine ⟨by omega, c1.trans (Nat.mul_le_mul_right _ u1), fun f hf i z i1 i2 z1 z2 => ?_⟩
      obtain ⟨t1, t2⟩ := cuts.inside hf
      have f1 : 1 ≤ f := by rcases Nat.eq_zero_or_pos f with h | h; · subst h; omega
                            · exact h
      have i0 := (s2 f hf).1
      obtain ⟨v1, v2⟩ := c2 (C.cut f) i z t1 t2 (by omega) (by omega) ((s3 f f1 hf i (by omega) i2).1 i1) z1 z2
      refine ⟨?_, v2.trans u1⟩
      have eF : C.F C.I.D₀ f = legSecond (ptsOf W C.I C.I.D₀) (C.cut f) (source' src i₀) (Om W.n) := by
        conv_lhs => rw [eC]
        rfl
      rw [v1, eF]
  obtain ⟨k1, k2, k3⟩ := key
  have er : aBirth W.n trans C.toCalcData C.I (ptsOf W C.I C.I.D₀) src i₀ = (do
      let q ← wide (W.n + 1)
      let b ← B
      return ⟨C.toCalcData, C.I, q.1, (2 * q.2).toNat, b, .nil, .nil, idleLast⟩) := by
    rw [eB]; unfold aBirth; cases trans <;> rfl
  intro r
  have ev : r.val = ⟨C.toCalcData, C.I, (wide (W.n + 1)).val.1, (2 * (wide (W.n + 1)).val.2).toNat, B.val, .nil, .nil, idleLast⟩ := by simp only [r, er, val_bind, val_pure]
  have ec : r.cost = (wide (W.n + 1)).cost + B.cost := by simp only [r, er, cost_bind, cost_pure, add_zero]
  constructor
  · rw [ev]
    exact
    { truth := ⟨hW, hn⟩
      ok := ⟨now, ok, le_rfl, ok.place.2.1⟩
      size := ⟨⟨rfl, rfl⟩, q1, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
      digits := q3
      names := k1
      born := k3
      gains := ⟨trivial, fun f _ i _ _ => by
        have := row_nil (2 * (wide (W.n + 1)).val.1) (ASt.rowKey ⟨C.toCalcData, C.I, (wide (W.n + 1)).val.1, (2 * (wide (W.n + 1)).val.2).toNat, B.val, .nil, .nil, idleLast⟩ f i) C.I.d C.I.e
        simpa only [sub_self] using this⟩
      terms := ⟨trivial, fun _ _ _ _ _ a => a.elim⟩ }
  · rw [ec, ← em]
    have y1 : 1 ≤ y := Nat.one_le_pow _ _ (by omega)
    have eL : L W.n ^ (a₁ + a₂ + 2) = y * (L W.n * L W.n) := by rw [pow_add]; ring
    have a1 : 1 + m + src.length ≤ 1 + C.t + m + src.length := by omega
    set N := 1 + C.t + m + src.length
    have N1 : 1 ≤ N := by omega
    have LL : 2 * L W.n + 1 ≤ L W.n * L W.n := by nlinarith
    calc _ ≤ 2 * L W.n + y * N := Nat.add_le_add q4 (k2.trans (Nat.mul_le_mul_left _ a1))
      _ ≤ (y * N) * (2 * L W.n + 1) := by
        have : 1 ≤ y * N := Nat.mul_pos y1 N1
        nlinarith
      _ ≤ (y * N) * (L W.n * L W.n) := Nat.mul_le_mul_left _ LL
      _ = _ := by rw [eL]; ring

end RangeLIS.Short
