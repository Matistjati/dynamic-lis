import RangeLIS.Machine.BelowRoom
import RangeLIS.Machine.BelowRoomSizes
import RangeLIS.Machine.BelowConst

/-!
# The third theorem for every word size that is large enough

`below_half` (`BelowRoom.lean`) gives one word size `W · bits` for each `a`, `c`. Here:

* `below_words_at`: which `W` are large enough, with the constant `C = wordK · W` and the exponent, for given numbers of the counted theorem. The numbers themselves are in `RamBelowNumbers.lean`.
* `below_words`: for each `a`, `c` there are programs, an exponent `k` and numbers `W₀`, `K` with the claim of the theorem for **every** `W ≥ W₀`, with `C = K · W`. So the programs and `k` do not depend on `W`, and `C` is
  proportional to it. A word RAM needs this: there `W` must be so large that all cells have addresses, and their number contains `C`.

The proof is that of `below_half`; only `W` is a variable. `HeapClaim` is the body of `BelowHalfLIS` (`below_of`).

`SafeStmt` and `SafeOk` are **hypotheses** here, as in `BelowRoom.lean`. `safe_stmt`, `safe_ok` in `BelowJoin.lean` prove them.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.BelowRoom

open RangeLIS.BelowHalf (Policy)
open RangeLIS.BelowHalf.Odds (numBits numDraws tapes)
open RangeLIS.BelowHalf.Frame (rangeLisS)
open Final (Tree Op Play Amortised Correct bits)
open BelowConst (BelowHalfAt)

/-- The body of `BelowHalfLIS`, word for word. -/
def HeapClaim (a c : ℕ) (init prog : Tree) (W C k : ℕ) : Prop := ∀ (n B : ℕ) (A : List ℤ) (policy : List ℤ → Op), A.length = n → 1 ≤ n → (∀ y ∈ A, |y| ≤ B) →
    (∀ seen, (policy seen).Ok n B ∧ ∀ x, policy seen ≠ .assign x none) →
    let b := C * bits n B ^ k
    let r := 512 * (2 * a + c + 12) * bits n B ^ 2
    let play := fun (ω : Fin r → Bool) => Play (W * bits n B) ((List.ofFn ω).map Bool.toNat) [] init prog (.num B) (A.map some) policy (n * b) (n * b)
    (∀ ω s, ∃ es, play ω s es ∧ Amortised ⌊(n : ℝ) ^ (4 / 9 : ℝ) * b⌋₊ es) ∧
    (1 - 1 / (64 * ((n : ℝ) + 2)) ^ (c + 1)) * 2 ^ r ≤ Nat.card {ω : Fin r → Bool // ∀ s ≤ n ^ a, ∃ es, play ω s es ∧ Amortised ⌊(n : ℝ) ^ (4 / 9 : ℝ) * b⌋₊ es ∧ Correct Final.answer (A.map some) es}

/-- Lean sees that it is the body. -/
theorem below_of (h : ∀ a c : ℕ, ∃ (init prog : Tree) (W C k : ℕ), HeapClaim a c init prog W C k) : BelowHalfLIS := h

/-! ### The constants are proportional to the word size -/

theorem startK_le {W : ℕ} (hW : 1 ≤ W) (c₀ : ℕ) : startK W c₀ ≤ startK 1 c₀ * W := by
  unfold startK
  generalize C.RangeLIS.BelowHalf.Frame.Layers.headG.k + 100 + C.RangeLIS.BelowHalf.Frame.Layers.headG.req * (2 * c₀ + 7) = x
  generalize C.RangeLIS.BelowHalf.Frame.Layers.startG.k + 100 + C.RangeLIS.BelowHalf.Frame.Layers.startG.req * c₀ = y
  calc W * x + W * y + 20 ≤ W * x + W * y + 20 * W := by omega
    _ = _ := by ring

theorem roomK_le {W : ℕ} (hW : 1 ≤ W) (I P : Tree) (c₂ c₀ : ℕ) : roomK I P W c₂ c₀ ≤ roomK I P 1 c₂ c₀ * W := by
  have h := startK_le hW c₀
  unfold roomK
  generalize startK W c₀ = s at *
  generalize startK 1 c₀ = s₁ at *
  generalize stepK = q
  have g : ∀ x : ℕ, x ≤ x * W := fun x => Nat.le_mul_of_pos_right _ hW
  calc P.pairs + q * ((W + c₂) * (c₀ + 1)) + 20 * (I.pairs + P.pairs + 5 + 3 * s + 4 * c₀)
      ≤ P.pairs * W + q * ((1 * W + c₂ * W) * (c₀ + 1)) + 20 * ((I.pairs + P.pairs + 5) * W + 3 * (s₁ * W) + 4 * c₀ * W) := by
        exact Nat.add_le_add (Nat.add_le_add (g _) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.one_mul W).ge (g _)))))
          (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (g _) (Nat.mul_le_mul_left _ h)) (g _)))
    _ = _ := by ring

/-- All that stands before `n · bits ^ (p + 1)`, against `wordK`. -/
theorem wordK_ge {W : ℕ} (hW : 1 ≤ W) (I P : Tree) (c₂ c₀ : ℕ) : startK W c₀ + roomK I P W c₂ c₀ + (W * (opA + opB * c₀) + 1) ≤ wordK I P c₂ c₀ * W := by
  have h1 := startK_le hW c₀
  have h2 := roomK_le hW I P c₂ c₀
  have h3 : W * (opA + opB * c₀) + 1 ≤ (opA + opB * c₀ + 1) * W := by rw [Nat.add_mul, Nat.mul_comm W]; omega
  unfold wordK
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add h1 h2) h3

theorem both_below {x y W : ℕ} (h : 2 * x ≤ W) (h' : 2 * y ≤ W) : ∃ z, x ≤ z ∧ y ≤ z ∧ 2 * z ≤ W :=
  (le_total x y).elim (fun l => ⟨y, l, le_rfl, h'⟩) fun l => ⟨x, le_rfl, l, h⟩

/-! ### The theorem -/

/-- **The third theorem for given numbers**: `K`, `e`, `C`, `p` those of the counted theorem, `G` that of the conditions of the programs, `c₀ = C · 2 ^ p`. The word size `W` has to be large enough for each of five things. Of `c₀`
and of `topQ` only the logarithm counts. -/
theorem below_words_at {a c K e C p G c₀ W : ℕ} (head : BelowHalfAt a c (rangeLisS K e a c) (Headline.Stores RangeLIS.BelowHalf.Frame.epochS K e a c) C p) (ok : SafeOk K e a c G) {I P : Tree}
    (hI : I.val = initV K e a c) (hP : P.val = progV K e a c) (hc₀ : c₀ = C * 2 ^ p) (h1 : 1024 ≤ W) (h2 : 2 * G ≤ W) (h3 : 2 * (Nat.log 2 c₀ + p + 15) ≤ W) (h4 : 8 * (Nat.log 2 (topQ K e a c + 1) + 1) ≤ W)
    (h5 : ∀ L ≥ W, I.Fits L ∧ P.Fits L) : HeapClaim a c I P W (wordK I P (64 * (2 * a + c + 12) + 7) c₀ * W) (p + 1) := by
  intro n B A policy hA hn hB fair b r play
  obtain ⟨G', g1, g2, g3⟩ := both_below h2 h3
  obtain ⟨k, hk⟩ : ∃ k, k = wordK I P (64 * (2 * a + c + 12) + 7) c₀ * W := ⟨_, rfl⟩
  have k_ge := wordK_ge (by omega : 1 ≤ W) I P (64 * (2 * a + c + 12) + 7) c₀
  rw [← hk] at k_ge
  have hb : b = k * bits n B ^ (p + 1) := by rw [hk]
  obtain ⟨tape, det, odds, -⟩ := head n A hn hA
  have ℓ1 : 1 ≤ bits n B := bits_pos n B
  have hΛ := lam_le (B := B) hn C p
  rw [← hc₀] at hΛ
  generalize C * (Nat.log 2 (n + 2) + 1) ^ p = Λ at tape det hΛ
  have hWℓ : W ≤ W * bits n B := Nat.le_mul_of_pos_right _ ℓ1
  obtain ⟨σ, ag, tight, whole, lim, slow, room⟩ := setting_of (W := W) (G := G') (Q := topQ K e a c) ℓ1 h1 g3 h4
  have up : ∀ m ≤ G', 2 ^ (m * bits n B) ≤ σ.lim := fun m hm => lim ▸ Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hm)
  have wide : Wide σ K e a c G n B := ⟨tight, whole, slow, room, no_tape ag, up G g1⟩
  have short : numBits a c n ≤ r := numBits_short hn a c
  have nb : ∀ m ≤ k, m * (n * bits n B ^ (p + 1)) ≤ n * b := fun m hm => (Nat.mul_le_mul_right _ hm).trans (le_of_eq (by rw [hb]; ring))
  have valid : (polOf policy).Valid n := valid_of fair
  have key : ∀ (ω : Fin r → Bool) (s : ℕ), play ω s (((rangeLisS K e a c).play ((List.ofFn ω).take (numBits a c n)) A (polOf policy) s).map (toEv σ)) := fun ω s =>
    one_tape hI hP (h5 _ hWℓ).1 (h5 _ hWℓ).2 (by omega) ok ag wide hA hn rfl hB (short.trans_eq List.length_ofFn.symm) hΛ le_rfl (up _ g2) tape (det _).1
      (mem_of_stores fun π hπ s => ((det _).2 π (hA ▸ hπ) s).2.2) fair (nb _ (by omega)) (nb _ (by omega)) s
  have fast : ∀ (ω : Fin r → Bool) (s : ℕ), Amortised ⌊(n : ℝ) ^ (4 / 9 : ℝ) * b⌋₊ (((rangeLisS K e a c).play ((List.ofFn ω).take (numBits a c n)) A (polOf policy) s).map (toEv σ)) := fun ω s => by
    refine amortised_of ((det _).2 _ valid s).1 ?_
    have hL : σ.L = W * bits n B := ag.word
    rw [hL, hb]
    exact time_num (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)) ℓ1 hΛ (by omega)
  exact ⟨fun ω s => ⟨_, key ω s, fast ω s⟩, odds_of short _ _ (odds _ valid) fun ω good s hs => ⟨_, key ω s, fast ω s, correct_of (good s hs)⟩⟩

/-- **The third theorem for every large word size**, from the conditions of the three programs. -/
theorem below_words (safe : SafeStmt) (a c : ℕ) : ∃ (init prog : Tree) (k W₀ K : ℕ), 1 ≤ k ∧ 1 ≤ K ∧ ∀ W ≥ W₀, HeapClaim a c init prog W (K * W) k := by
  obtain ⟨K, e, C, p, head⟩ := Headline.BelowHalf a c
  obtain ⟨G, ok⟩ := safe K e a c
  obtain ⟨I, hI⟩ := tree_of (initV K e a c)
  obtain ⟨P, hP⟩ := tree_of (progV K e a c)
  obtain ⟨lI, fI⟩ := tree_fits I
  obtain ⟨lP, fP⟩ := tree_fits P
  exact ⟨I, P, p + 1, 1024 + 2 * G + 2 * (Nat.log 2 (C * 2 ^ p) + p + 15) + 8 * (Nat.log 2 (topQ K e a c + 1) + 1) + lI + lP, wordK I P (64 * (2 * a + c + 12) + 7) (C * 2 ^ p), Nat.succ_pos _, wordK_pos _ _ _ _, fun W hW =>
    below_words_at head ok hI hP rfl (by omega) (by omega) (by omega) (by omega) fun L hL => ⟨fI L (by omega), fP L (by omega)⟩⟩

end RangeLIS.Machine.BelowRoom
