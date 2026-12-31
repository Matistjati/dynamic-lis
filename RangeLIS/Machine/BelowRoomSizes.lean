import RangeLIS.Machine.BelowRoomNum

/-!
# The two programs of the third theorem, as numbers

The two programs `initV K e a c`, `progV K e a c` contain the numbers `K`, `e`, `a`, `c`; everything else in them is fixed, and the kernel can count it (`decide +kernel`; equal parts are counted only once).

* `init_pairs`, `prog_pairs`: at most `10 ^ 9` pairs each.
* `init_fits`, `prog_fits`: no number in them is larger than `10 ^ 8`, except `K`, `e`, `a`, `c`.
* `topQ_le`: the room that the certificates want.
* `wordK_le`: the constant in front of the word size (`wordK`: preprocessing, memory and time together) is at most `2 ^ 55 · s · c₀`, where `c₀` is the constant of the counted theorem and `s = 2 a + c + 12`.

What it does NOT say: that these numbers are needed. The constants of the certificates are upper bounds, some of them very generous.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.BelowRoom

open V
open Final (Tree)
open C.RangeLIS.BelowHalf.Frame.Layers

/-! ### Counting in the kernel -/

/-- `V.pairs` by the recursor, so that the kernel can compute it. -/
noncomputable def tally (v : V) : ℕ := V.rec (fun _ => 0) (fun _ _ x y => Nat.add (Nat.add x y) 1) v
/-- The largest number in a value. -/
noncomputable def most (v : V) : ℕ := V.rec (fun z => z.natAbs) (fun _ _ x y => Nat.max x y) v

theorem tally_eq : ∀ v : V, tally v = v.pairs
  | int _ => rfl
  | pair a b => by
    change Nat.add (Nat.add (tally a) (tally b)) 1 = _
    rw [tally_eq a, tally_eq b]; rfl

/-- No number in `v` is larger than `m`. -/
def Low (m : ℕ) : V → Prop
  | int z => z.natAbs ≤ m
  | pair a b => Low m a ∧ Low m b

theorem low_most {m : ℕ} : ∀ v : V, most v ≤ m → Low m v
  | int _, h => h
  | pair a b, h => ⟨low_most a ((Nat.le_max_left _ _).trans h), low_most b ((Nat.le_max_right _ _).trans h)⟩

theorem low_more {m n : ℕ} (h : m ≤ n) : ∀ v : V, Low m v → Low n v
  | int _, l => l.trans h
  | pair a b, l => ⟨low_more h a l.1, low_more h b l.2⟩

theorem fits_low {m L : ℕ} (h : m < 2 ^ L) : ∀ t : Tree, Low m t.val → t.Fits L
  | .num _, l => l.trans_lt h
  | .pair a b, l => ⟨fits_low h a l.1, fits_low h b l.2⟩

/-! ### The programs -/

theorem init_pairs {I : Tree} {K e a c : ℕ} (hI : I.val = initV K e a c) : I.pairs ≤ 10 ^ 9 := by
  have h1 : headG.code.pairs + startG.code.pairs ≤ 9 * 10 ^ 8 := by rw [← tally_eq, ← tally_eq]; decide +kernel
  rw [← tree_pairs, hI]
  simp only [initV, headC, startC, lits, seq, both, quote, path, fst, snd, prim, V.pairs]
  omega

theorem prog_pairs {P : Tree} {K e a c : ℕ} (hP : P.val = progV K e a c) : P.pairs ≤ 10 ^ 9 := by
  have h1 : assignG.code.pairs + askG.code.pairs ≤ 9 * 10 ^ 8 := by rw [← tally_eq, ← tally_eq]; decide +kernel
  rw [← tree_pairs, hP]
  simp only [progV, assignC, askC, lits, seq, both, branch, quote, path, fst, snd, ident, prim, V.pairs]
  omega

theorem init_fits {I : Tree} {K e a c m L : ℕ} (hI : I.val = initV K e a c) (hm : 10 ^ 8 ≤ m) (hK : K ≤ m) (he : e ≤ m) (ha : a ≤ m) (hc : c ≤ m) (hL : m < 2 ^ L) : I.Fits L := by
  have h1 : Low m headG.code := low_more hm _ (low_most _ (by decide +kernel))
  have h2 : Low m startG.code := low_more hm _ (low_most _ (by decide +kernel))
  refine fits_low hL I ?_
  rw [hI]
  simp only [initV, headC, startC, lits, seq, both, quote, path, fst, snd, prim, Low, h1, h2, Int.natAbs_natCast, and_true]
  omega

theorem prog_fits {P : Tree} {K e a c m L : ℕ} (hP : P.val = progV K e a c) (hm : 10 ^ 8 ≤ m) (hK : K ≤ m) (he : e ≤ m) (ha : a ≤ m) (hc : c ≤ m) (hL : m < 2 ^ L) : P.Fits L := by
  have h1 : Low m assignG.code := low_more hm _ (low_most _ (by decide +kernel))
  have h2 : Low m askG.code := low_more hm _ (low_most _ (by decide +kernel))
  refine fits_low hL P ?_
  rw [hP]
  simp only [progV, assignC, askC, lits, seq, both, branch, quote, path, fst, snd, ident, prim, Low, h1, h2, Int.natAbs_natCast, and_true]
  omega

/-! ### The constants of the certificates -/

theorem topQ_le (K e a c : ℕ) : topQ K e a c ≤ 4 * 10 ^ 8 + (K + e + a + c) := by
  have h : assignG.room + askG.room + hPush.room + startG.room ≤ 4 * 10 ^ 8 := by decide +kernel
  unfold topQ opQ
  omega

/-- The constant in front of the word size: the sum for preprocessing, for the pairs in use, and for the times. `c₂` is for the random words. -/
noncomputable def wordK (I P : Tree) (c₂ c₀ : ℕ) : ℕ := startK 1 c₀ + roomK I P 1 c₂ c₀ + (opA + opB * c₀ + 1)

theorem wordK_pos (I P : Tree) (c₂ c₀ : ℕ) : 1 ≤ wordK I P c₂ c₀ := by unfold wordK; omega

theorem wordK_le {I P : Tree} {K e a c s c₀ : ℕ} (hI : I.val = initV K e a c) (hP : P.val = progV K e a c) (hs : 12 ≤ s) (h0 : 1 ≤ c₀) : wordK I P (64 * s + 7) c₀ ≤ 2 ^ 55 * (s * c₀) := by
  have p1 := init_pairs hI
  have p2 := prog_pairs hP
  have e1 : headG.k ≤ 1000 ∧ headG.req ≤ 1000 ∧ startG.k ≤ 1000 ∧ opA ≤ 1000 := by decide +kernel
  have e2 : startG.req ≤ 2 ^ 38 ∧ opB ≤ 2 ^ 39 := by decide +kernel
  have e3 : stepK ≤ 2 ^ 46 := by decide +kernel
  have m1 := Nat.mul_le_mul_right (2 * c₀ + 7) e1.2.1
  have m2 := Nat.mul_le_mul_right c₀ e2.1
  have m3 := Nat.mul_le_mul_right c₀ e2.2
  have m4 : stepK * ((1 + (64 * s + 7)) * (c₀ + 1)) ≤ 2 ^ 46 * (130 * (s * c₀)) := by
    refine Nat.mul_le_mul e3 ?_
    calc (1 + (64 * s + 7)) * (c₀ + 1) ≤ (65 * s) * (2 * c₀) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have m5 : c₀ ≤ s * c₀ := Nat.le_mul_of_pos_left _ (by omega)
  unfold wordK roomK startK
  generalize s * c₀ = y at *
  generalize headG.req * (2 * c₀ + 7) = x1 at *
  generalize startG.req * c₀ = x2 at *
  generalize opB * c₀ = x3 at *
  generalize stepK * _ = x4 at *
  clear e2 e3
  omega

end RangeLIS.Machine.BelowRoom
