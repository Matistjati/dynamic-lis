import RangeLIS.Short.AdvanceMain
import RangeLIS.Short.ShortSizeKitIn

/-!
# Short proof, sizes of the numbers in the desks, 3: the state of a leg calculation

**Paper:** `sec:formal`, "The size of the numbers".

`KitNum M s`: all numbers that stand in the data of the state `s` are at most `M` in absolute value.

| stored | field |
|---|---|
| the numbers of the calculation: cuts, first names, last name | `cuts`, `names` |
| the place and the date of birth | `place` |
| the base of the keys and its number of digits (a key is `< p³`) | `digits` |
| the changes of the profiles since the birth: tags, values, minima | `gain` |
| the live maxima of the terms: the four stores of each version (weights, maxima, witnesses, gaps), the first name | `terms` |

Functions in the state (the scores of the birth, (D3), the last profiles) are not data.  The keys of the dictionaries are not stored: a key is a path in the tree.
**`inv_num`**: the invariant of the kit gives `KitNum M` for `M ≥ (n + u + 2)^19`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf (Dual.Roots)
open RangeLIS.BelowHalf.Store (Vec)

/-- All numbers of a store: first place, last place, depth, and those in the tree. -/
def VecNum (M : ℕ) (v : Vec) : Prop := |v.lo| ≤ (M : ℤ) ∧ |v.hi| ≤ (M : ℤ) ∧ v.d ≤ M ∧ ∀ x ∈ v.t.nums, |x| ≤ (M : ℤ)
/-- One version of a live maximum. -/
def RootsNum (M : ℕ) (R : Dual.Roots) : Prop := VecNum M R.b ∧ VecNum M R.G ∧ VecNum M R.u ∧ VecNum M R.z
/-- A cell. -/
def CelNum (M : ℕ) (K : Cel) : Prop := |K.i₀| ≤ (M : ℤ) ∧ K.d ≤ M ∧ K.got.All (RootsNum M)
/-- A term. -/
def TRecNum (M : ℕ) : TRec → Prop
  | .ord K => CelNum M K
  | .high Rs => ∀ R ∈ Rs, CelNum M R.one ∧ CelNum M R.two

/-- **The numbers of the desk of a leg calculation.** -/
structure KitNum (M : ℕ) (s : ASt) : Prop where
  cuts : s.C.t ≤ M ∧ s.C.cuts.size ≤ M ∧ ∀ f ≤ s.C.t, |s.C.cut f| ≤ (M : ℤ)
  names : |s.C.i₁| ≤ (M : ℤ) ∧ s.C.firsts.size ≤ M ∧ ∀ f ≤ s.C.t, |s.C.fst f| ≤ (M : ℤ)
  place : |s.I.a| ≤ (M : ℤ) ∧ |s.I.b| ≤ (M : ℤ) ∧ |s.I.d| ≤ (M : ℤ) ∧ |s.I.e| ≤ (M : ℤ) ∧ s.I.D₀ ≤ M
  digits : s.d ≤ M ∧ s.p ≤ M
  gain : s.gain.All (VecNum M)
  terms : s.terms.All (TRecNum M)

section
variable {a M : ℕ}

theorem VOk.num {I : Place} {v : Vec} {n : ℕ} (h : VOk I a v) (l : 2 * a ≤ M) (h1 : |I.d| ≤ (M : ℤ)) (h2 : |I.e| ≤ (M : ℤ)) (h3 : I.e - I.d ≤ n) (h4 : n + 3 ≤ M) : VecNum M v := by
  obtain ⟨f, e1, e2, e3⟩ := h
  refine ⟨by rw [e1]; exact h1, by rw [e2]; exact h2, by have := e3 n h3; have := Curve.Size.lg_small n; omega, fun x hx => ?_⟩
  have := BelowHalf.Store.Node.Fits.stored (Int.natCast_nonneg a) le_rfl f x hx
  have l' : 2 * (a : ℤ) ≤ M := by exact_mod_cast l
  omega

theorem Sm.num {R : Dual.Roots} (h : Sm a R) (l : 100 * a ^ 2 + a ≤ M) (l2 : 2 * a + 3 ≤ M) : RootsNum M R := by
  have l' : 100 * (a : ℤ) ^ 2 + a ≤ M := by exact_mod_cast l
  obtain ⟨h, f1, f2, f3, f4⟩ := h
  have go : ∀ v : Vec, v.Fits (50 * (a : ℤ) ^ 2) (a + 50 * (a : ℤ) ^ 2) → Fr a v → VecNum M v := fun v q f => by
    obtain ⟨⟨x1, x2⟩, x3⟩ := f
    refine ⟨x1.trans (by omega), x2.trans (by omega), x3.trans l2, fun x hx => ?_⟩
    have := BelowHalf.Store.Node.Fits.stored (by positivity) (by omega) q x hx
    omega
  exact ⟨go _ h.b f1, go _ h.G f2, go _ h.u f3, go _ h.z f4⟩

theorem Cel.Sz.num {K : Cel} {x : ℤ} (h : K.Sz a x) (l : 100 * a ^ 2 + a ≤ M) (l2 : 2 * a + 3 ≤ M) (hx : |x| + a ≤ M) : CelNum M K := by
  refine ⟨?_, by have := h.digits; omega, h.got.imp fun _ q => q.num l l2⟩
  have := h.first
  rw [abs_le] at this ⊢; have := neg_abs_le x; have := le_abs_self x; omega

theorem TRec.Sz.num {r : TRec} {x : ℤ} (h : r.Sz a x) (l : 100 * a ^ 2 + a ≤ M) (l2 : 2 * a + 3 ≤ M) (hx : |x| + a ≤ M) : TRecNum M r := by
  cases r with
  | ord K => exact Cel.Sz.num h l l2 hx
  | high Rs => exact fun R hR => ⟨(h R hR).1.num l l2 hx, (h R hR).2.num l l2 hx⟩
end

/-- The cuts of a place lie in it. -/
theorem cuts_in {C : Calc} {W : Truth} {now : ℕ} (h : C.Ok W now) : ∀ f ≤ C.t, C.I.a ≤ C.cut f ∧ C.cut f ≤ C.I.b := by
  obtain ⟨-, ⟨c0, c1⟩, up⟩ := h.cuts
  have lo : ∀ f, f ≤ C.t → C.I.a ≤ C.cut f := fun f => by
    induction f with
    | zero => intro _; rw [c0]
    | succ f ih => intro q; exact (ih (by omega)).trans (up f (by omega))
  have hi : ∀ m f, f + m = C.t → C.cut f ≤ C.I.b := fun m => by
    induction m with
    | zero => intro f q; rw [← c1, ← q]; exact le_rfl
    | succ m ih => intro f q; exact (up f (by omega)).trans (ih (f + 1) (by omega))
  exact fun f hf => ⟨lo f hf, hi (C.t - f) f (by omega)⟩

theorem two_L (n : ℕ) : 2 ^ L n ≤ 128 * (n + 2) := by
  obtain ⟨x, ex⟩ : ∃ x, x = 64 * (n + 2) := ⟨_, rfl⟩
  have e : L n = Nat.clog 2 x := by rw [ex]; unfold L; with_reducible rfl
  have h := Nat.pow_pred_clog_lt_self (b := 2) one_lt_two (x := x) (by omega)
  rw [Nat.pred_eq_sub_one, ← e] at h
  have L6 := Text.six_le n
  generalize L n = l at h L6 e ⊢
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  rw [pow_succ]; omega

/-- The bound is large enough. -/
theorem num_big {n u M : ℕ} (h : (n + u + 2) ^ 19 ≤ M) : 100 * clk n u ^ 2 + clk n u ≤ M ∧ 12 * (n + 2) + clk n u ≤ M ∧ (128 * (n + 2)) ^ 2 ≤ M ∧ u ≤ M := by
  obtain ⟨N, eN⟩ : ∃ N, N = n + u + 2 := ⟨_, rfl⟩
  have hN : 2 ≤ N := by omega
  have n1 : n + 2 ≤ N := by omega
  rw [← eN] at h
  have c : clk n u ≤ N ^ 6 := (Nat.mul_le_mul (Nat.pow_le_pow_left n1 5) (show u + 1 ≤ N by omega)).trans (le_of_eq (by ring))
  have p1 : 1 ≤ N ^ 6 := Nat.one_le_pow _ _ (by omega)
  have p7 : 128 ≤ N ^ 7 := le_trans (by norm_num) (Nat.pow_le_pow_left hN 7)
  have p12 : N ^ 6 ≤ N ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
  have q : 128 * N ^ 12 ≤ M := le_trans (Nat.mul_le_mul_right _ p7) (le_trans (le_of_eq (by ring)) h)
  have c2 : clk n u ^ 2 ≤ N ^ 12 := (Nat.pow_le_pow_left c 2).trans (le_of_eq (by ring))
  have n6 : N ≤ N ^ 12 := Nat.le_self_pow (by norm_num) N
  refine ⟨by omega, by omega, ?_, by omega⟩
  have p17 : 128 ^ 2 ≤ N ^ 14 := le_trans (by norm_num) (Nat.pow_le_pow_left hN 14)
  calc (128 * (n + 2)) ^ 2 ≤ (128 * N) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ = 128 ^ 2 * N ^ 2 := by ring
    _ ≤ N ^ 14 * N ^ 2 := Nat.mul_le_mul_right _ p17
    _ = N ^ 16 := by ring
    _ ≤ N ^ 19 := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ M := h

/-- **The numbers of a right desk.** -/
theorem inv_num {b β K : ℕ} {C : Calc} {W : Truth} {u : ℕ} {G : ℕ → GView} {T : ℕ → ℕ → Prop} {s : ASt} {M : ℕ} (i : AInv b β K C W u G T s) (nm : C.toCalcData.Named W.n) (h : (W.n + u + 2) ^ 19 ≤ M) : KitNum M s := by
  obtain ⟨m1, m2, m3, m4⟩ := num_big h
  obtain ⟨now, ok, d1, d2⟩ := i.ok
  obtain ⟨hW, hn⟩ := i.truth
  have cl : 1 ≤ clk W.n u := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  obtain ⟨X, eX⟩ : ∃ X, X = clk W.n u := ⟨_, rfl⟩
  have x2 : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) X
  rw [← eX] at m1 m2 cl
  have big : 12 * (W.n + 2) ≤ M := by omega
  have pos := hW.pos.2
  have hI := ok.place.1
  obtain ⟨s1, s2, s3⟩ := hI.slab
  obtain ⟨l1, l2, l3⟩ := hI.labels
  obtain ⟨⟨t1, t2, t3⟩, -, -⟩ := ok.cuts
  obtain ⟨g1, g2, g3⟩ := ok.suffix
  obtain ⟨n1, n2⟩ := nm
  have tp : C.t < s.p := i.size.groups
  have dg : s.p ≤ (128 * (W.n + 2)) ^ 2 := by
    rw [i.size.p]
    calc 2 ^ s.d ≤ 2 ^ (2 * L W.n) := Nat.pow_le_pow_right (by norm_num) i.digits
      _ = (2 ^ L W.n) ^ 2 := by rw [mul_comm, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left (two_L W.n) 2
  have dp : s.d < s.p := by rw [i.size.p]; exact Nat.lt_two_pow_self
  have key : ∀ x : ℤ, 0 ≤ x → x ≤ 12 * (W.n + 2) → |x| ≤ (M : ℤ) := fun x h1 h2 => by rw [abs_of_nonneg h1]; omega
  obtain ⟨e1, e2⟩ := i.size.same
  have cin := cuts_in ok
  have fin : ∀ f ≤ C.t, 0 ≤ C.fst f ∧ C.fst f ≤ W.n + 2 := fun f hf => by
    have a1 := first_le ok hf le_rfl
    have a2 := first_le ok (Nat.zero_le f) hf
    omega
  have i1 : 0 ≤ C.i₁ := by omega
  refine ⟨?_, ?_, ?_, ⟨by omega, by omega⟩, i.gains.1.imp fun v q => ?_, i.terms.1.imp fun r q => q.num (by rw [← eX]; omega) (by rw [← eX]; omega) ?_⟩
  · rw [e1]
    exact ⟨by omega, by rw [t2]; omega, fun f hf => key _ (s1.trans (cin f hf).1) (by have := (cin f hf).2; omega)⟩
  · rw [e1]
    exact ⟨key _ i1 (by omega), by rw [t3]; omega, fun f hf => key _ (fin f hf).1 (by have := (fin f hf).2; omega)⟩
  · rw [e2]
    exact ⟨key _ s1 (by omega), key _ (by omega) (by omega), key _ l1 (by omega), key _ (by omega) (by omega), d1.trans m4⟩
  · rw [e2] at q
    exact q.num (n := W.n) (by rw [← eX]; omega) (key _ l1 (by omega)) (key _ (by omega) (by omega)) (by omega) (by omega)
  · rw [abs_of_nonneg i1, ← eX]; omega

end RangeLIS.Short
