import RangeLIS.Machine.RecWorst
import RangeLIS.Corridor.SizeMain

/-!
# Word-size conditions (1): binary searches, small functions, and questions to a kernel

`f.Safe σ args` says that every number that the program of `f` makes on these arguments fits into a word, and that every function argument is called in
its domain. Here are the functions that preprocessing, assignments and queries share. Everything is bounded by `2 ^ (L - 1)`, `L` the word length.

* `searchS_safe`: a binary search on `[lo, hi)` needs `2 hi`, and its test is asked only inside `[lo, hi)`. (For `bsearch`: `bsearch_safe` in `Pairs.lean`.)
* `log2S_safe`, `rootS_safe`: need `n`, and `(n + 1)²`.
* `KerOK m K`: what a kernel must satisfy to be asked: at most `m` keys, at most `m` cells, and `low[i] ≤ i` in the wavelet tree. The kernel of every word
  of at most `m` letters does (`SafeKerBuild.lean`). `kerAt_safe`: then every question is safe, for all arguments, if `2 m + 2` fits; `kerAt_abs`: the answer is
  between `0` and `m`.

What this does not say: that the arguments themselves fit; that comes from their encoding.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps RangeLIS.Corridor C.RangeLIS C.RangeLIS.Steps C.RangeLIS.Corridor

variable {σ : Setting}

/-! ### Words -/

/-- Every small number fits. -/
theorem Setting.big (σ : Setting) : 1000 ≤ 2 ^ (σ.L - 1) :=
  (show 1000 ≤ 2 ^ 10 by decide).trans (Nat.pow_le_pow_right (by decide) (by have := σ.pos; omega))

/-- An integer between `-b` and `b`. -/
theorem Setting.int {z : ℤ} {b : ℕ} (h : |z| ≤ b) (hb : b ≤ 2 ^ (σ.L - 1)) : σ.fits z := σ.small _ (by
  have : (z.natAbs : ℤ) ≤ b := by rw [Int.natCast_natAbs]; exact h
  omega)

/-! ### Searches -/

theorem searchS_safe {P : ℕ → Steps Bool} {lo hi : ℕ} {D : ℕ → Prop} (h : 2 * hi ≤ 2 ^ (σ.L - 1)) (hD : ∀ m, lo ≤ m → m < hi → D m) :
    C.RangeLIS.TreeAlg.searchS.Safe σ P lo hi D := by
  refine ⟨fun l h' => lo ≤ l ∧ h' ≤ hi, ⟨le_rfl, le_rfl⟩, fun l h' ⟨h1, h2⟩ => ?_⟩
  refine ⟨fun _ => Setting.nat (by omega), fun _ => hD _ (by omega) (by omega), fun _ => ⟨h1, by omega⟩, fun _ => Setting.nat (by omega),
    fun _ _ _ _ => ⟨by omega, h2⟩, fun _ _ _ _ => Setting.nat (by omega), fun _ _ _ _ => Setting.nat (by omega)⟩

theorem log2S_safe {n : ℕ} (h : n ≤ 2 ^ (σ.L - 1)) : log2S.Safe σ n := by
  refine ⟨fun n => n ≤ 2 ^ (σ.L - 1), h, fun n h => ⟨fun _ => by omega, ?_⟩⟩
  rintro h1 _ rfl
  rw [(SqrtAlg.log2S_spec _).1]
  have : Nat.log 2 (n / 2) ≤ n / 2 := Nat.log_le_self _ _
  exact Setting.nat (by omega)

theorem rootS_safe {n : ℕ} (h : (n + 1) * (n + 1) ≤ 2 ^ (σ.L - 1)) : SqrtAlg.rootS.Safe σ n := by
  have b := σ.big
  have h1 : 2 * (n + 1) ≤ 2 ^ (σ.L - 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · omega
    · exact (Nat.mul_le_mul_right _ (by omega)).trans h
  refine ⟨Setting.nat (by omega), bsearch_safe σ h1 (fun m hm => ?_) le_rfl⟩
  exact ⟨Setting.nat (by omega), Setting.nat (by omega), Setting.nat ((Nat.mul_le_mul (by omega) (by omega)).trans h)⟩

/-! ### Kernels -/

/-- In every node `low[i] ≤ i`. -/
def WavOK : WavTree → Prop
  | .nil => True
  | .leaf _ => True
  | .node _ low l r => (∀ i, low.getD i 0 ≤ i) ∧ WavOK l ∧ WavOK r

theorem wavAsk_le : ∀ (t : WavTree) (i z : ℕ), WavOK t → (wavAsk t i z).val ≤ i
  | .nil, _, _, _ => Nat.zero_le _
  | .leaf x, i, z, _ => by simp only [wavAsk, val_bind, val_pure]; split_ifs <;> omega
  | .node mid low l r, i, z, ⟨h1, h2, h3⟩ => by
    have e1 := h1 i
    have e2 := wavAsk_le l (low.getD i 0) z h2
    have e3 := wavAsk_le r (i - low.getD i 0) z h3
    simp only [wavAsk, val_bind, val_ite, val_pure]
    split_ifs <;> omega

theorem wavAsk_safe {t : WavTree} {i z : ℕ} (h : WavOK t) (hi : i ≤ 2 ^ (σ.L - 1)) : wavAsk.Safe σ t i z := by
  refine ⟨fun t i _ => WavOK t ∧ i ≤ 2 ^ (σ.L - 1), ⟨h, hi⟩, fun t i z ⟨h, hi⟩ => ⟨?_, ?_, ?_⟩⟩
  · rintro m low l r rfl _ rfl _
    exact ⟨h.2.1, (h.1 i).trans hi⟩
  · rintro m low l r rfl _ rfl _
    exact ⟨h.2.2, by omega⟩
  · rintro m low l r rfl _ rfl _ _ rfl
    have e1 := h.1 i
    have e2 := wavAsk_le r (i - low.getD i 0) z h.2.2
    exact Setting.nat (by omega)

/-- What a kernel must satisfy to be asked. `m`: a bound for the number of letters of its word. -/
def KerOK (m : ℕ) (K : Ker) : Prop := K.keys.size ≤ m ∧ K.idx.n ≤ m ∧ WavOK K.idx.tree

theorem KerOK.mono {m m' : ℕ} {K : Ker} (h : KerOK m K) (hm : m ≤ m') : KerOK m' K := ⟨h.1.trans hm, h.2.1.trans hm, h.2.2⟩

theorem wQuery_safe {x : WIdx} {l r : ℕ} (hn : 2 * x.n + 2 ≤ 2 ^ (σ.L - 1)) (hr : r + 1 ≤ 2 ^ (σ.L - 1)) (h : WavOK x.tree) : wQuery.Safe σ x l r := by
  refine ⟨Setting.nat hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl hl; exact Setting.nat (by omega)
  · rintro _ rfl hl; exact wavAsk_safe h (by omega)
  · rintro _ rfl hl; exact Setting.nat (by omega)
  · rintro _ rfl hl; exact wavAsk_safe h (by omega)
  · rintro _ rfl hl _ rfl
    have := wavAsk_le x.tree l (min (r + 1) x.n + 1) h
    exact Setting.nat (by omega)
  · rintro _ rfl hl _ rfl
    have := wavAsk_le x.tree (min (r + 1) x.n) (min (r + 1) x.n + 1) h
    exact Setting.nat (by omega)

theorem wQuery_le {x : WIdx} (l r : ℕ) (h : WavOK x.tree) : (wQuery x l r).val ≤ x.n := by
  have := wavAsk_le x.tree l (min (r + 1) x.n + 1) h
  simp only [wQuery, val_bind, val_ite, val_pure]
  split_ifs <;> omega

theorem rankN_le (nd : WinNode) (v : ℤ) : (SqrtAlg.rankN nd v).val ≤ nd.keys.size := bsearch_le _ _ _ _ le_rfl

theorem rankN_safe {nd : WinNode} (v : ℤ) (h : 2 * nd.keys.size ≤ 2 ^ (σ.L - 1)) : SqrtAlg.rankN.Safe σ nd v :=
  bsearch_safe σ h (fun _ _ => trivial) le_rfl

theorem winN_safe {m : ℕ} {K : Ker} (h : KerOK m K) (hm : 2 * m + 2 ≤ 2 ^ (σ.L - 1)) (u v : ℤ) : SqrtAlg.winN.Safe σ (some K) u v := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rintro _ e; cases e; exact rankN_safe _ (by omega)
  · rintro _ e; cases e; exact rankN_safe _ (by omega)
  · rintro _ e _ rfl _ rfl hl; cases e
    have := rankN_le K v
    exact wQuery_safe (by omega) (by omega) h3

/-- **Every question to a kernel is safe.** -/
theorem kerAt_safe {m : ℕ} {K : Ker} (h : KerOK m K) (hm : 2 * m + 2 ≤ 2 ^ (σ.L - 1)) (x z : ℕ) : kerAt.Safe σ K x z := winN_safe h hm _ _

/-- The answer of a kernel. -/
theorem kerAt_range {m : ℕ} {K : Ker} (h : KerOK m K) (x z : ℕ) : 0 ≤ (kerAt K x z).val ∧ (kerAt K x z).val ≤ m := by
  simp only [kerAt, SqrtAlg.winN, val_bind, val_ite, val_pure]
  split_ifs
  · exact ⟨Int.natCast_nonneg _, Int.ofNat_le.2 ((wQuery_le _ _ h.2.2).trans h.2.1)⟩
  · exact ⟨le_rfl, Int.natCast_nonneg _⟩

theorem kerAt_abs {m : ℕ} {K : Ker} (h : KerOK m K) (x z : ℕ) : |(kerAt K x z).val| ≤ m := by
  rw [abs_of_nonneg (kerAt_range h x z).1]; exact (kerAt_range h x z).2

end RangeLIS.Machine
