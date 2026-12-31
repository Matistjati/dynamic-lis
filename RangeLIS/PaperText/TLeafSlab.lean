import RangeLIS.PaperText.TLeafRun
import RangeLIS.PaperText.QSpec

/-!
# The slab of a leaf in a fixed run

A leaf of the outer partition, in a run `C` with the number `S`: what is true of its slab and its points at every date.

* `leaf_born`: "A leaf has at most `S²+E ≤ 2S²` points throughout."  `leaf_few`: the bound at every date of the epoch.
* `leafSetQ`, `leafSetQ_good`: what is given to the inner partition at a build.  `leaf_holds`: its points at every date.
* **`leaf_cert`**: "with the birth guarantee above and at most `Λ/256` intervening events in the span, the current optimal chain has at least `Λ-4Λ/256` birth points … Every use here is covered since `E≤S`.": the good random numbers of the run (`Good` in `Ctx`) give the hypothesis `Covered`, for at most `S` events in the leaf since the build.
* `leaf_price`: one unit of the inner partition is a power of the logarithm of `n`.  `leaf_reach`: `x² S ≤ 800 n` gives `x ≤ 29 (√(n/S) + 1)`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame
open WaveLIS (Point Sorted)
open RangeLIS.BelowHalf.Piece (Spot Setup Covered)
open RangeLIS.BelowHalf.Odds (gridAt)
open DynLIS.CubeOuter (Price lg)

variable {a c : ℕ} {C : Run a c} {s : ℕ} {en : Entry}

/-! ### The leaf at its birth -/

/-- What is known about a leaf at its birth. -/
theorem leaf_born (h : Born C s en) (hk : en.term.kind = .leaf) :
    (0 ≤ en.term.l ∧ en.term.l ≤ en.term.w ∧ en.term.w ≤ 2 * C.n) ∧ en.pts = C.own en s ∧ (C.own en s).length ≤ C.S ^ 2 := by
  obtain ⟨p, hp, he⟩ := h
  have ok := hp.entry en he
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ok.bounds
  exact ⟨⟨b1, by omega, b4⟩, ok.pts, by have := (ok.leaf hk).1; rw [ok.pts, ← pow_two] at this; exact this⟩

/-- "A leaf has at most `S²+E ≤ 2S²` points throughout." -/
theorem leaf_few (h : Born C s en) (hk : en.term.kind = .leaf) {t : ℕ} (hs : s ≤ t) (ht : t ≤ C.zs.length) (hE : t ≤ s + sizeE C.n C.S) : (C.own en s).length + (t - s) ≤ 2 * C.S ^ 2 ∧ (C.own en t).length ≤ 2 * C.S ^ 2 := by
  have h1 := own_slow (C := C.toCtx) (en := en) hs ht
  have h2 := (leaf_born h hk).2.2
  have h3 := C.sized.E_le_P
  omega

/-! ### The slab -/

theorem par_X (C : Run a c) : ((C.par.X : ℕ) : ℤ) = wide C.f := (wide_eq C.toCtx).symm

theorem slab_eq (C : Run a c) (t : BelowHalf.Term) : spotQ C.par t = ⟨2 * C.f.length + 2 * C.n + C.S, C.S, 256, C.ws, 0, ((2 * C.f.length : ℕ) : ℤ), t.l, t.w, 0, -1⟩ := rfl

/-- What is given to the inner partition when it is built, at the date `r`. -/
def leafSetQ (C : Run a c) (en : Entry) (r : ℕ) : Setup := ⟨spotQ C.par en.term, C.own en r, noInk (spotQ C.par en.term), 0⟩

theorem leaf_holds (C : Run a c) (en : Entry) (t : ℕ) : (spotQ C.par en.term).Holds (C.own en t) where
  sorted := own_sorted C.toCtx en t
  heights := (heights_nodup (C.legal.proper C.proper t)).sublist (List.filter_sublist.map _)
  inside z hz := by
    obtain ⟨h1, h2⟩ := mem_own.1 hz
    have := (C.inside t z h1).1
    rw [wide_eq] at this
    exact ⟨this, h2⟩
  size := by
    have := own_le C.toCtx en t
    rw [slab_eq]
    change (C.own en t).length ≤ 2 * C.f.length + 2 * C.n + C.S
    omega

theorem leafSetQ_good (h : Born C s en) (hk : en.term.kind = .leaf) (r : ℕ) : (leafSetQ C en r).Good := by
  obtain ⟨⟨h1, h2, h3⟩, -, -⟩ := leaf_born h hk
  have p := C.sized.S_two
  refine ⟨?_, leaf_holds C en r, ⟨fun i i1 i2 => absurd (i1.trans i2) (by norm_num [leafSetQ, spotQ]), fun i k i1 i2 i3 => absurd (i1.trans (i2.trans i3)) (by norm_num [leafSetQ, spotQ]),
    fun i t i1 i2 => absurd (i1.trans i2) (by norm_num [leafSetQ, spotQ]), fun i k t v i1 i2 i3 => absurd (i1.trans (i2.trans i3)) (by norm_num [leafSetQ, spotQ])⟩,
    ⟨fun i t i1 i2 => absurd (i1.trans i2) (by norm_num [leafSetQ, spotQ]), fun i i1 i2 => absurd (i1.trans i2) (by norm_num [leafSetQ, spotQ])⟩⟩
  change (spotQ C.par en.term).Good
  rw [slab_eq]
  constructor
  · change 1 ≤ C.S ∧ C.S ≤ 2 * C.f.length + 2 * C.n + C.S; omega
  · change 2 ≤ 256 ∧ 256 ≤ 400; omega
  · change (0 : ℤ) ≤ ((2 * C.f.length : ℕ) : ℤ) ∧ ((2 * C.f.length : ℕ) : ℤ) - 0 ≤ ((2 * C.f.length + 2 * C.n + C.S : ℕ) : ℤ)
    push_cast; omega
  · change 0 ≤ en.term.l ∧ en.term.l ≤ en.term.w ∧ en.term.w ≤ ((2 * C.f.length + 2 * C.n + C.S : ℕ) : ℤ)
    push_cast; omega
  · change (-1 : ℤ) - 0 ≤ ((2 * C.f.length + 2 * C.n + C.S : ℕ) : ℤ)
    push_cast; omega

/-! ### The certificate -/

/-- **The sampled layers are good**, as long as there were at most `S` events in the leaf since the build at the date `r`. -/
theorem leaf_cert (h : Born C s en) (hk : en.term.kind = .leaf) {r t : ℕ} (hr : r ≤ t) (ht : t ≤ C.zs.length) (calm : (C.calls en r t).length ≤ C.S) :
    Covered (spotQ C.par en.term) (C.own en r) (C.own en t) := by
  obtain ⟨⟨h1, h2, h3⟩, -, -⟩ := leaf_born h hk
  have w : (spotQ C.par en.term).x₁ = wide C.f := par_X C
  have p := C.sized.S_two
  have := C.toCtx.covered false hr ht (q := spotQ C.par en.term) rfl (show 0 < C.S by omega) rfl ⟨le_rfl, by rw [w, wide_eq]; exact Int.natCast_nonneg _, w.le⟩ ⟨h1, h2, h3⟩ (by rw [w]; exact calm)
  rw [w] at this
  change Covered _ (Odds.span _ 0 (wide C.f) en.term.l en.term.w) (Odds.span _ 0 (wide C.f) en.term.l en.term.w) at this
  rwa [span_own, span_own] at this

/-! ### Prices -/

theorem slab_lg (C : Run a c) (t : BelowHalf.Term) : lg (spotQ C.par t).n ≤ 8 * lg C.n := by
  have h1 : 2 ≤ lg C.n := leaf_two_le_lg C.n
  have h2 : C.n + 2 < 2 ^ lg C.n := lt_pow_lg C.n
  have h3 := C.width
  have h4 := C.sized.S_le
  refine (lg_le_of (k := lg C.n + 5) ?_).trans (by omega)
  change 2 * C.f.length + 2 * C.n + C.S + 2 < _
  rw [pow_add]
  omega

/-- **One unit of the inner partition** is a power of the logarithm of `n`. -/
theorem leaf_price (C : Run a c) (t : BelowHalf.Term) (P : Price) : 4 * (spotQ C.par t).unit P 0 + 300 * lg C.n ≤ unit (leafK a c P) (leafE P) C.n := by
  have h : (spotQ C.par t).unit P 0 ≤ P.c * 8 ^ P.e * (64 * (2 * a + c + 12) + 1) ^ 2 * lg C.n ^ leafE P := by
    unfold Piece.Spot.unit Price.unit leafE
    calc _ ≤ P.c * (8 * lg C.n) ^ P.e * (0 + 1) * ((64 * (2 * a + c + 12) + 1) * lg C.n) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (slab_lg C t) _))) (Nat.pow_le_pow_left (leaf_words C.toCtx) 2)
      _ = _ := by rw [mul_pow, mul_pow, pow_add]; ring
  have h1 : 2 ≤ lg C.n := leaf_two_le_lg C.n
  have h2 : lg C.n ≤ lg C.n ^ leafE P := Nat.le_self_pow (by unfold leafE; omega) _
  change _ ≤ (4 * (P.c * 8 ^ P.e * (64 * (2 * a + c + 12) + 1) ^ 2) + 300) * lg C.n ^ leafE P
  rw [Nat.add_mul, Nat.mul_assoc 4]
  omega

/-- `Õ(1+√(m/S)) = Õ(√(n/S))`, for `m ≤ n`. -/
theorem leaf_reach {n S y : ℕ} (hS : 1 ≤ S) (h : y ^ 2 * S ≤ 800 * n) : y ≤ 29 * (Nat.sqrt (n / S) + 1) := by
  set r := Nat.sqrt (n / S)
  have a : n / S < (r + 1) * (r + 1) := Nat.lt_succ_sqrt _
  have b : n < S * ((r + 1) * (r + 1)) := by
    have := Nat.lt_div_mul_add (a := n) hS
    calc n < n / S * S + S := this
      _ = S * (n / S + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ a
  by_contra hh
  have d : (29 * (r + 1)) ^ 2 * S < y ^ 2 * S := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (not_le.1 hh) (by norm_num)) hS
  have e : (29 * (r + 1)) ^ 2 * S = 841 * (S * ((r + 1) * (r + 1))) := by ring
  omega

end RangeLIS.PaperText.Below.Trade
