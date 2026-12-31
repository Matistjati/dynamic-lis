import RangeLIS.PaperText.PHalf

/-!
# The legs of a layer, and the two sublists

`fL P i x = d((a0,x), p_{i+1})`, `bL P i z = d(p_{i+1}, (a1,z))`, `hgt i` the height of `p_{i+1}`, for `i = 0 … k-1`.

* `monge_f`, `monge_b`: "By paper 2, Monge for vertices, for `p` earlier than `p'` the differences `A(u,p')-A(u,p)`, `C(p',v)-C(p,v)` are nondecreasing in their arguments on the common domains."
* `half_low`, `half_high`: the two sublists have the property `Half`. "In the first sublist `F` is nonincreasing in `x` and lies in `[0,H]`. … In the second, `B` is nondecreasing in `z`."
* `reads_low`, `reads_high`: the readers of the program are right for them.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.Pick

open RangeLIS.Steps RangeLIS.BelowHalf.Ord RangeLIS.BelowHalf.Sel
open RangeLIS.PaperText.E (OnePer Anti ch len ch_monge ch_mono ch_le_len SLt)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (first last first_iff last_iff first_range last_range first_cost_le last_cost_le)

variable {σ : Type} {q : PickBox} {L : PickLegs σ} {a b : ℤ} {k H κ : ℕ} {p : ℤ → E.Pt} {P : Finset E.Pt} {s : σ} {ys : Array ℤ} {mid : ℤ} {lo hi : ℤ → ℤ}

/-- the height of the pivot with the number `i` -/
def hgt (p : ℤ → E.Pt) (i : ℤ) : ℤ := (p (i + 1)).2

/-- its first leg -/
def fL (a : ℤ) (p : ℤ → E.Pt) (P : Finset E.Pt) (i x : ℤ) : ℤ := ch P (a, x) (p (i + 1))

/-- its second leg -/
def bL (b : ℤ) (p : ℤ → E.Pt) (P : Finset E.Pt) (i z : ℤ) : ℤ := ch P (p (i + 1)) (b, z)

section
variable (hq : PickLayer q a b k p)
include hq

theorem hgt_lt {i j : ℤ} (h1 : 0 ≤ i) (h2 : i < j) (h3 : j < k) : hgt p i < hgt p j := hq.anti.up _ _ (by omega) (by omega) (by omega)

theorem hgt_le {i j : ℤ} (h1 : 0 ≤ i) (h2 : i ≤ j) (h3 : j < k) : hgt p i ≤ hgt p j := by
  rcases h2.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (hgt_lt hq h1 h h3).le

theorem west {i j : ℤ} (h1 : 0 ≤ i) (h2 : i ≤ j) (h3 : j < k) : (p (j + 1)).1 ≤ (p (i + 1)).1 := hq.anti.west (by omega) (by omega) (by omega)

theorem slab_in {i : ℤ} (h1 : 0 ≤ i) (h3 : i < k) : (a ≤ (p (i + 1)).1 ∧ (p (i + 1)).1 ≤ b) ∧ q.x1 ≤ hgt p i ∧ hgt p i ≤ q.z2 := hq.inside _ (by omega) (by omega)

/-- The heights are different, so there are at most `2n+1` pivots. -/
theorem size_le : (k : ℤ) - 1 ≤ (2 * q.n : ℕ) := by
  have key : ∀ i : ℕ, i < k → hgt p 0 + i ≤ hgt p i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro h
      have := ih (by omega)
      have := hgt_lt hq (i := i) (j := (i + 1 : ℕ)) (by omega) (by omega) (by omega)
      push_cast at *; omega
  rcases Nat.eq_zero_or_pos k with rfl | h
  · push_cast; omega
  · have h1 := key (k - 1) (by omega)
    have h2 := (slab_in hq (i := 0) le_rfl (by omega)).2.1
    have h3 := (slab_in hq (i := ((k - 1 : ℕ) : ℤ)) (by omega) (by omega)).2.2
    have := hq.keys
    push_cast at *; omega

/-- "The differences `F(x,p')-F(x,p)` are nondecreasing in `x`." -/
theorem monge_f (hP : OnePer P) {i i' x x' : ℤ} (h1 : 0 ≤ i) (h2 : i ≤ i') (h3 : i' < k) (h4 : x ≤ x') (h5 : x' ≤ hgt p i) :
    fL a p P i' x + fL a p P i x' ≤ fL a p P i x + fL a p P i' x' := by
  have s1 := slab_in hq h1 (by omega)
  have s2 := slab_in hq (by omega : 0 ≤ i') h3
  have hh := hgt_le hq h1 h2 h3
  have := (ch_monge hP (u := (a, x)) (u' := (a, x')) (v := p (i + 1)) (v' := p (i' + 1)) le_rfl h4 (west hq h1 h2 h3) hh ⟨s1.1.1, h5⟩ ⟨s2.1.1, h4.trans (h5.trans hh)⟩).2
  unfold fL; exact_mod_cast this

/-- "The differences `B(p',z)-B(p,z)` are nondecreasing in `z`." -/
theorem monge_b (hP : OnePer P) {i i' z z' : ℤ} (h1 : 0 ≤ i) (h2 : i ≤ i') (h3 : i' < k) (h4 : z ≤ z') (h5 : hgt p i' ≤ z) :
    bL b p P i z' + bL b p P i' z ≤ bL b p P i z + bL b p P i' z' := by
  have s1 := slab_in hq h1 (by omega)
  have s2 := slab_in hq (by omega : 0 ≤ i') h3
  have hh := hgt_le hq h1 h2 h3
  have := (ch_monge hP (u := p (i + 1)) (u' := p (i' + 1)) (v := (b, z)) (v' := (b, z')) (west hq h1 h2 h3) hh le_rfl h4 ⟨s2.1.2, h5⟩ ⟨s1.1.2, hh.trans (h5.trans h4)⟩).2
  unfold bL; exact_mod_cast this

end

theorem fL_anti {i x x' : ℤ} (h : x ≤ x') : fL a p P i x' ≤ fL a p P i x := by
  exact Int.ofNat_le.2 (ch_mono (P := P) (Q := P) (u := (a, x')) (u' := (a, x)) fun c hc h1 h2 => ⟨hc, ⟨h1.1, h.trans_lt h1.2⟩, h2⟩)

theorem bL_mono {i z z' : ℤ} (h : z ≤ z') : bL b p P i z ≤ bL b p P i z' := by
  exact Int.ofNat_le.2 (ch_mono (P := P) (Q := P) (v := (b, z)) (v' := (b, z')) fun c hc h1 h2 => ⟨hc, h1, h2.1, h2.2.trans h⟩)

/-! ### Three searches on the heights -/

/-- `mid`: the first pivot with height `≥ z1`; `lo x`: the first one with height `≥ x`; `hi z`: the last one with height `≤ z`. -/
structure Marks (q : PickBox) (k : ℕ) (p : ℤ → E.Pt) (mid : ℤ) (lo hi : ℤ → ℤ) : Prop where
  mid_in : 0 ≤ mid ∧ mid ≤ k
  mid : ∀ i : ℤ, 0 ≤ i → i < k → (q.z1 ≤ hgt p i ↔ mid ≤ i)
  lo_in : ∀ x, 0 ≤ lo x ∧ lo x ≤ k
  lo : ∀ x i : ℤ, 0 ≤ i → i < k → (x ≤ hgt p i ↔ lo x ≤ i)
  hi_in : ∀ z, -1 ≤ hi z ∧ hi z ≤ k - 1
  hi : ∀ z i : ℤ, 0 ≤ i → i < k → (hgt p i ≤ z ↔ i ≤ hi z)

theorem Marks.lo_mono (m : Marks q k p mid lo hi) {x x' : ℤ} (h : x ≤ x') : lo x ≤ lo x' := by
  have a := m.lo_in x; have b := m.lo_in x'
  by_cases c : lo x' < k
  · exact (m.lo x _ b.1 c).1 (h.trans ((m.lo x' _ b.1 c).2 le_rfl))
  · omega

theorem Marks.hi_mono (m : Marks q k p mid lo hi) {z z' : ℤ} (h : z ≤ z') : hi z ≤ hi z' := by
  have a := m.hi_in z; have b := m.hi_in z'
  by_cases c : 0 ≤ hi z
  · exact (m.hi z' _ c (by omega)).1 (((m.hi z _ c (by omega)).2 le_rfl).trans h)
  · omega

/-! ### The two sublists -/

/-- names `x` against pivots `0 … mid-1`: `F` -/
def lowF (q : PickBox) (a : ℤ) (p : ℤ → E.Pt) (P : Finset E.Pt) (mid : ℤ) (lo : ℤ → ℤ) : PMat :=
  ⟨fun x i => (q.x1 ≤ x ∧ x ≤ q.x2) ∧ (0 ≤ i ∧ i ≤ mid - 1) ∧ lo x ≤ i, fun x i => fL a p P i x⟩

/-- pivots `0 … mid-1` against `z`: `B` -/
def lowM (q : PickBox) (b : ℤ) (p : ℤ → E.Pt) (P : Finset E.Pt) (mid : ℤ) : PMat :=
  ⟨fun i z => (0 ≤ i ∧ i ≤ mid - 1) ∧ q.z1 ≤ z ∧ z ≤ q.z2, fun i z => bL b p P i z⟩

/-- names `-z` against pivots `-(k-1) … -mid`: `B` -/
def highF (q : PickBox) (b : ℤ) (k : ℕ) (p : ℤ → E.Pt) (P : Finset E.Pt) (mid : ℤ) (hi : ℤ → ℤ) : PMat :=
  ⟨fun z i => (-q.z2 ≤ z ∧ z ≤ -q.z1) ∧ (-(k - 1) ≤ i ∧ i ≤ -mid) ∧ -hi (-z) ≤ i, fun z i => bL b p P (-i) (-z)⟩

/-- pivots `-(k-1) … -mid` against `-x`: `F` -/
def highM (q : PickBox) (a : ℤ) (k : ℕ) (p : ℤ → E.Pt) (P : Finset E.Pt) (mid : ℤ) : PMat :=
  ⟨fun i x => (-(k - 1) ≤ i ∧ i ≤ -mid) ∧ -q.x2 ≤ x ∧ x ≤ -q.x1, fun i x => fL a p P (-i) (-x)⟩

variable (hq : PickLayer q a b k p) (hP : OnePer P) (hH : len P ≤ H) (m : Marks q k p mid lo hi)
include hq hP hH m

theorem half_low : Half (frameLow q mid) (lowF q a p P mid lo) (lowM q b p P mid) lo q.z1 H where
  okF _ _ := Iff.rfl
  okM _ _ := Iff.rfl
  lo_mono _ _ _ h _ := m.lo_mono h
  incF x x' i i' hx hi h h' := by
    obtain ⟨a1, a2, a3⟩ := h; obtain ⟨b1, b2, b3⟩ := h'
    have := m.mid_in; have l := m.lo_mono hx
    refine ⟨⟨⟨a1, b2, by omega⟩, b1, a2, by omega⟩, ?_⟩
    exact monge_f hq hP b2.1 hi (by omega) hx ((m.lo _ _ b2.1 (by omega)).2 b3)
  incM i i' z z' hi hz h h' := by
    obtain ⟨a1, a2⟩ := h; obtain ⟨b1, b2⟩ := h'
    have := m.mid_in
    refine ⟨⟨⟨a1, b2⟩, b1, a2⟩, ?_⟩
    have c := (m.mid i' b1.1 (by omega)).not.2 (by omega)
    exact monge_b hq hP a1.1 hi (by omega) hz (by omega)
  arg := hq.order.2.2
  up _ := bL_mono hq.order.2.2
  low _ := Int.natCast_nonneg _
  top _ := Int.ofNat_le.2 ((ch_le_len _ _ _).trans hH)

theorem half_high : Half (frameHigh q k mid) (highF q b k p P mid hi) (highM q a k p P mid) (fun z => -hi (-z)) (-q.x2) H where
  okF _ _ := Iff.rfl
  okM _ _ := Iff.rfl
  lo_mono z z' _ h _ := neg_le_neg (m.hi_mono (neg_le_neg h))
  incF z z' i i' hz hi h h' := by
    obtain ⟨a1, a2, a3⟩ := h; obtain ⟨b1, b2, b3⟩ := h'
    have := m.mid_in; have l := m.hi_mono (neg_le_neg hz)
    refine ⟨⟨⟨a1, b2, by omega⟩, b1, a2, by omega⟩, ?_⟩
    have := monge_b hq hP (i := -i') (i' := -i) (z := -z') (z' := -z) (by omega) (by omega) (by omega) (by omega) ((m.hi _ _ (by omega) (by omega)).2 (by omega))
    simp only [highF]; omega
  incM i i' x x' hi hx h h' := by
    obtain ⟨a1, a2⟩ := h; obtain ⟨b1, b2⟩ := h'
    have := m.mid_in
    refine ⟨⟨⟨a1, b2⟩, b1, a2⟩, ?_⟩
    have c := (m.mid (-i') (by omega) (by omega)).2 (by omega)
    have := hq.order
    have := monge_f hq hP (i := -i') (i' := -i) (x := -x') (x' := -x) (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [highM]; omega
  arg := neg_le_neg hq.order.1
  up _ := by simp only [highM, frameHigh, neg_neg]; exact fL_anti hq.order.1
  low _ := Int.natCast_nonneg _
  top _ := Int.ofNat_le.2 ((ch_le_len _ _ _).trans hH)

end RangeLIS.PaperText.Below.Pick
