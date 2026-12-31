import RangeLIS.Short.AdvanceJumps
import RangeLIS.Short.AdvanceProf
import RangeLIS.Short.LowInputs

/-!
# Short proof: the two stores of the desk

`GainsAt`, `Terms`: what the stores hold, if the name `i` has reached the date `dt f i` at the cut `f` and in the group `f`.  While lem:advance runs, a name is at the date `D` in the groups that it has passed, and at `u` in the others.  `Size`: the keys of names and terms are numbers with `2 d` and `3 d` digits, and different.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Store (Vec)

/-- The normalised old row `i` at the cut in the west of the group `f`, at the date `D`. -/
def Calc.norm (C : Calc) (dt : ℕ → ℤ → ℕ) (f : ℕ) : Pass.Term → ℤ → ℤ → ℤ := fun t i x => C.F (dt f i) (f - 1) i x - C.F (dt f i) (f - 1) i t.X₀

/-- **The changes of the profiles.** -/
def GainsAt (s : ASt) (a : ℕ) (V : Dic Vec) (C : Calc) (dt : ℕ → ℤ → ℕ) : Prop := V.All (VOk s.I a) ∧ ∀ f ≤ C.t, ∀ i, C.fst f ≤ i → i ≤ C.i₁ → RowOk V (2 * s.d) (s.rowKey f i) C.I.d C.I.e fun z => C.F (dt f i) f i z - C.F C.I.D₀ f i z

/-- The same without the sizes. -/
def Gains (s : ASt) (V : Dic Vec) (C : Calc) (dt : ℕ → ℤ → ℕ) : Prop := ∀ f ≤ C.t, ∀ i, C.fst f ≤ i → i ≤ C.i₁ → RowOk V (2 * s.d) (s.rowKey f i) C.I.d C.I.e fun z => C.F (dt f i) f i z - C.F C.I.D₀ f i z

/-- **The records of the terms** `A f j`; (D3) for the date `dc f`. -/
def Terms (n κ a : ℕ) (s : ASt) (T : Dic TRec) (C : Calc) (W : Truth) (G : ℕ → GView) (A : ℕ → ℕ → Prop) (dc : ℕ → ℕ) (dt : ℕ → ℤ → ℕ) : Prop :=
  T.All (TRec.Sz a C.i₁) ∧ ∀ f, 1 ≤ f → f ≤ C.t → C.fst (f - 1) ≤ C.i₁ → ∀ j, A f j → ∀ τ, ((G f).term j).val = some τ → ∃ r, s.Has T f τ.box r ∧ RecOk n κ a W (C.slab C.I f) (C.fst (f - 1)) C.i₁ (dc f) (dt f) (C.norm dt f) τ r

/-- **The clock at the date `u`**: a power of `n` for each date.  This is the bound of all numbers in the desk. -/
def clk (n u : ℕ) : ℕ := (n + 2) ^ 5 * (u + 1)

/-- One save: `p` names, `t` cuts, `k` events. -/
theorem clk_step {n u D k p t : ℕ} (hn : 64 ≤ n) (hk : k ≤ D - u) (h : u ≤ D) (hp : p ≤ n + 1) (ht : t ≤ n) : clk n u + p * (t * (60 * ((n + 1) * k))) ≤ clk n D := by
  obtain ⟨m, rfl⟩ : ∃ m, D = u + m := ⟨D - u, by omega⟩
  have h1 : p * (t * (60 * ((n + 1) * k))) ≤ (n + 2) * ((n + 2) * ((n + 2) * ((n + 2) * m))) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))))
  have h2 : (n + 2) ^ 4 ≤ (n + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  unfold clk
  calc _ ≤ (n + 2) ^ 5 * (u + 1) + (n + 2) ^ 4 * m := Nat.add_le_add_left (h1.trans (le_of_eq (by ring))) _
    _ ≤ (n + 2) ^ 5 * (u + 1) + (n + 2) ^ 5 * m := Nat.add_le_add_left (Nat.mul_le_mul_right _ h2) _
    _ = _ := by ring

theorem clk_cold {n u l : ℕ} (hn : 64 ≤ n) (hl : l ≤ n) : 8 * (n + 2) ^ 4 + n + 2 * l + 2 ≤ clk n u := by
  have h : n + 2 ≤ (n + 2) ^ 4 := Nat.le_self_pow (by omega) _
  unfold clk
  calc _ ≤ (n + 2) ^ 4 * (n + 2) := by nlinarith
    _ = (n + 2) ^ 5 := by ring
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)

theorem clk_mono (n : ℕ) {u D : ℕ} (h : u ≤ D) : clk n u ≤ clk n D := Nat.mul_le_mul_left _ (by omega)

/-- The state belongs to the calculation, and its keys are long enough. -/
structure ASt.Size (s : ASt) (C : Calc) : Prop where
  same : s.C = C.toCalcData ∧ s.I = C.I
  p : s.p = 2 ^ s.d
  groups : C.t < s.p
  names : C.i₁ - C.fst C.t < s.p
  heights : C.I.e - C.I.d < s.p

theorem first_le {C : Calc} {W : Truth} {now : ℕ} (h : C.Ok W now) {f f' : ℕ} (a : f ≤ f') (b : f' ≤ C.t) : C.fst f' ≤ C.fst f := by
  induction f', a using Nat.le_induction with
  | base => exact le_rfl
  | succ g _ ih => exact (h.suffix.1 g (by omega)).trans (ih (by omega))

/-- Two numbers written with the base `p`. -/
theorem pair_eq {p a b x y : ℕ} (hx : x < p) (hy : y < p) (h : a * p + x = b * p + y) : a = b ∧ x = y := by
  have h1 := congrArg (· / p) h
  have h2 := congrArg (· % p) h
  have p0 : 0 < p := by omega
  simp only [Nat.mul_comm _ p, Nat.mul_add_div p0, Nat.mul_add_mod, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, add_zero] at h1 h2
  exact ⟨h1, h2⟩

theorem pair_lt {p q a x : ℕ} (ha : a < q) (hx : x < p) : a * p + x < q * p := by
  calc a * p + x < a * p + p := by omega
    _ = (a + 1) * p := by ring
    _ ≤ q * p := Nat.mul_le_mul_right _ ha

section
variable {s : ASt} {C : Calc} {W : Truth} {now : ℕ}

theorem ASt.Size.row (h : s.Size C) (ok : C.Ok W now) {f : ℕ} {i : ℤ} (hf : f ≤ C.t) (h1 : C.fst f ≤ i) (h2 : i ≤ C.i₁) : s.rowKey f i < 2 ^ (2 * s.d) := by
  have a := first_le ok hf le_rfl
  have b := h.names
  have g := h.groups
  unfold rowKey
  rw [h.same.1, two_mul, pow_add, ← h.p]
  exact pair_lt (by omega) (by omega)

theorem ASt.Size.row_inj (h : s.Size C) (ok : C.Ok W now) {f f' : ℕ} {i i' : ℤ} (hf : f ≤ C.t) (h1 : C.fst f ≤ i) (h2 : i ≤ C.i₁) (hf' : f' ≤ C.t) (h1' : C.fst f' ≤ i') (h2' : i' ≤ C.i₁) (e : s.rowKey f i = s.rowKey f' i') : f = f' ∧ i = i' := by
  have a := first_le ok hf le_rfl
  have a' := first_le ok hf' le_rfl
  have b := h.names
  unfold rowKey at e
  rw [h.same.1] at e
  obtain ⟨e1, e2⟩ := pair_eq (by omega) (by omega) e
  exact ⟨e1, by omega⟩

variable {G : GView} {J : Place} {u D ω κ cφ cρ : ℕ} {fin : Prop} {src : List PaperText.Below.Pt} {i₀ : ℤ}

/-- The first site and the first end of a term are a pair of the range. -/
theorem box_corner (hJ : J.d = C.I.d ∧ J.e = C.I.e) (hG : G.Good W J u D ω κ cφ cρ fin (Pairs C.I) src i₀) {j : ℕ} {τ : TermView} (e : (G.term j).val = some τ) :
    Pairs C.I τ.box.X₀ τ.box.C₀ ∧ τ.box.Site τ.box.X₀ ∧ τ.box.End τ.box.C₀ := by
  have g := (hG.term j).2.2 τ e
  have b := g.box
  have k := g.kind
  have b1 := b.1.x
  have b2 := b.1.x₀
  have b3 := b.1.c₁
  refine ⟨⟨by omega, ?_, by omega⟩, ⟨le_rfl, b1⟩, le_rfl, b.2⟩
  split_ifs at k <;> omega

theorem ASt.Size.term (h : s.Size C) (hJ : J.d = C.I.d ∧ J.e = C.I.e) (hG : G.Good W J u D ω κ cφ cρ fin (Pairs C.I) src i₀) {f j : ℕ} (hf : f ≤ C.t) {τ : TermView} (e : (G.term j).val = some τ) :
    s.termKey f τ.box < 2 ^ (3 * s.d) := by
  obtain ⟨⟨a1, a2, a3⟩, -, -⟩ := box_corner hJ hG e
  have g := h.groups
  have b := h.heights
  unfold termKey
  rw [h.same.2, show 3 * s.d = s.d + s.d + s.d by ring, pow_add, pow_add, ← h.p]
  exact pair_lt (pair_lt (by omega) (by omega)) (by omega)

/-- The keys of the terms of one group. -/
theorem ASt.Size.keys (h : s.Size C) (hJ : J.d = C.I.d ∧ J.e = C.I.e) (hG : G.Good W J u D ω κ cφ cρ fin (Pairs C.I) src i₀) {f : ℕ} (hf : f ≤ C.t) : s.Keys G f where
  small j τ e := h.term hJ hG hf e
  inj j j' τ τ' e e' q := by
    obtain ⟨⟨a1, a2, a3⟩, s1, s2⟩ := box_corner hJ hG e
    obtain ⟨⟨b1, b2, b3⟩, r1, r2⟩ := box_corner hJ hG e'
    have b := h.heights
    unfold termKey at q
    rw [h.same.2] at q
    obtain ⟨q1, q2⟩ := pair_eq (by omega) (by omega) q
    obtain ⟨-, q3⟩ := pair_eq (by omega) (by omega) q1
    have x : τ'.box.X₀ = τ.box.X₀ := by omega
    have y : τ'.box.C₀ = τ.box.C₀ := by omega
    rw [x] at r1; rw [y] at r2
    exact (hG.part _ _ ⟨a1, a2, a3⟩).unique ⟨τ, e, s1, s2⟩ ⟨τ', e', r1, r2⟩

/-- Terms of different groups have different keys. -/
theorem ASt.Size.apart (h : s.Size C) {f f' : ℕ} (ne : f ≠ f') {t t' : Pass.Term} (a : Pairs C.I t.X₀ t.C₀) (b : Pairs C.I t'.X₀ t'.C₀) : s.termKey f t ≠ s.termKey f' t' := fun q => by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  have g := h.heights
  unfold termKey at q
  rw [h.same.2] at q
  obtain ⟨q1, -⟩ := pair_eq (by omega) (by omega) q
  exact ne (pair_eq (by omega) (by omega) q1).1
end

/-! ### Dates that agree on the names -/

theorem recOk_congr {n κ a : ℕ} {W : Truth} {J : Place} {i₀ i₁ : ℤ} {dc dc' : ℕ} {dt dt' : ℤ → ℕ} {w w' : Pass.Term → ℤ → ℤ → ℤ} {τ : TermView} {r : TRec} (h : RecOk n κ a W J i₀ i₁ dc dt w τ r) (hc : dc' = dc)
    (hd : ∀ i, i₀ ≤ i → i ≤ i₁ → dt' i = dt i) (hw : ∀ i, i₀ ≤ i → i ≤ i₁ → w' τ.box i = w τ.box i) : RecOk n κ a W J i₀ i₁ dc' dt' w' τ r :=
  ⟨h.fits, fun i x y => by rw [hd i x y, hw i x y]; exact h.now i x y, by rw [hc]; exact h.cols⟩

theorem GainsAt.congr {s : ASt} {a : ℕ} {V : Dic Vec} {C : Calc} {dt dt' : ℕ → ℤ → ℕ} (h : GainsAt s a V C dt) (e : ∀ f ≤ C.t, ∀ i, C.fst f ≤ i → i ≤ C.i₁ → dt' f i = dt f i) : GainsAt s a V C dt' := ⟨h.1, fun f hf i x y => by
  have := h.2 f hf i x y
  rwa [← e f hf i x y] at this⟩

theorem GainsAt.later {s : ASt} {a a' : ℕ} {V : Dic Vec} {C : Calc} {dt : ℕ → ℤ → ℕ} (h : GainsAt s a V C dt) (l : a ≤ a') : GainsAt s a' V C dt := ⟨h.1.imp fun _ q => q.later l, h.2⟩

theorem Terms.congr {n κ a : ℕ} {s : ASt} {T : Dic TRec} {C : Calc} {W : Truth} {G : ℕ → GView} {A : ℕ → ℕ → Prop} {dc : ℕ → ℕ} {dt dt' : ℕ → ℤ → ℕ} (h : Terms n κ a s T C W G A dc dt)
    (e : ∀ f, 1 ≤ f → f ≤ C.t → ∀ i, C.fst (f - 1) ≤ i → i ≤ C.i₁ → dt' f i = dt f i) : Terms n κ a s T C W G A dc dt' := ⟨h.1, fun f f1 f2 f3 j a τ q => by
  obtain ⟨r, x, y⟩ := h.2 f f1 f2 f3 j a τ q
  exact ⟨r, x, recOk_congr y rfl (e f f1 f2) fun i a b => by unfold Calc.norm; rw [e f f1 f2 i a b]⟩⟩

theorem Terms.later {n κ a a' : ℕ} {s : ASt} {T : Dic TRec} {C : Calc} {W : Truth} {G : ℕ → GView} {A : ℕ → ℕ → Prop} {dc : ℕ → ℕ} {dt : ℕ → ℤ → ℕ} (h : Terms n κ a s T C W G A dc dt) (l : a ≤ a') : Terms n κ a' s T C W G A dc dt :=
  ⟨h.1.imp fun _ q => q.later l, fun f f1 f2 f3 j b τ q => by
    obtain ⟨r, x, y⟩ := h.2 f f1 f2 f3 j b τ q
    exact ⟨r, x, y.later l⟩⟩

end RangeLIS.Short
