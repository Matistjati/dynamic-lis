import RangeLIS.Short.AdvanceKeep

/-!
# Short proof: one name passes one group

**Paper:** `lem:advance`: "For each source `i` alone we follow `ΔF^f_i` …"

`group_step`: `P` are pieces of the change of the row `i` at the cut in the west, `Q` those at the cut in the east (from lem:group-intervals).  The scores and then the weights of the name change in all terms of the group, and `Q` goes into the store of the profile.  The time is `≲ k`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Store (Vec Splits)
open DynLIS.CubeOuter (Price lg)

/-- **The situation of lem:advance**, for the state `s` of the date `u`. -/
structure Moves (n ω κ : ℕ) (s : ASt) (C : Calc) (W : Truth) (u D : ℕ) (X : Parts) (src : ℕ → List PaperText.Below.Pt) : Prop where
  calc_ : C.Ok W D
  dates : C.I.D₀ ≤ u ∧ u ≤ D
  parts : X.Good C W u D ω ω ω ω True src
  size : s.Size C
  first : C.fst 0 = C.i₁ + 1
  range : C.I.e - C.I.d ≤ n
  small : 1 ≤ ω ∧ ω ≤ κ ∧ 6 * s.d + 3 ≤ κ
  some_ : 1 ≤ (C.I.own W u D).length

/-- The change of the row `i` at the cut `f`. -/
def Calc.gap (C : Calc) (u D f : ℕ) (i : ℤ) : ℤ → ℤ := fun z => C.F D f i z - C.F u f i z

/-- The name `i` comes to the date `D` at the cut `f`. -/
def upd (dt : ℕ → ℤ → ℕ) (f : ℕ) (i : ℤ) (D : ℕ) : ℕ → ℤ → ℕ := fun f' j => if f' = f ∧ j = i then D else dt f' j

section
variable {n ω κ : ℕ} {s : ASt} {C : Calc} {W : Truth} {u D : ℕ} {X : Parts} {src : ℕ → List PaperText.Below.Pt}

theorem Moves.evts (m : Moves n ω κ s C W u D X src) {f : ℕ} (hf : 1 ≤ f ∧ f ≤ C.t) : ((C.slab C.I f).own W u D).length ≤ (C.I.own W u D).length := by
  refine List.Sublist.length_le (List.monotone_filter_right _ fun v h => ?_)
  have a : ∀ g ≤ C.t, C.I.a ≤ C.cut g := fun g hg => by
    induction g with
    | zero => exact m.calc_.cuts.2.1.1.ge
    | succ g ih => exact (ih (by omega)).trans (m.calc_.cuts.2.2 g (by omega))
  have b : ∀ g ≤ C.t, C.cut (C.t - g) ≤ C.I.b := fun g hg => by
    induction g with
    | zero => exact m.calc_.cuts.2.1.2.le
    | succ g ih =>
      have := m.calc_.cuts.2.2 (C.t - (g + 1)) (by omega)
      rw [show C.t - (g + 1) + 1 = C.t - g by omega] at this
      exact this.trans (ih (by omega))
  have a := a (f - 1) (by omega)
  have b := b (C.t - f) (by omega)
  rw [show C.t - (C.t - f) = f by omega] at b
  have h : v.InBox (C.cut (f - 1)) (C.cut f) C.I.d C.I.e := of_decide_eq_true h
  refine decide_eq_true (?_ : v.InBox C.I.a C.I.b C.I.d C.I.e)
  unfold PaperText.Below.Ev.InBox at h ⊢
  omega

/-- **A row changes by at most `6 k`.** -/
theorem Moves.vary (m : Moves n ω κ s C W u D X src) {f : ℕ} (hf : f ≤ C.t) {i : ℤ} (h1 : C.fst f ≤ i) (h2 : i ≤ C.i₁) (de : C.I.d ≤ C.I.e) : vary (C.gap u D f i) C.I.d C.I.e ≤ 6 * (C.I.own W u D).length := by
  have p := (LowT.calc_path m.calc_ hf m.dates.1 m.dates.2 le_rfl).masks
  have q := Curve.Pass.rows_vary p (L := [(i, C.I.d, C.I.e)]) (by simp) (by simpa using de) fun q hq j a b => by
    rw [List.mem_singleton.1 hq] at a b ⊢
    exact feas_full.2 ⟨⟨h1, h2⟩, a, b⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at q
  refine le_trans (le_of_eq ?_) (q.trans (by omega))
  rfl
end

/-- **A value changes by at most `3 k`.** -/
theorem gap_abs {n ω κ : ℕ} {s : ASt} {C : Calc} {W : Truth} {u D : ℕ} {X : Parts} {src : ℕ → List PaperText.Below.Pt} (m : Moves n ω κ s C W u D X src) {f : ℕ} (hf : f ≤ C.t) {i : ℤ} (h1 : C.fst f ≤ i) (h2 : i ≤ C.i₁) (z : ℤ) (z1 : C.I.d ≤ z) (z2 : z ≤ C.I.e) :
    |C.gap u D f i z| ≤ ((3 * (C.I.own W u D).length : ℕ) : ℤ) :=
  path_abs (LowT.calc_path m.calc_ hf m.dates.1 m.dates.2 le_rfl) (feas_full.2 ⟨⟨h1, h2⟩, z1, z2⟩)

/-- The clocks of one group. -/
theorem clock_group {n k q v a : ℕ} (hq : q ≤ n + 1) (hv : v ≤ 6 * k) (hk : 1 ≤ k) : a + 4 * (k + 1) + 8 * v ≤ a + 60 * ((n + 1) * k) ∧ a + q * (3 * k) ≤ a + 60 * ((n + 1) * k) := by
  have h1 : k ≤ (n + 1) * k := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : q * (3 * k) ≤ (n + 1) * (3 * k) := Nat.mul_le_mul_right _ hq
  have h3 : (n + 1) * (3 * k) = 3 * ((n + 1) * k) := by ring
  constructor <;> omega

/-- **One name in one group.** -/
theorem group_step : ∃ P : Price, ∀ (n a ω κ : ℕ) (s : ASt) (C : Calc) (W : Truth) (u D : ℕ) (X : Parts) (src : ℕ → List PaperText.Below.Pt) (f : ℕ) (i : ℤ) (A Q : List Piece) (V : Dic Vec) (T : Dic TRec) (dc : ℕ → ℕ) (dt : ℕ → ℤ → ℕ),
    Moves n ω κ s C W u D X src → 1 ≤ f → f ≤ C.t → C.fst (f - 1) ≤ i → i ≤ C.i₁ → Splits (C.gap u D (f - 1) i) C.I.e C.I.d A → Splits (C.gap u D f i) C.I.e C.I.d Q →
    A.length ≤ 13 * κ * (C.I.own W u D).length → Q.length ≤ 13 * κ * (C.I.own W u D).length → dt f i = u →
    GainsAt s a V C dt → Terms n κ a s T C W X.group (fun _ _ => True) dc dt →
    let T₁ := s.marksT (X.group f) f i T
    let T₂ := s.jumpsT (X.group f) f i A T₁.val
    let V' := s.gainT f i Q V
    GainsAt s (a + 60 * ((n + 1) * (C.I.own W u D).length)) V'.val C (upd dt f i D) ∧ Terms n κ (a + 60 * ((n + 1) * (C.I.own W u D).length)) s T₂.val C W X.group (fun _ _ => True) dc (upd dt f i D) ∧ T₁.cost + T₂.cost + V'.cost ≤ 300 * (κ + 1) ^ 5 * (P.unit n κ + 1) * (C.I.own W u D).length := by
  obtain ⟨P₁, h₁⟩ := marks_spec
  obtain ⟨P₂, h₂⟩ := jumps_spec
  obtain ⟨P₃, h₃⟩ := gain_spec
  obtain ⟨P, hP⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => P₁.unit n κ + P₂.unit n κ + P₃.unit n κ := by cheap
  refine ⟨P, fun n cl ω κ s C W u D X src f i A Q V T dc dt m f1 f2 i1 i2 hA hQ lA lQ hdt hV hT => ?_⟩
  have pr := hP n κ
  beta_reduce at pr
  have de : C.I.d ≤ C.I.e := m.calc_.place.1.labels.2.1
  have hG := m.parts.group f f1 f2
  have kk := m.evts ⟨f1, f2⟩
  have k1 := m.some_
  obtain ⟨o1, l, ld⟩ := m.small
  have K := m.size.keys (J := C.slab C.I f) ⟨rfl, rfl⟩ hG f2
  have fi : C.fst f ≤ i := by have := m.calc_.suffix.1 (f - 1) (by omega); rw [show f - 1 + 1 = f by omega] at this; exact this.trans i1
  have va := m.vary (f := f - 1) (by omega) i1 i2 de
  -- the scores
  have a₁ := h₁ n κ cl ω s (X.group f) W (C.slab C.I f) u D f _ _ _ i (C.fst (f - 1)) C.i₁ T (dc f) (dt f) (C.norm dt f) hG K o1 l ld i1 i2 hdt (fun j τ e => hT.2 f f1 f2 (i1.trans i2) j trivial τ e) hT.1
  dsimp only at a₁ ⊢
  generalize s.marksT (X.group f) f i T = T₁ at a₁
  obtain ⟨a1, a2, az, a3⟩ := a₁
  -- the weights
  obtain ⟨r, A', rfl⟩ : ∃ r A', A = r :: A' := by
    cases A with
    | nil => simp only [Splits] at hA; omega
    | cons r A' => exact ⟨r, A', rfl⟩
  set g := C.gap u D (f - 1) i with eg
  set a : Pass.Term → ℤ → ℤ := fun t x => C.F u (f - 1) i x - C.F u (f - 1) i t.X₀ with ea
  have hA' := hA
  obtain ⟨⟨r1, r2, r3⟩, r4, -⟩ := hA'
  have a₂ := h₂ n κ ω s (X.group f) W (C.slab C.I f) u D f _ _ _ i (C.fst (f - 1)) C.i₁ (dc f) (Function.update (dt f) i D) (C.norm dt f) a g hG K o1 l ld i1 i2 (Function.update_self ..) A' _ r C.I.d T₁.val le_rfl hA (fun j τ e => by
    obtain ⟨x, x1, x2⟩ := a1 j τ e
    have bx := ((hG.term j).2.2 τ e).box.1
    refine ⟨x, x1, recOk_values bx.x x2 fun j' _ _ y y0 y1 => ?_⟩
    unfold setW
    split_ifs with q
    · subst q
      have b0 : C.I.d ≤ τ.box.X₀ := bx.x₀
      unfold swept Calc.norm
      rw [r4 _ (le_min (by omega) (by omega)) (min_le_right _ _), r4 _ (le_min (by omega) (by omega)) (min_le_right _ _), hdt]
      simp [ea]
    · rfl) az
  dsimp only at a₂
  generalize s.jumpsT (X.group f) f i (r :: A') T₁.val = T₂ at a₂
  obtain ⟨b1, b2, bz, b3⟩ := a₂
  -- the profile
  have a₃ := h₃ n cl (3 * (C.I.own W u D).length) s V f i (C.gap u D f i) (fun z => C.F u f i z - C.F C.I.D₀ f i z) Q (by rw [m.size.same.2]; exact de) (by rw [m.size.same.2]; exact m.range) (m.size.row m.calc_ f2 fi i2)
    (by have := hV.2 f f2 i fi i2; rw [hdt] at this; rw [m.size.same.2]; exact this) (by rw [m.size.same.2]; exact hQ) hV.1 (by rw [m.size.same.2]; exact gap_abs m f2 fi i2)
  dsimp only at a₃
  rw [m.size.same.2] at a₃
  generalize s.gainT f i Q V = V' at a₃
  obtain ⟨c1, c2, cz, c3⟩ := a₃
  have rg := m.range
  have vb : vary g r.2.1 C.I.e ≤ 6 * (C.I.own W u D).length := (vary_mono (r1 ▸ r2) le_rfl).trans va
  obtain ⟨t1, t2⟩ := clock_group (n := n) (a := cl) (show Q.length ≤ n + 1 by have := splits_few Q _ hQ (by omega); omega) vb k1
  replace t1 : cl + 4 * (((C.slab C.I f).own W u D).length + 1) + 8 * vary g r.2.1 C.I.e ≤ _ := le_trans (by omega) t1
  refine ⟨⟨cz.imp fun _ q => by rw [m.size.same.2]; exact q.later t2, fun f' hf' j j1 j2 => ?_⟩, ⟨bz.imp fun _ q => q.later t1, fun f' f1' f2' f3' j _ τ e => ?_⟩, ?_⟩
  · by_cases q : f' = f ∧ j = i
    · obtain ⟨rfl, rfl⟩ := q
      refine c1.congr fun z _ _ => ?_
      simp only [upd, and_self, if_true, Calc.gap]; ring
    · have := hV.2 f' hf' j j1 j2
      simp only [upd, if_neg q]
      exact c2 _ _ (m.size.row m.calc_ hf' j1 j2) (fun w => q (m.size.row_inj m.calc_ hf' j1 j2 f2 fi i2 w)) this
  · by_cases q : f' = f
    · subst q
      obtain ⟨x, x1, x2⟩ := b1 j τ e
      have bx := ((hG.term j).2.2 τ e).box.1
      have x3 : RecOk n κ (cl + 4 * (((C.slab C.I f').own W u D).length + 1) + 8 * vary g r.2.1 C.I.e) W (C.slab C.I f') (C.fst (f' - 1)) C.i₁ (dc f') (upd dt f' i D f') (setW (C.norm dt f') i (swept g C.I.e a)) τ x := recOk_congr x2 rfl (fun j _ _ => by
        by_cases w : j = i
        · subst w; simp [upd]
        · simp [upd, w]) fun _ _ _ => rfl
      refine ⟨x, x1, (recOk_values bx.x x3 fun j' _ _ y y0 y1 => ?_).later t1⟩
      have y2 : y ≤ C.I.e := y1.trans bx.x₁
      unfold setW Calc.norm
      by_cases w : j' = i
      · subst w
        simp only [upd, and_self, if_true, swept, min_eq_left y2, min_eq_left (y0.trans y2), ea, eg, Calc.gap]; ring
      · simp [upd, w]
    · obtain ⟨x, x1, x2⟩ := hT.2 f' f1' f2' f3' j trivial τ e
      have hG' := m.parts.group f' f1' f2'
      have c' := (box_corner (J := C.slab C.I f') ⟨rfl, rfl⟩ hG' e).1
      have sm := m.size.term (J := C.slab C.I f') ⟨rfl, rfl⟩ hG' f2' e
      have ne : ∀ j' τ', ((X.group f).term j').val = some τ' → s.termKey f' τ.box ≠ s.termKey f τ'.box := fun j' τ' e' => m.size.apart q c' (box_corner (J := C.slab C.I f) ⟨rfl, rfl⟩ hG e').1
      refine ⟨x, ?_, (recOk_congr x2 rfl (fun j _ _ => by simp [upd, q]) fun j _ _ => by unfold Calc.norm; simp [upd, q]).later (Nat.le_add_right _ _)⟩
      unfold ASt.Has at x1 ⊢
      rw [b2 _ sm ne, a2 _ sm ne]; exact x1
  · -- the time
    clear t1 t2
    rw [List.length_cons] at lA
    have u3 : P₃.unit n 0 ≤ P₃.unit n κ := by unfold Price.unit; exact Nat.mul_le_mul_left _ (by omega)
    set k := (C.I.own W u D).length
    set p := P.unit n κ
    set y := κ + 1 with ey
    have y5 : y ^ 5 = y ^ 3 * y * y := by ring
    have y4 : y ^ 4 ≤ y ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have t1 : T₁.cost ≤ 40 * y ^ 5 * (p + 1) * k := by
      calc _ ≤ 20 * y ^ 4 * (P₁.unit n κ + 1) * (((C.slab C.I f).own W u D).length + 1) := a3
        _ ≤ 20 * y ^ 5 * (p + 1) * (2 * k) := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ y4) (by omega)) (by omega)
        _ = _ := by ring
    have w1 : A'.length + vary g r.2.1 C.I.e + 1 ≤ 19 * y * k := by
      have : 19 * y * k = 13 * κ * k + 6 * κ * k + 19 * k := by rw [ey]; ring
      omega
    have t2 : T₂.cost ≤ 152 * y ^ 5 * (p + 1) * k := by
      calc _ ≤ 8 * y ^ 3 * (P₂.unit n κ + 1) * (A'.length + vary g r.2.1 C.I.e + 1) := b3
        _ ≤ 8 * y ^ 3 * (p + 1) * (19 * y * k) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) w1
        _ = 152 * y ^ 4 * (p + 1) * k := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ y4))
    have w2 : Q.length + 1 ≤ 14 * y * k := by
      have : 14 * y * k = 13 * κ * k + κ * k + 14 * k := by rw [ey]; ring
      omega
    have t3 : V'.cost ≤ 28 * y ^ 5 * (p + 1) * k := by
      have y1 : y ^ 2 ≤ y ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      calc _ ≤ (P₃.unit n 0 + 4 * s.d + 4) * (Q.length + 1) := c3
        _ ≤ (2 * y * (p + 1)) * (14 * y * k) := Nat.mul_le_mul (by nlinarith) w2
        _ = 28 * y ^ 2 * (p + 1) * k := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ y1))
    calc _ ≤ 40 * y ^ 5 * (p + 1) * k + 152 * y ^ 5 * (p + 1) * k + 28 * y ^ 5 * (p + 1) * k := Nat.add_le_add (Nat.add_le_add t1 t2) t3
      _ = 220 * y ^ 5 * (p + 1) * k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

end RangeLIS.Short
