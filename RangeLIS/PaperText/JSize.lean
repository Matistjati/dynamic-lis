import RangeLIS.PaperText.JMeet
import RangeLIS.PaperText.JCellSpec
import RangeLIS.BelowHalf.SizeSel

/-!
# The size of the numbers in one live maximum of the text

As `SizeLive.lean` for the library: **`changeT_size`**: one change raises the bounds of the three stores by at most 5, for any readers, any scores, any patch and any change, also a wrong one.  So after `k` changes every stored number is at most
`C₀ + 10 k` (`ReachT.stored`).  `cellT_size`, `CellT.weightT_size`, `CellT.matrixT_size`: the same for one input.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Dual

variable {B : Base} {C₀ O V : ℤ} {R : LiveT} {E : Event} {M M' : ℤ → ℤ → Steps ℤ}

/-- All three stores: sums of tags at most `O`, values at most `V`. -/
structure LiveT.Fits (O V : ℤ) (R : LiveT) : Prop where
  g : R.g.Fits O V
  e : R.e.Fits O V
  u : R.u.Fits O V

theorem LiveT.Fits.mono {O' V' : ℤ} (h : R.Fits O V) (h1 : O ≤ O') (h2 : V ≤ V') : R.Fits O' V' := ⟨h.g.mono h1 h2, h.e.mono h1 h2, h.u.mono h1 h2⟩

theorem startT_size (B : Base) (hO : 0 ≤ O) : (liveStartT B).val.Fits O V := ⟨Vec.start_size _ _ hO, Vec.start_size _ _ hO, Vec.start_size _ _ hO⟩

/-! ### The witness -/

/-- The column that is found is between the first column and the greater one of it and `w`, or it is the last one of a part. -/
theorem lowestT_size (f : ℤ → Steps ℤ) (c₁ c₂ c₃ c₄ : ℤ) {t w : ℤ} (hw : |w| ≤ V) (ht : t - 1 ≤ V) : ∀ (d : ℕ) (a : ℤ), -V ≤ a → ∀ p, (lowestT f c₁ c₂ c₃ c₄ t w d a).val = some p → |p.2| ≤ V
  | 0, _, _, p, h => by simp [lowestT] at h
  | d + 1, a, ha, p, h => by
    rw [abs_le] at hw
    by_cases hat : t ≤ a
    · simp [lowestT, hat] at h
    · have hc := (cutT_spec (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄) (not_le.1 hat)).1
      have ih := lowestT_size f c₁ c₂ c₃ c₄ (abs_le.2 hw) ht d (nextCutT c₁ c₂ c₃ c₄ t a) (by omega)
      simp only [lowestT, ite_eq_right hat, val_bind, val_pure] at h
      have mine : |max a (min w (nextCutT c₁ c₂ c₃ c₄ t a - 1))| ≤ V := by rw [abs_le]; omega
      rcases o : (lowestT f c₁ c₂ c₃ c₄ t w d (nextCutT c₁ c₂ c₃ c₄ t a)).val with _ | q
      · rw [o] at h
        obtain rfl := Option.some.inj h
        exact mine
      · rw [o] at h
        simp only at h
        split_ifs at h
        · obtain rfl := Option.some.inj h; exact mine
        · obtain rfl := Option.some.inj h; exact ih q o

theorem newContactT_size (hB : B.Small C₀) (hV : C₀ ≤ V) (g u : ℤ → Steps ℤ) (J : ℤ × ℤ) (s : ℤ) (hu : |(u s).val| ≤ V) :
    |(newContactT B M g u E J s).val.1| ≤ V + 1 ∧ |(newContactT B M g u E J s).val.2 - 1| ≤ V + 1 := by
  simp only [newContactT, val_bind]
  refine span_size hB hV g s ?_
  have h1 := hB.adm s
  have h2 := abs_le.1 hB.x1
  have key := lowestT_size (V := V) (gapAt M g s) J.1 (J.2 + 1) (E.rows s).val.1 (E.rows s).val.2 (t := B.x1 + 1) hu (by omega) 5 (B.adm s).val (by omega)
  rcases o : (lowestT (gapAt M g s) J.1 (J.2 + 1) (E.rows s).val.1 (E.rows s).val.2 (B.x1 + 1) (u s).val 5 (B.adm s).val).val with _ | p
  · exact hu
  · exact key p o

theorem writeT_size {w : ℤ → Steps ℤ} {φ : ℕ → ℤ → Steps ℤ} (hC : B.u.Small C₀) (hV : C₀ + O ≤ V) (hw : ∀ s, |(w s).val| ≤ V) : ∀ (ks : List ℕ) (u : Vec), u.Fits O V →
    (writeT B w φ ks u).val.Fits O V
  | [], _, h => h
  | k :: ks, u, h => by
    simp only [writeT, val_bind, val_ite]
    split_ifs
    · exact writeT_size hC hV hw ks _ (Vec.set_size hC hV h _ _ (hw _))
    · exact writeT_size hC hV hw ks _ h

/-! ### One change -/

/-- The slack gets at most four times one more or one less. -/
theorem slackT_size (hB : B.Small C₀) {v : Vec} (hV : C₀ + O ≤ V) (h : v.Fits O V) (J : ℤ × ℤ) (l l' : ℤ → Steps (ℤ × ℤ)) {τ : ℤ} (hc : |τ| ≤ 1) :
    (slackT B v E J l l' τ).val.Fits (O + 4) (V + 4) := by
  have hc' : |-τ| ≤ 1 := by rwa [abs_neg]
  simp only [slackT, val_ite, val_bind]
  split_ifs
  · have h1 := Vec.add_one hB.z hV h (meets B l E B.x0 (J.1 - 1)).val.1 (meets B l E B.x0 (J.1 - 1)).val.2 hc'
    have h2 := Vec.add_one hB.z (by omega) h1 (meets B l E (J.2 + 1) B.x1).val.1 (meets B l E (J.2 + 1) B.x1).val.2 hc'
    have h3 := Vec.add_one hB.z (by omega) h2 (below B l' E J.1 J.2).val.1 (below B l' E J.1 J.2).val.2 hc
    exact (Vec.add_one hB.z (by omega) h3 _ _ hc).mono (by omega) (by omega)
  · exact (Vec.add_one hB.z hV h _ _ hc').mono (by omega) (by omega)

/-- **One change**, whatever it is and whatever the readers return. -/
theorem changeT_size (hB : B.Small C₀) (hV : C₀ + O ≤ V) (h : R.Fits O V) : (changeT B M M' R E).val.1.Fits (O + 5) (V + 5) := by
  have O0 := h.g.pos
  have hc : |(if E.up then 1 else -1 : ℤ)| ≤ 1 := by split_ifs <;> simp
  have hc' : |(-(if E.up then 1 else -1) : ℤ)| ≤ 1 := by rwa [abs_neg]
  simp only [changeT, val_bind, val_pure]
  generalize (if E.up then 1 else -1 : ℤ) = c at hc hc' ⊢
  generalize (intervalT B M R E).val = J
  refine ⟨(Vec.add_one hB.G hV h.g J.1 J.2 hc).mono (by omega) (by omega), ?_, ?_⟩
  · have hz := slackT_size (E := E) hB hV h.e J (if E.up then contactT B M R else newContactT B M' ((R.g.add B.G J.1 J.2 c).val.get B.G) (R.u.get B.u) E J)
      (if E.up then newContactT B M' ((R.g.add B.G J.1 J.2 c).val.get B.G) (R.u.get B.u) E J else contactT B M R) hc
    revert hz
    generalize (slackT B R.e E J _ _ c).val = e
    intro hz
    unfold slackWT
    cases E.wt with
    | none => exact hz.mono (by omega) (by omega)
    | some w => exact (Vec.add_one hB.z (by omega) hz _ _ hc').mono (by omega) (by omega)
  · refine (writeT_size (V := V + 1) hB.u (by omega) (fun s => ?_) _ R.u (h.u.mono le_rfl (by omega))).mono (by omega) (by omega)
    have hw := Vec.get_size hB.u hV h.u s
    have f := newContactT_size (M := M') (E := E) hB (by omega : C₀ ≤ V) ((R.g.add B.G J.1 J.2 c).val.get B.G) (R.u.get B.u) J s hw
    simp only [nearestT, val_bind, val_pure]
    simp only [abs_le] at hw f ⊢; omega

/-! ### Many changes -/

/-- What can be reached by `k` changes, right or wrong, with any readers of the scores. -/
inductive ReachT (B : Base) : ℕ → LiveT → Prop
  | start : ReachT B 0 (liveStartT B).val
  | change {k : ℕ} {R : LiveT} (M M' : ℤ → ℤ → Steps ℤ) (E : Event) (h : ReachT B k R) : ReachT B (k + 1) (changeT B M M' R E).val.1

theorem ReachT.size (hB : B.Small C₀) {k : ℕ} (h : ReachT B k R) : R.Fits (5 * k) (C₀ + 5 * k) := by
  induction h with
  | start => exact startT_size B (by simp)
  | change M M' E h ih => exact (changeT_size hB le_rfl ih).mono (by push_cast; omega) (by push_cast; omega)

/-- **All stored numbers after `k` changes**: tags, values, minima; maxima, slack, witnesses. -/
theorem ReachT.stored (hB : B.Small C₀) {k : ℕ} (h : ReachT B k R) : ∀ x ∈ R.g.t.nums ++ R.e.t.nums ++ R.u.t.nums, |x| ≤ C₀ + 10 * k := by
  have s := h.size hB
  have c0 := hB.pos
  intro x hx
  simp only [List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · have := s.g.stored (by omega) x hx; omega
  · have := s.e.stored (by omega) x hx; omega
  · have := s.u.stored (by omega) x hx; omega

/-- **The maximum that is read.** -/
theorem readT_size (hB : B.Small C₀) {k : ℕ} (h : ReachT B k R) (z : ℤ) : |(readT B M R z).val.1| ≤ C₀ + 5 * k := by
  simp only [readT, val_bind, val_pure]
  exact Vec.get_size hB.G le_rfl (h.size hB).g z

/-! ### One input -/

section Cells

open RangeLIS.BelowHalf.Sel RangeLIS.BelowHalf.Piece

variable {X : Ctx} {W M₀ Y c₀ : ℤ} {C : CellT} {k : ℕ}

/-- The three stores after `k` changes, if the initial functions are at most `C₀`. -/
def CellT.After (C₀ c₀ : ℤ) (k : ℕ) (C : CellT) : Prop := |C.s.c| ≤ c₀ ∧ C.R.Fits (5 * k) (C₀ + 5 * k)

theorem CellT.After.mono (h : C.After C₀ c₀ k) {k' : ℕ} (hk : k ≤ k') : C.After C₀ c₀ k' := ⟨h.1, h.2.mono (by omega) (by omega)⟩

/-- **All numbers of one input.** -/
theorem CellT.After.stored (h : C.After C₀ c₀ k) (h0 : 0 ≤ C₀) : ∀ x ∈ C.R.g.t.nums ++ C.R.e.t.nums ++ C.R.u.t.nums, |x| ≤ C₀ + 10 * k := by
  obtain ⟨-, s⟩ := h
  intro x hx
  simp only [List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · have := s.g.stored (by omega) x hx; omega
  · have := s.e.stored (by omega) x hx; omega
  · have := s.u.stored (by omega) x hx; omega

theorem cellT_size {i c : ℤ} (hc : |c| ≤ c₀) : ∀ C, (cellStartT X i c).val = some C → C.After C₀ c₀ 0 := by
  intro C hC
  simp only [cellStartT, val_bind] at hC
  cases ho : (Seed.make X.S X.B i c).val with
  | none => rw [ho] at hC; simp at hC
  | some s =>
    rw [ho] at hC
    simp only [val_bind, val_pure, Option.some.injEq] at hC
    subst hC
    have e : s.c = c := by
      simp only [Seed.make, val_bind, val_pure] at ho
      split_ifs at ho
      · obtain rfl := Option.some.inj ho; rfl
    exact ⟨by rw [e]; exact hc, startT_size _ (by simp)⟩

theorem CellT.weightT_size (h : X.S.Small W M₀ Y) (hx : |X.B.x1| ≤ Y) (hC : C.After (Seed.bound W M₀ Y c₀) c₀ k) (m : ℤ → ℤ → Steps ℤ) (up : Bool) (v w : ℤ) :
    (C.weightT X m up v w).val.1.After (Seed.bound W M₀ Y c₀) c₀ (k + 1) := by
  refine ⟨hC.1, ?_⟩
  simp only [CellT.weightT, val_bind, val_pure]
  exact (changeT_size (base_small h hx hC.1 C.x0) le_rfl hC.2).mono (by push_cast; omega) (by push_cast; omega)

theorem CellT.matrixT_size (h : X.S.Small W M₀ Y) (hx : |X.B.x1| ≤ Y) (hC : C.After (Seed.bound W M₀ Y c₀) c₀ k) (m m' : ℤ → ℤ → Steps ℤ) (up : Bool) (D : Mask) :
    (C.matrixT X m m' up D).val.1.After (Seed.bound W M₀ Y c₀) c₀ (k + 1) := by
  refine ⟨hC.1, ?_⟩
  simp only [CellT.matrixT, val_bind, val_pure]
  exact (changeT_size (base_small h hx hC.1 C.x0) le_rfl hC.2).mono (by push_cast; omega) (by push_cast; omega)

/-- **The maximum that is read for one input.** -/
theorem CellT.askT_size (h : X.S.Small W M₀ Y) (hx : |X.B.x1| ≤ Y) (hC : C.After (Seed.bound W M₀ Y c₀) c₀ k) (m : ℤ → ℤ → Steps ℤ) (x : ℤ) :
    |(C.askT X m x).val.1| ≤ Seed.bound W M₀ Y c₀ + 5 * k := by
  simp only [CellT.askT, readT, val_bind, val_pure]
  exact Vec.get_size (base_small h hx hC.1 C.x0).G le_rfl hC.2.g x

end Cells

end RangeLIS.PaperText.Below
