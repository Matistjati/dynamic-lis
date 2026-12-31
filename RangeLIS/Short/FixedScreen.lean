import RangeLIS.Short.FixedMany

/-!
# lem:fixed, part 17: many points, the comparison by thm:calc

**Paper:** `lem:fixed`, "Many points": "By Theorem calc there is a helper with `C ≲ t k + Σ C_f` flags and the price `P ≲ t (k + C) + Σ P_f`."

**`many_desk`**: at the date of the birth the desk is right.  **`many_screen`**: the field `screen` of `BodyOk` for the body `many`, from the claims `FC` of the two makers of the parts.  `thm_calc` is used as a statement.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L pow_mono six_le)
open RangeLIS.BelowHalf.Meet (Mat Shape Rising)

variable {leg : Bool} {W : Truth} {E : Env} {h : ℕ} {r : Life} {C : CalcData} {Zs : List (List PaperText.Below.Pt)} {k ω K : ℕ} {T G : SMaker}

theorem FC.wide {ω' : ℕ} {A : SMaker} {P : Truth → Life → Prop} (h : FC E ω K leg A P) (hω : ω ≤ ω') : FC E ω' K leg A P := by
  classical
  refine ⟨h.birth, h.run, fun W r hr p k hk => ?_⟩
  refine (h.side W r hr p k hk).mono hω (by split_ifs <;> omega) (Nat.mul_le_mul_right _ ?_) (Nat.mul_le_mul_right _ ?_)
  · split_ifs <;> omega
  · split_ifs <;> omega

/-- The sources and the parts are few. -/
theorem small_nums {W : Truth} {r : Life} {n h : ℕ} (hr : r.Right W) (z : Sizes r.G.N.g h n r.G.N.S) : r.G.src.length ≤ r.G.N.S ∧ r.G.N.g ≤ r.G.N.S ∧ r.G.N.S ≤ n := by
  have g16 := z.g16
  refine ⟨le_trans (Nat.le_mul_of_pos_left _ (by omega)) hr.few, ?_, (Nat.le_self_pow (by norm_num) _).trans z.root⟩
  refine le_trans ?_ z.bins
  rw [pow_two, ← Nat.mul_assoc]
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Curve.Sample.bins_pos n) (by omega))

/-- The names are few. -/
theorem names_few (hG : Right leg W r.G) (hr : r.Right W) (z : Sizes r.G.N.g h W.n r.G.N.S) : r₁Of leg r.G - r₀Of leg r.G ≤ W.n := by
  cases leg with
  | false => have := hG.place.labels; change r.G.I.e - r.G.I.d ≤ _; omega
  | true =>
    have := small_nums hr z
    change r.G.i₀ + r.G.src.length - 1 - r.G.i₀ ≤ _
    omega

theorem no_start (hr : r.Right W) (o : Once r) : ¬ r.fin 0 := fun q => by
  have p := fin_pos hr o (Nat.zero_le _) q
  have c := (hr.dates 0).1
  have e : r.events 0 = 0 := by simp [Life.events]
  rw [events_own hr (Nat.zero_le _)] at e
  omega

/-- **The live maxima of all groups**, answers and price. -/
theorem cold_all (a : ℕ) : ∃ a', a < a' ∧ ∀ {b n Hh h K : ℕ} {leg : Bool} {W : Truth} {r : Life} {C : CalcData} {Zs : List (List PaperText.Below.Pt)} {T G : SMaker}, Setup leg W ⟨b, n, Hh⟩ h r C Zs →
    FC ⟨b, n, Hh⟩ (L n ^ a) K false T (Lv h false) → 1 ≤ K → ∀ f < C.t,
    (∃ I, (coldAt T leg W r C f).val.Good r.G.I.d r.G.I.e r.G.I.d r.G.I.e (C.fst f) C.i₁ (cutOf leg W r.G r.G.I.D₀ (C.cut f)) (transAt W (C.slab r.G.I (f + 1)) r.G.I.D₀) I (L n ^ a')) ∧
      (coldAt T leg W r C f).cost ≤ L n ^ a' * ((ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀).length + 1) := by
  classical
  obtain ⟨a₁, h₁⟩ := scene_ok
  obtain ⟨a₂, h₂⟩ := cold_one (a₁ + a)
  refine ⟨a₁ + a + 2 * a₂ + 1, by omega, fun {b n Hh h K leg W r C Zs T G} H hT hK f f2 => ?_⟩
  have hW := H.ok.truth
  have sz : W.n = n := H.ok.size
  have F := calc_facts hW H.right H.cut
  have ok := F.ok r.G.I.D₀ le_rfl H.right.place.birth
  have six := six_le n
  obtain ⟨-, rd, -⟩ := h₁ r.G.I.D₀ hW H.right
  rw [sz] at rd
  have cutIn : ∀ f ≤ C.t, r.G.I.a ≤ C.cut f ∧ C.cut f ≤ r.G.I.b := fun f hf => H.cut.cuts.inside hf
  have pl := H.right.place
  have de := pl.labels.2.1
  have old := (part_side H (Nat.zero_le _) (no_start H.ok.right H.lv.1) (l := false) hT (L_one n a) hK (fun h => by cases h) f2).old
  have nf := names_few H.right H.ok.right (h := Hh) (by rw [sz]; exact H.ok.nums.2)
  have names : C.i₁ - C.fst f ≤ W.n := by
    by_cases f3 : C.fst f ≤ C.i₁
    · have rl := F.has f f2.le (C.fst f) le_rfl f3
      have rh := F.has f f2.le C.i₁ f3 le_rfl
      omega
    · omega
  have fits := grp_fits H (l := false) (fun h => by cases h) f2
  have zz := pts_le (G := partG W r C false f) hW fits.place r.G.I.D₀
  have o : (partG W r C false f).I = C.slab r.G.I (f + 1) := by rw [partG_eq]
  rw [o] at zz
  have up : ∀ x ≤ a₁ + a, L n ^ x ≤ L n ^ (a₁ + a) := fun x hx => pow_mono n hx
  have fine := pts_fine (I := C.slab r.G.I (f + 1)) (u := r.G.I.D₀) hW
  have seed : r.G.sd.n = n := by rw [H.right.seed]; exact sz
  obtain ⟨⟨I, g⟩, c⟩ := h₂ n (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀) (Om W.n) (C.cut f) (C.cut (f + 1)) r.G.I.d r.G.I.e (C.fst f) C.i₁ (cutOf leg W r.G r.G.I.D₀ (C.cut f)) ((baseOf leg W r.G).read (C.cut f)) (T.side (T.birth (partG W r C false f)).val).old
    (by have := (Om_big W.n).2; omega) fine.1 fine.2 (fun c hc => by
      have q := Clock.mem_pts.1 hc
      unfold Place.pop Place.file at q
      simp only [Finset.mem_filter] at q
      have q := q.2; dsimp only [CalcData.slab] at q; omega) (H.cut.cuts.2.2 f f2) de (by have := pl.labels; omega) (by rw [← sz]; omega) (by rw [← sz]; exact zz)
    ⟨by have := ok.rise r.G.I.D₀ le_rfl le_rfl f f2.le; rw [F.prof _ f f2.le] at this; exact this, fun i x h1 h2 h3 h4 => by have := ok.grow r.G.I.D₀ le_rfl le_rfl f f2.le i x h1 h2 h3 h4; rw [F.prof _ f f2.le] at this; exact this⟩
    (fun i z q => by
      have q1 := feas_full.1 q
      obtain ⟨n1, n2⟩ := F.has f f2.le i q1.1.1 q1.1.2
      have c := cutIn f f2.le
      obtain ⟨v, p⟩ := rd (C.cut f) i z c.1 c.2 (feas_full.2 ⟨n1, q1.2⟩) n2
      exact ⟨v, p.trans (up _ (by omega))⟩)
    (fun i z q => by
      have w : (shapeOf false (partG W r C false f)).Feas i z := by rw [partG_eq]; exact q
      obtain ⟨v, p⟩ := old i z w
      refine ⟨v.trans ?_, p.trans (up _ (by omega))⟩
      rw [partG_eq]; rfl)
  have up' : L n ^ a₂ ≤ L n ^ (a₁ + a + 2 * a₂ + 1) := pow_mono n (by omega)
  unfold coldAt
  rw [seed]
  exact ⟨⟨I, g.mono up'⟩, c.trans (Nat.mul_le_mul_right _ up')⟩

theorem many_desk (a : ℕ) : ∃ a', a < a' ∧ ∀ {b n Hh h K : ℕ} {leg : Bool} {W : Truth} {r : Life} {C : CalcData} {Zs : List (List PaperText.Below.Pt)} {k : ℕ} {T G : SMaker}, Setup leg W ⟨b, n, Hh⟩ h r C Zs → k ≤ r.cs.length →
    FC ⟨b, n, Hh⟩ (L n ^ a) K false T (Lv h false) → 1 ≤ K →
    ((manySt T G leg W r C k).desk (baseOf leg W r.G)).Good (calcFor leg W r.G C) W r.G.I.D₀ (L n ^ a') ((manySt T G leg W r C k).parts leg (baseOf leg W r.G)).group := by
  classical
  obtain ⟨a₁, h₁⟩ := scene_ok
  obtain ⟨a₂, a₂', h₂⟩ := cold_all a
  refine ⟨a₁ + a + 2 * a₂ + 1, by omega, fun {b n Hh h K leg W r C Zs k T G} H hk hT hK => ?_⟩
  have hW := H.ok.truth
  have sz : W.n = n := H.ok.size
  have F := calc_facts hW H.right H.cut
  have ok := F.ok r.G.I.D₀ le_rfl H.right.place.birth
  have six := six_le n
  obtain ⟨-, rd, -⟩ := h₁ r.G.I.D₀ hW H.right
  rw [sz] at rd
  have cutIn : ∀ f ≤ C.t, r.G.I.a ≤ C.cut f ∧ C.cut f ≤ r.G.I.b := fun f hf => H.cut.cuts.inside hf
  refine ⟨fun f hf => ?_, fun f f1 f2 f3 j τ e => ?_⟩
  · intro i z q
    have q1 := feas_full.1 q
    obtain ⟨n1, n2⟩ := F.has f hf i q1.1.1 q1.1.2
    have c := cutIn f hf
    obtain ⟨v, p⟩ := rd (C.cut f) i z c.1 c.2 (feas_full.2 ⟨n1, q1.2⟩) n2
    refine ⟨?_, p.trans (pow_mono _ (by omega))⟩
    rw [F.prof r.G.I.D₀ f hf]; exact v
  · obtain ⟨f, rfl⟩ : ∃ j, f = j + 1 := ⟨f - 1, by omega⟩
    have f2 : f < C.t := f2
    have view : ((manySt T G leg W r C k).parts leg (baseOf leg W r.G)).group (f + 1) = (grpAt T G leg W r C k f).view r.G.I := many_view (T := T) (G := G) r.G.I f2
    rw [view] at e
    have e' : (if j = 0 then some (⟨⟨r.G.I.d, r.G.I.e, r.G.I.d, r.G.I.e⟩, true, .ord (grpAt T G leg W r C k f).t.side, [], 1, (grpAt T G leg W r C k f).m⟩ : TermView) else none) = some τ := e
    split_ifs at e' with j0
    obtain rfl := Option.some.inj e'
    change ∃ I, (((manySt T G leg W r C k).desk (baseOf leg W r.G)).live (f + 1) j).Good _ _ _ _ _ _ _ _ I _
    have lv : ((manySt T G leg W r C k).desk (baseOf leg W r.G)).live (f + 1) j = (coldAt T leg W r C f).val := by
      unfold MSt.desk manySt
      dsimp only
      rw [Nat.add_sub_cancel, List.getElem?_toArray, List.getElem?_map, List.getElem?_range f2]; rfl
    rw [lv]
    obtain ⟨⟨I, g⟩, -⟩ := h₂ (G := G) H hT hK f f2
    refine ⟨I, ?_⟩
    change (coldAt T leg W r C f).val.Good _ _ _ _ (C.fst (f + 1 - 1)) _ ((calcFor leg W r.G C).F r.G.I.D₀ (f + 1 - 1)) _ _ _
    rw [Nat.add_sub_cancel, F.prof _ f f2.le]
    exact g.mono (pow_mono n (by omega))

/-- **The comparison of the body `many`.** -/
theorem many_screen (b a : ℕ) : ∃ κ, a ≤ κ ∧ ∀ {n Hh h K : ℕ} {leg : Bool} {W : Truth} {r : Life} {C : CalcData} {Zs : List (List PaperText.Below.Pt)} {k : ℕ} {T G : SMaker}, Setup leg W ⟨b, n, Hh⟩ h r C Zs → k ≤ r.cs.length → ¬ r.fin k → 1 ≤ n →
    FC ⟨b, n, Hh⟩ (L n ^ a) K false T (Lv h false) → FC ⟨b, n, Hh⟩ (L n ^ a) K true G (Lv h true) → 1 ≤ K →
    let e := (r.G.I.own W r.G.I.D₀ (r.date k)).length
    let K' := K * L n ^ κ
    ((many solvers leg T G).screen (baseOf leg W r.G) (manySt T G leg W r C k) (logAt W r k) e).Good (shapeOf leg r.G) (fun i z => matOf leg W r.G (r.date k) i z - matOf leg W r.G r.G.I.D₀ i z) K' (K' * r.G.N.g * e) (K' * K' * r.G.N.g ^ 2 * e) := by
  obtain ⟨a₁, up, h₁⟩ := many_desk a
  obtain ⟨a₂, h₂⟩ := thm_calc b a₁
  obtain ⟨κ, h₃⟩ := calc_fits a₂
  refine ⟨κ + a, by omega, fun {n Hh h K leg W r C Zs k T G} H hk nf n1 hT hG hK => ?_⟩
  have hW := H.ok.truth
  have sz : W.n = n := H.ok.size
  have six := six_le n
  have R := H.ok.right
  have dt := R.dates k
  have now := dt.1.2.trans R.span.2
  have F := calc_facts hW H.right H.cut
  have g16 := H.g16
  have big := sizes_big H.ok.nums.2 n1
  have sizes := H.ok.nums.2
  have two : 2 ≤ L n ^ a₁ := (show 2 ≤ L n ^ 1 by rw [pow_one]; omega).trans (pow_mono n (by omega))
  have seed : r.G.sd.n = n := by rw [H.right.seed]; exact sz
  have gS : r.G.N.g ≤ n := (small_nums R sizes).2.1.trans (small_nums R sizes).2.2
  have nfew := names_few H.right R (h := Hh) (by rw [sz]; exact sizes)
  have at_ : At b n (L n ^ a₁) K (K * r.G.N.g) (K * K * r.G.N.g ^ 2) (calcFor leg W r.G C) W ((manySt T G leg W r C k).desk (baseOf leg W r.G)) ((manySt T G leg W r C k).parts leg (baseOf leg W r.G)) r.G.I.D₀ (r.date k) (srcAt leg W r C) := by
    refine ⟨⟨hW, sz, big⟩, F.ok _ dt.1.1 now, ⟨le_rfl, dt.1.1⟩, ⟨H.cut.few.trans gS, ?_, hK⟩, h₁ H hk hT hK, ?_⟩
    · have ra := F.has C.t le_rfl (C.fst C.t) le_rfl (F.ok _ le_rfl H.right.place.birth).suffix.2.2
      have la := F.has C.t le_rfl C.i₁ (F.ok _ le_rfl H.right.place.birth).suffix.2.2 le_rfl
      change C.i₁ - C.fst C.t ≤ _
      omega
    · exact many_parts H hk nf (hT.wide (pow_mono n up.le)) (hG.wide (pow_mono n up.le)) two hK
  have t := h₂ _ _ _ _ _ _ _ _ _ _ _ _ at_
  obtain ⟨x1, x2, x3⟩ := h₃ n r.G.N.g C.t K (r.G.I.own W r.G.I.D₀ (r.date k)).length hK (by omega) (by have := H.cut.few; omega)
  have m : K * L n ^ κ ≤ K * L n ^ (κ + a) := Nat.mul_le_mul_left _ (pow_mono n (by omega))
  intro e K'
  have t' := Curve.Little.good_mono t (fun i z _ => (show matOf leg W r.G (r.date k) i z - matOf leg W r.G r.G.I.D₀ i z = (calcFor leg W r.G C).F (r.date k) C.t i z - (calcFor leg W r.G C).F r.G.I.D₀ C.t i z by rw [F.last, F.last])) (x1.trans m) (x2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ m))) (x3.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul m m))))
  rw [show (calcFor leg W r.G C).shape (calcFor leg W r.G C).I (calcFor leg W r.G C).t = _ from F.shape] at t'
  have sc : (many solvers leg T G).screen (baseOf leg W r.G) (manySt T G leg W r C k) (logAt W r k) e = calcScreen n C r.G.I.d r.G.I.e ((manySt T G leg W r C k).desk (baseOf leg W r.G)) ((manySt T G leg W r C k).parts leg (baseOf leg W r.G)) e := by
    rw [← seed]; rfl
  rw [sc]
  exact t'

end RangeLIS.Short.Fixed
