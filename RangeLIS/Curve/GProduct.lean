import RangeLIS.Curve.GPaths

/-!
# One group: the product of the frozen inputs and the raw group

**Paper:** `lem:group-points`.

`product_value`: its values and its least paths; `iced_masks`: its change is a sum of `c` masks.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.Curve.High (mx First mx_congr mx_mem le_mx mx_le zipL_spec)
open RangeLIS.Curve.Pass (Probe Hit Desk Row)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {σ τ : Type} {R : Row} {n k r q miss κ B j m c φ ρ P₀ P₁ : ℕ} {K : Kit σ τ} {Φ₀ Φ : Family} {G₀ G : Stand σ τ} {f : Factor} {Note : Bool → ℤ → ℤ → Notes ℕ → Prop}

/-! ### The factors -/

theorem shape_factor {S : Shape} (hS : S.Good) {M : Bool → Mat} (h : ∀ d, Rising S (M d)) : (⟨S.Feas, M⟩ : Factor).Good where
  crossed a b c d ab cd h1 h2 x y x1 x2 y1 y2 := by
    have r : S.Row x := ⟨h1.1.1.trans x1, x2.trans_lt h2.1.2⟩
    exact ⟨r, (hS.mono x b r h2.1 x2).trans (h2.2.1.trans y1), y2.trans_lt h1.2.2⟩
  rises d a b c e ab ce h1 h2 := h d a b c e h1.1 ab h2 ce h1.2.2
  bounded := by
    refine ⟨|S.lo| + |S.hi| + |S.adm S.lo| + |S.stop|, fun x y h => ?_⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have a := hS.mono S.lo x ⟨le_rfl, h1.trans_lt h2⟩ ⟨h1, h2⟩ h1
    have b1 := neg_abs_le S.lo
    have b2 := le_abs_self S.hi
    have b3 := neg_abs_le (S.adm S.lo)
    have b4 := le_abs_self S.stop
    have p1 := abs_nonneg S.lo
    have p2 := abs_nonneg S.hi
    have p3 := abs_nonneg (S.adm S.lo)
    have p4 := abs_nonneg S.stop
    exact ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩

/-- The domain of the profiles at a cut. -/
theorem shape_good (hR : R.Good m) (hj : j < R.g) : (R.shape j).Good where
  mono s t hs ht st := (hR.clip_le hj.le hs.1 st (by have : t < R.n₁ + 1 := ht.2; omega)).2.1
  full z hz := by
    have := (hR.clip_le hj.le hz.1 le_rfl (by have : z < R.n₁ + 1 := hz.2; omega)).2.2
    show R.l z < R.e + 1; omega

theorem pairs_good : R.pairs.Good := ⟨fun _ _ _ _ h => h, fun _ h => h.2⟩

theorem factors_good (hR : R.Good m) (hj : j < R.g) (raw : ∀ x y, (f.F x y ↔ R.pairs.Feas x y) ∧ (R.pairs.Feas x y → ∀ d, f.M d x y = R.M j d x y)) : ∀ k < 2, (pairOfFactors R j f k).Good := fun k _ => by
  rcases k with _ | k
  · exact shape_factor (shape_good hR hj) fun _ => hR.rises j hj.le false
  · have e : f = ⟨R.pairs.Feas, f.M⟩ := by
      have : f.F = R.pairs.Feas := funext fun x => funext fun y => propext (raw x y).1
      rw [← this]
    show f.Good
    rw [e]
    exact shape_factor pairs_good fun d => Low.rising_congr (hR.raw j hj d) (fun x y h => (raw x y).2 h d) fun _ _ _ _ h => h

theorem shape_pair (hR : R.Good m) (hj : j < R.g) {i y : ℤ} (h : (R.shape j).Feas i y) : R.l i ≤ y ∧ ∀ x, R.l i ≤ x → x ≤ y → (R.shape j).Feas i x ∧ R.pairs.Feas x y := by
  have c := hR.clip_le hj.le h.1.1 le_rfl (by have : i < R.n₁ + 1 := h.1.2; omega)
  refine ⟨h.2.1, fun x x1 x2 => ⟨⟨h.1, x1, x2.trans_lt h.2.2⟩, ⟨c.1.trans x1, x2.trans_lt h.2.2⟩, x2, h.2.2⟩⟩

theorem value_two (hR : R.Good m) (hj : j < R.g) (raw : ∀ x y, f.F x y ↔ R.pairs.Feas x y) {i y : ℤ} {x : ℤ} :
    (R.shape j).Feas i x ∧ f.F x y → (R.shape j).Feas i y ∧ R.l i ≤ x ∧ x ≤ y := fun ⟨h1, h2⟩ => by
  have h2 := (raw x y).1 h2
  exact ⟨⟨h1.1, h1.2.1.trans h2.2.1, h2.2.2⟩, h1.2.1, h2.2.1⟩

theorem product_value (hR : R.Good m) (hj : j < R.g) (raw : ∀ x y, f.F x y ↔ R.pairs.Feas x y) :
    (∀ i y, Joined (pairOfFactors R j f) 2 i y ↔ (R.shape j).Feas i y) ∧ Value (pairOfFactors R j f) 2 (fun d => iced R j (f.M d)) ∧
      ∀ d x, (R.shape j).Feas x.1 x.2 → Canon (pairOfFactors R j f) 2 d x.1 x.2 (cutsOf R j f d x) := by
  have walk : ∀ {i y : ℤ} {P : ℕ → ℤ}, Walk (pairOfFactors R j f) 2 i y P → P 0 = i ∧ P 2 = y ∧ (R.shape j).Feas i y ∧ R.l i ≤ P 1 ∧ P 1 ≤ y := fun {i y P} h => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := walk_two.1 h
    rw [h1, h2] at h3
    exact ⟨h1, h2, value_two hR hj raw h3⟩
  have mk : ∀ {i y x : ℤ} (P : ℕ → ℤ), P 0 = i → P 1 = x → P 2 = y → (R.shape j).Feas i y → R.l i ≤ x → x ≤ y → Walk (pairOfFactors R j f) 2 i y P := fun {i y x} P p0 p1 p2 h x1 x2 => by
    have := (shape_pair hR hj h).2 x x1 x2
    refine walk_two.2 ⟨⟨p0, p2⟩, ?_⟩
    rw [p0, p1, p2]
    exact ⟨this.1, (raw x y).2 this.2⟩
  have join : ∀ i y, Joined (pairOfFactors R j f) 2 i y ↔ (R.shape j).Feas i y := fun i y =>
    ⟨fun ⟨P, h⟩ => (walk h).2.2.1, fun h => ⟨fun k => if k = 0 then i else y, mk (x := y) _ rfl rfl rfl h h.2.1 le_rfl⟩⟩
  refine ⟨join, fun d i y h => ?_, fun d x h => ?_⟩
  · have h := (join i y).1 h
    constructor
    · obtain ⟨x, x1, x2, e⟩ := mx_mem (f := fun x => R.F j false i x + f.M d x y) h.2.1
      refine ⟨fun k => if k = 0 then i else if k = 1 then x else y, mk (x := x) _ rfl rfl rfl h x1 x2, ?_⟩
      rw [sum_two]; exact e.symm
    · rintro s ⟨P, hP, rfl⟩
      obtain ⟨p0, p2, -, x1, x2⟩ := walk hP
      rw [sum_two, p0, p2]
      exact le_mx (f := fun x => R.F j false i x + f.M d x y) x1 x2
  · have s := siteOf_first (R := R) (j := j) (M := f.M d) (i := x.1) (y := x.2) h.2.1
    have opt : ∀ Q, Walk (pairOfFactors R j f) 2 x.1 x.2 Q → walkSum (pairOfFactors R j f) 2 d Q ≤ walkSum (pairOfFactors R j f) 2 d (cutsOf R j f d x) := fun Q hQ => by
      obtain ⟨p0, p2, -, x1, x2⟩ := walk hQ
      rw [sum_two, sum_two, p0, p2]
      exact s.1.2 _ x1 x2
    have w : Walk (pairOfFactors R j f) 2 x.1 x.2 (cutsOf R j f d x) := mk (x := siteOf R j (f.M d) x.1 x.2) _ rfl rfl rfl h s.1.1.1 s.1.1.2
    refine ⟨⟨w, opt⟩, fun Q hQ k hk => ?_⟩
    obtain ⟨p0, p2, -, x1, x2⟩ := walk hQ.1
    rcases k with _ | _ | _ | k
    · exact le_of_eq p0.symm
    · refine s.2 (Q 1) ⟨⟨x1, x2⟩, fun z z1 z2 => ?_⟩
      have a := hQ.2 _ w
      have b := s.1.2 z z1 z2
      rw [sum_two, sum_two, p0, p2] at a
      exact b.trans a
    · exact le_of_eq p2.symm
    · omega

/-- The change of the frozen maximum is a sum of `c` masks. -/
theorem iced_masks (hR : R.Good m) (hj : j < R.g) (way : Low.Near R.pairs c (f.M false) (f.M true)) : Masks (R.shape j) c (gap fun d => iced R j (f.M d)) := by
  obtain ⟨N, hp, e⟩ := way
  have g := shape_good hR hj
  have cl : Low.Clip (R.shape j) R.d := ⟨fun i h => (hR.clip_le hj.le h.1 le_rfl (by have : i < R.n₁ + 1 := h.2; omega)).1, g.mono⟩
  have := (Path.last cl (hR.rises j hj.le false) (show Path (Low.wedge R.d (R.shape j).stop) c (f.M false) N from hp)).masks
  refine this.congr fun i y h => ?_
  show iced R j (f.M true) i y - iced R j (f.M false) i y = _
  refine congrArg₂ _ (mx_congr fun x x1 x2 => ?_) rfl
  rw [e x y ((shape_pair hR hj h).2 x x1 x2).2]

end RangeLIS.Curve.One
