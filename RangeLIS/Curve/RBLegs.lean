import RangeLIS.Curve.RBSolo
import RangeLIS.Curve.RLegs
import RangeLIS.Curve.RLRefit
import RangeLIS.BelowHalf.SelGrid

/-!
# (5), the birth of a layer from its points: `legBirthGood`

**Paper:** `lem:signed`, `lem:history`, `lem:new-maxima`.

"For a restricted search in the finite extensions clip to physical sites first. If entirely artificial, take the earliest site."

* `answer_full`: an answer of the selector on the physical entries is the answer for the extended matrix, if every artificial offer loses against a physical one, and artificial offers alone fall.
* `first_pick`, `second_pick`: both legs; the slope `L` is more than the range of the weights plus the number of points.
* **`legBirthGood`**.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps WaveLIS
open RangeLIS.BelowHalf (Dual.Base)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top)
open RangeLIS.BelowHalf.Ord (PMat IsProd offer exists_prod)
open RangeLIS.BelowHalf.Sel (Marks MatReads legA legB legSel LegSel Names NameReads Right IsAnswer within Frame2 legSrc buildLegs score_diff)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

/-- What the program makes of an answer. -/
def orFirst (s : ℤ) (r : Option (ℤ × ℤ × ℤ)) : ℤ × ℤ := match r with
  | none => (s, s)
  | some v => v.2

theorem answer_full {F M : PMat} {i j s t : ℤ} (hst : s ≤ t) {g : ℤ → ℤ} {phys : ℤ → Prop} (ok : ∀ z, s ≤ z → z ≤ t → (F.ok i z ∧ M.ok z j ↔ phys z)) (val : ∀ z, s ≤ z → z ≤ t → phys z → F.val i z + M.val z j = g z)
    (h0 : (∀ z, s ≤ z → z ≤ t → ¬ phys z) → ∀ y, s < y → y ≤ t → g y < g s) (h1 : ∀ z, s ≤ z → z ≤ t → phys z → ∀ y, s ≤ y → y ≤ t → ¬ phys y → ∃ x, (s ≤ x ∧ x ≤ t) ∧ phys x ∧ g y < g x)
    {r : Option (ℤ × ℤ × ℤ)} (hr : IsAnswer (within (offer F M i) s t) j r) : IsLeast (Winners s t g) (orFirst s r).1 ∧ IsGreatest (Winners s t g) (orFirst s r).2 := by
  have ok' : ∀ z, (within (offer F M i) s t).ok j z ↔ (s ≤ z ∧ z ≤ t) ∧ phys z := fun z =>
    ⟨fun ⟨⟨_, a⟩, b⟩ => ⟨a, (ok z a.1 a.2).1 b⟩, fun ⟨a, b⟩ => ⟨⟨trivial, a⟩, (ok z a.1 a.2).2 b⟩⟩
  have val' : ∀ z, (s ≤ z ∧ z ≤ t) → phys z → (within (offer F M i) s t).val j z = g z := fun z a b => val z a.1 a.2 b
  match r, hr with
  | none, hr =>
    have no : ∀ z, s ≤ z → z ≤ t → ¬ phys z := fun z a b c => hr z ((ok' z).2 ⟨⟨a, b⟩, c⟩)
    have w : s ∈ Winners s t g := ⟨⟨le_rfl, hst⟩, fun y a b => by
      rcases a.eq_or_lt with rfl | a
      · exact le_rfl
      · exact (h0 no y a b).le⟩
    refine ⟨⟨w, fun z hz => hz.1.1⟩, ⟨w, fun z hz => ?_⟩⟩
    show z ≤ s
    by_contra c
    have := h0 no z (not_le.1 c) hz.1.2
    have := hz.2 s le_rfl hst
    omega
  | some (v, l, q), hr =>
    obtain ⟨-, ⟨lw, ll⟩, ⟨qw, qq⟩⟩ := hr
    have win : ∀ z, BelowHalf.Ord.Win (within (offer F M i) s t) j z ↔ z ∈ Winners s t g := fun z => by
      constructor
      · rintro ⟨a, b⟩
        obtain ⟨a1, a2⟩ := (ok' z).1 a
        have top : ∀ y, s ≤ y → y ≤ t → phys y → g y ≤ g z := fun y y1 y2 y3 => by
          have := b y ((ok' y).2 ⟨⟨y1, y2⟩, y3⟩); rwa [val' y ⟨y1, y2⟩ y3, val' z a1 a2] at this
        refine ⟨a1, fun y y1 y2 => ?_⟩
        by_cases c : phys y
        · exact top y y1 y2 c
        · obtain ⟨x, x1, x2, x3⟩ := h1 z a1.1 a1.2 a2 y y1 y2 c
          exact x3.le.trans (top x x1.1 x1.2 x2)
      · rintro ⟨a, b⟩
        have p : phys z := by
          by_contra c
          obtain ⟨m1, m2⟩ := (ok' l).1 lw.1
          obtain ⟨x, x1, x2, x3⟩ := h1 l m1.1 m1.2 m2 z a.1 a.2 c
          have := b x x1.1 x1.2; omega
        refine ⟨(ok' z).2 ⟨a, p⟩, fun y hy => ?_⟩
        obtain ⟨y1, y2⟩ := (ok' y).1 hy
        rw [val' y y1 y2, val' z a p]; exact b y y1.1 y1.2
    exact ⟨⟨(win l).1 lw, fun z hz => ll z ((win z).2 hz)⟩, ⟨(win q).1 qw, fun z hz => qq z ((win z).2 hz)⟩⟩

theorem score_length {Z : List Point} (hZ : Sorted Z) (u v : Point) : score Z u v ≤ Z.length := by
  have a := score_diff hZ u v u u (fun _ => true) fun r _ _ h => by simp at h
  rw [score_flat le_rfl, List.filter_true, zero_add] at a
  exact a

variable {n κ : ℕ} {X : Slab} {z₀ z₁ a b L : ℤ} {Z : List Point} {mk : ℤ → Point} {f : Mat}

/-- What is known of the weights, the marks and the slope. -/
structure Steep (X : Slab) (a b L : ℤ) (Z : List Point) (mk : ℤ → Point) (f : Mat) : Prop where
  sorted : Sorted Z
  marks : Marks a b X.p₀ X.p₁ mk
  strict : ∀ p q, X.p₀ ≤ p → p < q → q ≤ X.p₁ → (mk p).2 < (mk q).2
  low : ∀ p, X.p₀ ≤ p → p ≤ X.p₁ → X.x₀ ≤ (mk p).2
  range : ∀ i x y, X.left.Feas i x → X.left.Feas i y → x ≤ y → f i x ≤ f i y ∧ f i y - f i x + Z.length < L

/-- The weights as a matrix whose entries all exist. -/
def weightMat (X : Slab) (f : Mat) : PMat := ⟨X.left.Feas, f⟩

theorem mul_more {L d : ℤ} (hL : 0 ≤ L) (hd : 1 ≤ d) : L ≤ L * d := by nlinarith

/-- **Sites**: the selector of the first leg, with the extension. -/
theorem first_pick (H : Steep X a b L Z mk f) {i p s t : ℤ} (h : X.Asks i p s t) {r : Option (ℤ × ℤ × ℤ)} (hr : IsAnswer (within (offer (weightMat X f) (legA Z a X.x₀ X.x₁ X.p₀ X.p₁ mk) i) s t) p r) :
    IsLeast (Winners s t fun x => f i x + legFirst Z a mk L x p) (orFirst s r).1 ∧ IsGreatest (Winners s t fun x => f i x + legFirst Z a mk L x p) (orFirst s r).2 := by
  obtain ⟨hi, hp, h1, h2, h3⟩ := h
  have F : ∀ x, s ≤ x → x ≤ t → X.left.Feas i x := fun x x1 x2 => feas_full.2 ⟨hi, h1.trans x1, x2.trans h3⟩
  have L0 : 0 ≤ L := by have := (H.range i s s (F s le_rfl h2) (F s le_rfl h2) le_rfl).2; omega
  refine answer_full h2 (phys := fun x => x ≤ (mk p).2) (fun x x1 x2 => ?_) (fun x _ _ q => ?_) (fun no y y1 y2 => ?_) (fun z z1 z2 q y y1 y2 q' => ⟨s, ⟨le_rfl, h2⟩, z1.trans q, ?_⟩) hr
  · exact ⟨fun k => k.2.2.2, fun k => ⟨F x x1 x2, ⟨⟨h1.trans x1, x2.trans h3⟩, hp⟩, (H.marks.col p hp.1 hp.2).1, k⟩⟩
  · simp only [legFirst, if_pos q]; rfl
  · have c := no s le_rfl h2
    have d := (H.range i s y (F s le_rfl h2) (F y y1.le y2) y1.le).2
    have e := mul_more L0 (show 1 ≤ y - s by omega)
    simp only [legFirst, if_neg c, if_neg (no y y1.le y2)]
    have : L * (y - s) = L * (y - (mk p).2) - L * (s - (mk p).2) := by ring
    have : (0 : ℤ) ≤ Z.length := by positivity
    linarith
  · have sq : s ≤ (mk p).2 := z1.trans q
    have d := (H.range i s y (F s le_rfl h2) (F y y1 y2) y1).2
    have e := mul_more L0 (show 1 ≤ y - (mk p).2 by omega)
    have g := score_pos Z (a, s) (mk p)
    simp only [legFirst, if_neg q', if_pos sq]
    have : (0 : ℤ) ≤ Z.length := by positivity
    linarith

/-- The first maxima: between the first weight and the last weight plus the number of points; a physical site attains them. -/
theorem first_max (H : Steep X a b L Z mk f) (hx : X.x₀ ≤ X.x₁) {i : ℤ} (hi : X.i₀ ≤ i ∧ i ≤ X.i₁) {W : ℤ → ℤ} (hW : Top X.right (f i) (legFirst Z a mk L) W) {p : ℤ} (hp : X.p₀ ≤ p ∧ p ≤ X.p₁) :
    ∃ x, (X.x₀ ≤ x ∧ x ≤ X.x₁) ∧ x ≤ (mk p).2 ∧ W p = f i x + score Z (a, x) (mk p) := by
  obtain ⟨x, x1, x2⟩ := hW.hit p (col_full.2 hp)
  have x' := (feas_full.1 x1).1
  refine ⟨x, x', ?_, ?_⟩ <;> by_cases c : x ≤ (mk p).2
  · exact c
  · exfalso
    have l := H.low p hp.1 hp.2
    have t := hW.le X.x₀ p (feas_full.2 ⟨⟨le_rfl, hx⟩, hp⟩)
    have d := (H.range i X.x₀ x (feas_full.2 ⟨hi, le_rfl, hx⟩) (feas_full.2 ⟨hi, x'⟩) x'.1).2
    have g := score_pos Z (a, X.x₀) (mk p)
    simp only [legFirst, if_pos l, if_neg c] at t x2
    have : (0 : ℤ) ≤ Z.length := by positivity
    have e := mul_more (show 0 ≤ L by have := (H.range i X.x₀ X.x₀ (feas_full.2 ⟨hi, le_rfl, hx⟩) (feas_full.2 ⟨hi, le_rfl, hx⟩) le_rfl).2; omega) (show 1 ≤ x - (mk p).2 by omega)
    linarith
  · simp only [legFirst, if_pos c] at x2; exact x2.symm
  · exfalso
    have l := H.low p hp.1 hp.2
    have t := hW.le X.x₀ p (feas_full.2 ⟨⟨le_rfl, hx⟩, hp⟩)
    have d := (H.range i X.x₀ x (feas_full.2 ⟨hi, le_rfl, hx⟩) (feas_full.2 ⟨hi, x'⟩) x'.1).2
    have g := score_pos Z (a, X.x₀) (mk p)
    simp only [legFirst, if_pos l, if_neg c] at t x2
    have : (0 : ℤ) ≤ Z.length := by positivity
    have e := mul_more (show 0 ≤ L by have := (H.range i X.x₀ X.x₀ (feas_full.2 ⟨hi, le_rfl, hx⟩) (feas_full.2 ⟨hi, le_rfl, hx⟩) le_rfl).2; omega) (show 1 ≤ x - (mk p).2 by omega)
    linarith

/-- The first maxima of two pivots differ by less than `L`. -/
theorem first_max_near (H : Steep X a b L Z mk f) (hx : X.x₀ ≤ X.x₁) {i : ℤ} (hi : X.i₀ ≤ i ∧ i ≤ X.i₁) {W : ℤ → ℤ} (hW : Top X.right (f i) (legFirst Z a mk L) W) {p q : ℤ} (hp : X.p₀ ≤ p ∧ p ≤ X.p₁)
    (hq : X.p₀ ≤ q ∧ q ≤ X.p₁) : W q - W p < L := by
  obtain ⟨x, x1, x2, x3⟩ := first_max H hx hi hW hq
  have t := hW.le X.x₀ p (feas_full.2 ⟨⟨le_rfl, hx⟩, hp⟩)
  have g := score_pos Z (a, X.x₀) (mk p)
  simp only [legFirst, if_pos (H.low p hp.1 hp.2)] at t
  have d := (H.range i X.x₀ x (feas_full.2 ⟨hi, le_rfl, hx⟩) (feas_full.2 ⟨hi, x1⟩) x1.1).2
  have := score_length H.sorted (a, x) (mk q)
  linarith

/-- **Pivots**: the selector of the second leg, with the extension. -/
theorem second_pick (H : Steep X a b L Z mk f) (hx : X.x₀ ≤ X.x₁) {i : ℤ} (hi : X.i₀ ≤ i ∧ i ≤ X.i₁) {W : ℤ → ℤ} (hW : Top X.right (f i) (legFirst Z a mk L) W) {C : PMat}
    (hC : ∀ p, X.p₀ ≤ p → p ≤ X.p₁ → C.ok i p ∧ C.val i p = W p) {j q q' : ℤ} (hj : z₀ ≤ j ∧ j ≤ z₁) (h1 : X.p₀ ≤ q) (h2 : q ≤ q') (h3 : q' ≤ X.p₁) {r : Option (ℤ × ℤ × ℤ)}
    (hr : IsAnswer (within (offer C (legB Z b X.p₀ X.p₁ z₀ z₁ mk) i) q q') j r) :
    IsLeast (Winners q q' fun p => W p + legSecond Z b mk L p j) (orFirst q r).1 := by
  have P : ∀ p, q ≤ p → p ≤ q' → X.p₀ ≤ p ∧ p ≤ X.p₁ := fun p p1 p2 => ⟨h1.trans p1, p2.trans h3⟩
  have L0 : 0 ≤ L := by have := first_max_near H hx hi hW (P q le_rfl h2) (P q le_rfl h2); omega
  refine (answer_full h2 (phys := fun p => (mk p).2 ≤ j) (fun p p1 p2 => ?_) (fun p p1 p2 k => ?_) (fun no y y1 y2 => ?_) (fun z z1 z2 k y y1 y2 k' => ?_) hr).1
  · exact ⟨fun k => k.2.2.2, fun k => ⟨(hC p (P p p1 p2).1 (P p p1 p2).2).1, ⟨P p p1 p2, hj⟩, (H.marks.col p (P p p1 p2).1 (P p p1 p2).2).2, k⟩⟩
  · simp only [legSecond, if_pos k, (hC p (P p p1 p2).1 (P p p1 p2).2).2]; rfl
  · have c := no q le_rfl h2
    have s := H.strict q y h1 y1 (y2.trans h3)
    have d := first_max_near H hx hi hW (P q le_rfl h2) (P y y1.le y2)
    have e := mul_more L0 (show 1 ≤ (mk y).2 - (mk q).2 by omega)
    simp only [legSecond, if_neg c, if_neg (no y y1.le y2)]
    have : L * ((mk y).2 - (mk q).2) = L * ((mk y).2 - j) - L * ((mk q).2 - j) := by ring
    linarith
  · have qz : (mk q).2 ≤ j := by
      rcases z1.eq_or_lt with rfl | z1
      · exact k
      · exact (H.strict q z h1 z1 (z2.trans h3)).le.trans k
    refine ⟨q, ⟨le_rfl, h2⟩, qz, ?_⟩
    have d := first_max_near H hx hi hW (P q le_rfl h2) (P y y1 y2)
    have e := mul_more L0 (show 1 ≤ (mk y).2 - j by omega)
    have g := score_pos Z (mk q) (b, j)
    simp only [legSecond, if_neg k', if_pos qz]
    linarith

end RangeLIS.Curve
