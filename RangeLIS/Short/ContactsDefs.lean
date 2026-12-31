import RangeLIS.Curve.RCount
import RangeLIS.Curve.HMax

/-!
# Short proof, §12: definitions for one group

**Paper:** `sec:group`.

| words of the text | here |
|---|---|
| ordered scores or an ordered family, all pairs feasible (eq:crossing, eq:inputs) | `Ord a b c d M`: rows `a … b`, columns `c … d`; the same as `Rising (full a b c d) M` (`ord_iff`) |
| "the least best row" of the sums `f` over the rows `a … b` | `LBest a b f s`; the same as `IsLeast` of the best rows (`lbest_iff`) |
| the maximum over the rows `a … b` | `mx a b f` |
| a term `Ξ × Z` of the range `h₀ … h₁` | `Term`: `X₀ … X₁`, `C₀ … C₁` |
| a layer with `W` pivots, its two legs, "offer ≤ T" (lem:steep (b)) | `Layer`, `Layer.Ok` |
| `w_i(p)`, `g_i(z)` (eq:two-products) | `Layer.w`, `Layer.g` |
| "`p` is a contact of `(x,z)`", "the layer hits `(x,z)`", "the first contact" | `Layer.Contact`, `Layer.Hits`, `Layer.First` |
-/

set_option autoImplicit false

namespace RangeLIS.Short.Pass

open RangeLIS.BelowHalf.Meet (Mat Rising Boxed Edit)
open RangeLIS.Curve (full)

/-- Ordered scores, all pairs of the rows `a … b` and the columns `c … d` feasible. -/
def Ord (a b c d : ℤ) (M : Mat) : Prop :=
  ∀ s t j k, a ≤ s → s ≤ t → t ≤ b → c ≤ j → j ≤ k → k ≤ d → M s k + M t j ≤ M s j + M t k

theorem ord_iff {a b c d : ℤ} {M : Mat} : Ord a b c d M ↔ Rising (full a b c d) M := by
  constructor
  · intro h s t j k hs st ht jk hk
    simp only [full, RangeLIS.BelowHalf.Meet.Shape.Row, RangeLIS.BelowHalf.Meet.Shape.Feas] at hs ht hk
    exact h s t j k hs.1 st (by omega) ht.2.1 jk (by omega)
  · intro h s t j k hs st ht hj jk hk
    refine h s t j k ?_ st ?_ jk ?_ <;> simp only [full, RangeLIS.BelowHalf.Meet.Shape.Row, RangeLIS.BelowHalf.Meet.Shape.Feas] <;> omega

theorem Ord.mono {a b c d a' b' c' d' : ℤ} {M : Mat} (h : Ord a b c d M) (h1 : a ≤ a') (h2 : b' ≤ b) (h3 : c ≤ c') (h4 : d' ≤ d) : Ord a' b' c' d' M :=
  fun s t j k e1 e2 e3 e4 e5 e6 => h s t j k (h1.trans e1) e2 (e3.trans h2) (h3.trans e4) e5 (e6.trans h4)

/-- `s` is the least best row of the sums `f` over the rows `a … b`. -/
def LBest (a b : ℤ) (f : ℤ → ℤ) (s : ℤ) : Prop :=
  (a ≤ s ∧ s ≤ b) ∧ (∀ y, a ≤ y → y < s → f y < f s) ∧ ∀ y, s ≤ y → y ≤ b → f y ≤ f s

theorem LBest.le {a b s : ℤ} {f : ℤ → ℤ} (h : LBest a b f s) {y : ℤ} (h1 : a ≤ y) (h2 : y ≤ b) : f y ≤ f s := by
  rcases lt_or_ge y s with c | c
  · exact (h.2.1 y h1 c).le
  · exact h.2.2 y c h2

theorem lbest_iff {a b s : ℤ} {f : ℤ → ℤ} : LBest a b f s ↔ IsLeast {t | (a ≤ t ∧ t ≤ b) ∧ ∀ y, a ≤ y → y ≤ b → f y ≤ f t} s := by
  constructor
  · intro h
    refine ⟨⟨h.1, fun y => h.le⟩, fun t ht => ?_⟩
    by_contra c
    have := h.2.1 t ht.1.1 (not_le.1 c)
    have := ht.2 s h.1.1 h.1.2
    omega
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun y y1 y2 => ?_, fun y y1 y2 => h2 y (h1.1.trans y1) y2⟩
    by_contra c
    have : s ≤ y := h3 ⟨⟨y1, (y2.trans_le h1.2).le⟩, fun z z1 z2 => (h2 z z1 z2).trans (not_lt.1 c)⟩
    omega

theorem LBest.unique {a b s t : ℤ} {f : ℤ → ℤ} (h : LBest a b f s) (h' : LBest a b f t) : s = t :=
  (lbest_iff.1 h).unique (lbest_iff.1 h')

theorem exists_lbest {a b : ℤ} (hab : a ≤ b) (f : ℤ → ℤ) : ∃ s, LBest a b f s := by
  obtain ⟨m, hm, hm'⟩ := (Finset.Icc a b).exists_max_image f ⟨a, by simp [hab]⟩
  obtain ⟨s, h1, h2⟩ := Int.exists_least_of_bdd (P := fun t => (a ≤ t ∧ t ≤ b) ∧ ∀ y, a ≤ y → y ≤ b → f y ≤ f t) ⟨a, fun z h => h.1.1⟩
    ⟨m, by simpa using hm, fun y y1 y2 => hm' y (by simp [y1, y2])⟩
  exact ⟨s, lbest_iff.2 ⟨h1, fun t ht => h2 t ht⟩⟩

/-- The maximum of the sums over the rows `a … b`: `High.mx`. -/
abbrev mx (a b : ℤ) (f : ℤ → ℤ) : ℤ := RangeLIS.Curve.High.mx a b f

theorem le_mx {a b y : ℤ} (f : ℤ → ℤ) (h1 : a ≤ y) (h2 : y ≤ b) : f y ≤ mx a b f := RangeLIS.Curve.High.le_mx (f := f) h1 h2

theorem LBest.mx {a b s : ℤ} {f : ℤ → ℤ} (h : LBest a b f s) : mx a b f = f s := by
  obtain ⟨t, h1, h2, e⟩ := RangeLIS.Curve.High.mx_mem (f := f) (h.1.1.trans h.1.2)
  have := h.le h1 h2
  have := le_mx f h.1.1 h.1.2
  unfold Pass.mx at this ⊢
  omega

theorem mx_le {a b v : ℤ} {f : ℤ → ℤ} (hab : a ≤ b) (h : ∀ y, a ≤ y → y ≤ b → f y ≤ v) : mx a b f ≤ v := by
  obtain ⟨s, hs⟩ := exists_lbest hab f
  rw [hs.mx]; exact h s hs.1.1 hs.1.2

theorem mx_congr {a b : ℤ} {f f' : ℤ → ℤ} (hab : a ≤ b) (h : ∀ y, a ≤ y → y ≤ b → f y = f' y) : mx a b f = mx a b f' :=
  le_antisymm (mx_le hab fun y y1 y2 => (h y y1 y2).trans_le (le_mx f' y1 y2)) (mx_le hab fun y y1 y2 => (h y y1 y2).symm.trans_le (le_mx f y1 y2))

/-- A maximum over fewer rows. -/
theorem mx_mono {a b a' b' : ℤ} (f : ℤ → ℤ) (h1 : a ≤ a') (h : a' ≤ b') (h2 : b' ≤ b) : mx a' b' f ≤ mx a b f :=
  mx_le h fun _ y1 y2 => le_mx f (h1.trans y1) (y2.trans h2)

/-- A least best row of `a … b` in a smaller interval of rows is the least best one there. -/
theorem LBest.sub {a b a' b' s : ℤ} {f : ℤ → ℤ} (h : LBest a b f s) (h1 : a ≤ a') (h2 : b' ≤ b) (h3 : a' ≤ s) (h4 : s ≤ b') : LBest a' b' f s :=
  ⟨⟨h3, h4⟩, fun y y1 y2 => h.2.1 y (h1.trans y1) y2, fun y y1 y2 => h.2.2 y y1 (y2.trans h2)⟩

/-- "Least best rows do not decrease along an ordered list" (lem:product-patch), all pairs feasible. -/
theorem lbest_mono {a b i₀ i₁ c d : ℤ} {F σ : Mat} (hF : Ord i₀ i₁ a b F) (hσ : Ord a b c d σ) {i i' z z' s s' : ℤ} (h1 : i₀ ≤ i) (hi : i ≤ i') (h2 : i' ≤ i₁)
    (h3 : c ≤ z) (hz : z ≤ z') (h4 : z' ≤ d) (b1 : LBest a b (fun x => F i x + σ x z) s) (b2 : LBest a b (fun x => F i' x + σ x z') s') : s ≤ s' := by
  by_contra k
  have k := not_le.1 k
  have e1 := hF i i' s' s h1 hi h2 b2.1.1 k.le b1.1.2
  have e2 := hσ s' s z z' b2.1.1 k.le b1.1.2 h3 hz h4
  have e3 := b1.2.1 s' b2.1.1 k
  have e4 := b2.2.2 s k.le b1.1.2
  try simp only at e3 e4
  omega

/-- Products of ordered families with ordered scores are ordered (lem:product-patch), all pairs feasible. -/
theorem mx_ord {a b i₀ i₁ c d : ℤ} (hab : a ≤ b) {F σ : Mat} (hF : Ord i₀ i₁ a b F) (hσ : Ord a b c d σ) : Ord i₀ i₁ c d (fun i z => mx a b fun x => F i x + σ x z) := by
  intro i i' z z' h1 hi h2 h3 hz h4
  obtain ⟨s, b1⟩ := exists_lbest hab fun x => F i x + σ x z'
  obtain ⟨s', b2⟩ := exists_lbest hab fun x => F i' x + σ x z
  beta_reduce
  rw [b1.mx, b2.mx]
  have l1 := le_mx (fun x => F i x + σ x z) b1.1.1 b1.1.2
  have l2 := le_mx (fun x => F i x + σ x z) b2.1.1 b2.1.2
  have l3 := le_mx (fun x => F i' x + σ x z') b1.1.1 b1.1.2
  have l4 := le_mx (fun x => F i' x + σ x z') b2.1.1 b2.1.2
  try simp only at l1 l2 l3 l4
  rcases le_total s s' with k | k
  · have := hσ s s' z z' b1.1.1 k b2.1.2 h3 hz h4
    omega
  · have := hF i i' s' s h1 hi h2 b2.1.1 k b1.1.2
    omega

/-- The sites `X₀ … X₁` and the ends `C₀ … C₁` of a term. -/
structure Term where
  (X₀ X₁ C₀ C₁ : ℤ)

/-- `x` is a site of the term. -/
def Term.Site (t : Term) (x : ℤ) : Prop := t.X₀ ≤ x ∧ x ≤ t.X₁
/-- `z` is an end of the term. -/
def Term.End (t : Term) (z : ℤ) : Prop := t.C₀ ≤ z ∧ z ≤ t.C₁

/-- The term lies in the range `h₀ … h₁`, and it is not empty. -/
structure Term.In (t : Term) (h₀ h₁ : ℤ) : Prop where
  x₀ : h₀ ≤ t.X₀
  x : t.X₀ ≤ t.X₁
  x₁ : t.X₁ ≤ h₁
  c₀ : h₀ ≤ t.C₀
  c₁ : t.C₁ ≤ h₁

/-- A layer at one date: the pivots `1 … W` by increasing heights, the extended legs `fl(x,p)` and `sl(p,z)`. -/
structure Layer where
  W : ℤ
  fl : Mat
  sl : Mat

/-- What lem:steep (a) and (b) say of the legs of a layer on a term. -/
structure Layer.Ok (l : Layer) (t : Term) (T : Mat) : Prop where
  fst : Ord t.X₀ t.X₁ 1 l.W l.fl
  snd : Ord 1 l.W t.C₀ t.C₁ l.sl
  offer : ∀ x p z, t.Site x → 1 ≤ p → p ≤ l.W → t.End z → l.fl x p + l.sl p z ≤ T x z

namespace Layer

/-- The pivot `p` is a contact of `(x, z)`. -/
def Contact (l : Layer) (T : Mat) (x z p : ℤ) : Prop := (1 ≤ p ∧ p ≤ l.W) ∧ l.fl x p + l.sl p z = T x z

/-- The layer hits the pair. -/
def Hits (l : Layer) (T : Mat) (x z : ℤ) : Prop := ∃ p, l.Contact T x z p

/-- `p` is the first contact of `(x, z)`. -/
def First (l : Layer) (T : Mat) (x z p : ℤ) : Prop := l.Contact T x z p ∧ ∀ q, l.Contact T x z q → p ≤ q

/-- `w_i(p)`: the maximum over the sites `a … b`; for eq:two-products these are all sites of the term. -/
def w (l : Layer) (a b : ℤ) (F : Mat) : Mat := fun i p => mx a b fun x => F i x + l.fl x p

/-- `g_i(z)`. -/
def g (l : Layer) (a b : ℤ) (F : Mat) : Mat := fun i z => mx 1 l.W fun p => l.w a b F i p + l.sl p z

variable {l : Layer} {t : Term} {T F : Mat}

theorem Hits.first {x z : ℤ} (h : l.Hits T x z) : ∃ p, l.First T x z p := by
  obtain ⟨p, h1, h2⟩ := Int.exists_least_of_bdd (P := l.Contact T x z) ⟨1, fun q h => h.1.1⟩ h
  exact ⟨p, h1, h2⟩

/-- Pivots before the first contact have smaller offers. -/
theorem First.lt {x z p q : ℤ} (h : l.First T x z p) (ok : l.Ok t T) (hx : t.Site x) (hz : t.End z) (h1 : 1 ≤ q) (h2 : q < p) : l.fl x q + l.sl q z < T x z := by
  have hW := h.1.1.2
  rcases (ok.offer x q z hx h1 (by omega) hz).lt_or_eq with e | e
  · exact e
  · have := h.2 q ⟨⟨h1, by omega⟩, e⟩
    omega

theorem Ok.w_ord (ok : l.Ok t T) {i₀ i₁ : ℤ} (hX : t.X₀ ≤ t.X₁) (hF : Ord i₀ i₁ t.X₀ t.X₁ F) : Ord i₀ i₁ 1 l.W (l.w t.X₀ t.X₁ F) := mx_ord hX hF ok.fst

end Layer

end RangeLIS.Short.Pass
