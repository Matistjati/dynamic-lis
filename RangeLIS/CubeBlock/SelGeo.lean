module

public import RangeLIS.CubeBlock.SelRun

/-!
# The shared selector: what is stored, and when it stays right

`Ok S I T a b`: the tree `T` describes the rows `a … b` of the shelf `S` (the invariant; in words in `SelDefs.lean`). `Wins S i t a b`: for source
`i` and column `t` the later half of `a … b` has a row at least as good as all rows of the earlier half. Here from the statements of `Grid*.lean` and `Cuts*.lean`:
* `wins_col`, `wins_src` (`LaterStmt`): it stays true for later columns, and for later sources when both see one grid;
* `wins_step` (`EventStmt`): it does not begin at a column without a cell just before;
* `corner_top` (`CornerStmt`): the best row of a flat stretch;
* `Ok.still`: a tree stays right if no difference between two of its rows has changed and no label appeared.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K5

open WaveLIS DirectLIS CubeOuter RangeLIS RangeLIS.Steps K3

variable {μ : Type} {S S' : Shelf} {n : ℕ} {X Y a b : ℤ} {C : ℤ → ℤ}

/-! ### Cuts -/

/-- Along a cut positions go down and keys go up. -/
theorem cut_mono (h : IsCut X Y C) {s t : ℤ} (hs : -X ≤ s) (hst : s ≤ t) (ht : t ≤ Y) : C t ≤ C s ∧ C s + s ≤ C t + t := by
  induction t, hst using Int.leInduction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ t hst ih =>
    have := ih (by omega)
    rcases h.step t (by omega) (by omega) with h | h <;> omega

/-- Point `p` and column `t` are comparable with all rows `a … b`. -/
def Sees (S : Shelf) (p : Point) (t a b : ℤ) : Prop := ∀ w, a ≤ w → w ≤ b → p ≤ vertex S.P w ∧ vertex S.P w ≤ vertex S.Q t

theorem Sees.sub {p : Point} {t a' b' : ℤ} (h : Sees S p t a b) (ha : a ≤ a') (hb : b' ≤ b) : Sees S p t a' b' :=
  fun w h1 h2 => h w (by omega) (by omega)

theorem sees_iff (hP : IsCut S.X S.Y S.P) (ha : -S.X ≤ a) (hab : a ≤ b) (hb : b ≤ S.Y) {p : Point} {t : ℤ} :
    Sees S p t a b ↔ (p.1 ≤ S.P b ∧ p.2 ≤ S.P a + a) ∧ S.P a ≤ S.Q t ∧ S.P b + b ≤ S.Q t + t := by
  simp only [Sees, vertex, Prod.le_def]
  constructor
  · intro h
    have h1 := h a le_rfl hab; have h2 := h b hab le_rfl
    exact ⟨⟨h2.1.1, h1.1.2⟩, h1.2.1, h2.2.2⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩ w h5 h6
    have h7 := cut_mono hP ha h5 (by omega); have h8 := cut_mono hP (by omega) h6 hb
    omega

/-! ### Values of rows -/

def val (S : Shelf) (i : ℕ) (w t : ℤ) : ℤ := S.f i w + mat S.P S.Q S.Z w t

def Wins (S : Shelf) (i : ℕ) (t a b : ℤ) : Prop :=
  ∃ w', (a + b) / 2 < w' ∧ w' ≤ b ∧ ∀ w, a ≤ w → w ≤ (a + b) / 2 → val S i w t ≤ val S i w' t

/-- `x` is the best value of the rows `a … b`. -/
def Top (S : Shelf) (i : ℕ) (t a b x : ℤ) : Prop := (∃ w, a ≤ w ∧ w ≤ b ∧ val S i w t = x) ∧ ∀ w, a ≤ w → w ≤ b → val S i w t ≤ x

theorem Top.wins {i : ℕ} {t x y : ℤ} (hx : Top S i t a ((a + b) / 2) x) (hy : Top S i t ((a + b) / 2 + 1) b y) : x ≤ y ↔ Wins S i t a b := by
  obtain ⟨⟨u, u1, u2, rfl⟩, hu⟩ := hx
  obtain ⟨⟨v, v1, v2, rfl⟩, hv⟩ := hy
  exact ⟨fun h => ⟨v, by omega, v2, fun w w1 w2 => (hu w w1 w2).trans h⟩, fun ⟨w, w1, w2, h⟩ => (h u u1 u2).trans (hv w (by omega) w2)⟩

theorem Top.later {i : ℕ} {t y : ℤ} (_ : a < b) (hw : Wins S i t a b) (hy : Top S i t ((a + b) / 2 + 1) b y) : Top S i t a b y := by
  obtain ⟨⟨v, v1, v2, e⟩, hv⟩ := hy
  obtain ⟨w', w1, w2, h⟩ := hw
  refine ⟨⟨v, by omega, v2, e⟩, fun w h1 h2 => ?_⟩
  by_cases hm : w ≤ (a + b) / 2
  · exact (h w h1 hm).trans (hv w' (by omega) w2)
  · exact hv w (by omega) h2

theorem Top.earlier {i : ℕ} {t x : ℤ} (_ : a < b) (hw : ¬ Wins S i t a b) (hx : Top S i t a ((a + b) / 2) x) : Top S i t a b x := by
  obtain ⟨⟨u, u1, u2, e⟩, hu⟩ := hx
  refine ⟨⟨u, u1, by omega, e⟩, fun w h1 h2 => ?_⟩
  by_cases hm : w ≤ (a + b) / 2
  · exact hu w h1 hm
  · by_contra hlt
    exact hw ⟨w, by omega, h2, fun v v1 v2 => (hu v v1 v2).trans (by omega)⟩

theorem wins_congr {i : ℕ} {t t' : ℤ} (h : ∀ w w', a ≤ w → w ≤ w' → w' ≤ b → val S i w' t - val S i w t = val S' i w' t' - val S' i w t') :
    Wins S i t a b ↔ Wins S' i t' a b := by
  constructor <;> rintro ⟨w', w1, w2, hw⟩ <;> refine ⟨w', w1, w2, fun w h1 h2 => ?_⟩ <;>
    · have := h w w' h1 (by omega) w2; have := hw w h1 h2; omega

/-! ### From the statements of `Grid*.lean` and `Cuts*.lean` -/

theorem between_twice (P Q : ℤ → ℤ) (Z : Grid) : between P Q (between P Q Z) = between P Q Z := by simp [between, List.filter_filter]

theorem grid_between {Z : Grid} (h : InGrid X Y Z) (P Q : ℤ → ℤ) : InGrid X Y (between P Q Z) :=
  ⟨h.sorted.filter _, h.keys.sublist (List.filter_sublist.map _), fun z hz => h.box z (List.mem_filter.1 hz).1⟩

theorem mat_from {P Q : ℤ → ℤ} {W Z : Grid} (h : between P Q W = Z) : mat P Q W = mat P Q Z := by
  funext s t; rw [mat, mat, ← h, between_twice]

/-- The strip has points of a grid, and nothing else. -/
theorem good_grid (hS : S.Good n) {i : ℕ} (hi : i < S.src.length) : InGrid S.X S.Y S.Z ∧ between S.P S.Q S.Z = S.Z := by
  obtain ⟨W, h1, h2, _⟩ := hS.each i hi
  exact ⟨h2 ▸ grid_between h1 _ _, by rw [← h2, between_twice]⟩

theorem lt_of_get {i : ℕ} {p : Point} (h : S.src[i]? = some p) : i < S.src.length := (List.getElem?_eq_some_iff.1 h).1

theorem wins_later (hL : LaterStmt) (hS : S.Good n) {i i' : ℕ} {p p' : Point} {W : Grid} (hi : S.src[i]? = some p) (hi' : S.src[i']? = some p')
    (h : S.From i W) (h' : S.From i' W) (hp : NW p p') (ha : -S.X ≤ a) (hb : b ≤ S.Y) {t t' : ℤ} (ht : IsV S.X S.Y t) (ht' : IsV S.X S.Y t')
    (htt : t ≤ t') (hs : Sees S p t a b) (hs' : Sees S p' t' a b) (hw : Wins S i t a b) : Wins S i' t' a b := by
  obtain ⟨w', w1, w2, hw⟩ := hw
  refine ⟨w', w1, w2, fun w h1 h2 => ?_⟩
  have v1 : IsV S.X S.Y w := ⟨by omega, by omega⟩
  have v2 : IsV S.X S.Y w' := ⟨by omega, by omega⟩
  have s1 := hs w h1 (by omega); have s2 := hs w' (by omega) w2
  have s3 := hs' w h1 (by omega); have s4 := hs' w' (by omega) w2
  have := hL S.X S.Y S.P S.Q W p p' w w' t t' h.1 hS.cutP hS.cutQ hS.under hp (by omega) htt v1 v2 ht ht' s3.1 s2.1 s1.1 s4.1 s3.2 s2.2 s1.2 s4.2
  have old := hw w h1 h2
  simp only [val, h.2.2 p hi w v1 s1.1, h.2.2 p hi w' v2 s2.1, ← mat_from h.2.1] at old
  simp only [val, h'.2.2 p' hi' w v1 s3.1, h'.2.2 p' hi' w' v2 s4.1, ← mat_from h.2.1]
  exact this old

theorem wins_col (hL : LaterStmt) (hS : S.Good n) {i : ℕ} {p : Point} (hi : S.src[i]? = some p) (ha : -S.X ≤ a) (hb : b ≤ S.Y) {t t' : ℤ}
    (ht : IsV S.X S.Y t) (ht' : IsV S.X S.Y t') (htt : t ≤ t') (hs : Sees S p t a b) (hs' : Sees S p t' a b) (hw : Wins S i t a b) :
    Wins S i t' a b := by
  obtain ⟨W, h⟩ := hS.each i (lt_of_get hi)
  exact wins_later hL hS hi hi h h ⟨le_rfl, le_rfl⟩ ha hb ht ht' htt hs hs' hw

/-- Only here the sources must see one grid. -/
theorem wins_src (hL : LaterStmt) (hS : S.Good n) (hC : S.Coherent) {i i' : ℕ} {p p' : Point} (hi : S.src[i]? = some p) (hi' : S.src[i']? = some p')
    (hii : i ≤ i') (ha : -S.X ≤ a) (hb : b ≤ S.Y) {t : ℤ} (ht : IsV S.X S.Y t) (hs : Sees S p t a b) (hs' : Sees S p' t a b)
    (hw : Wins S i t a b) : Wins S i' t a b := by
  obtain ⟨W, h⟩ := hC
  refine wins_later hL hS hi hi' (h i (lt_of_get hi)) (h i' (lt_of_get hi')) ?_ ha hb ht ht le_rfl hs hs' hw
  rcases hii.eq_or_lt with rfl | hlt
  · rw [hi] at hi'; cases hi'; exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.1 hi'
    have := List.pairwise_iff_getElem.1 hS.anti i i' h1 h2 hlt
    rw [e1, e2] at this; exact ⟨this.1.le, this.2.le⟩

theorem wins_step (hE : EventStmt) (hS : S.Good n) {i : ℕ} (hi : i < S.src.length) (ha : IsV S.X S.Y a) (hb : IsV S.X S.Y b) {t : ℤ}
    (ht : IsE S.X S.Y t) (h0 : ∀ e, a ≤ e → e < b → raw (mat S.P S.Q S.Z) e t = 0) : Wins S i (t + 1) a b ↔ Wins S i t a b :=
  wins_congr fun w w' h1 h2 h3 => by
    have := hE S.X S.Y S.P S.Q S.Z a b t w w' (good_grid hS hi).1 hS.cutP hS.cutQ hS.under ha hb ht h0 h1 h2 h3
    simp only [val]; omega

theorem corner_top (hK : CornerStmt) (hS : S.Good n) {i : ℕ} {p : Point} (hi : S.src[i]? = some p) (ha : IsV S.X S.Y a) (hb : IsV S.X S.Y b) {t w : ℤ}
    (ht : IsV S.X S.Y t) (hl : ∀ e, a ≤ e → e < b → label S.P e ∉ labels S.Z₀ ∧ label S.P e ∉ labels S.Z) (hs : Sees S p t a b)
    (h1 : a ≤ w) (h2 : w ≤ b) (h3 : S.P w = S.P a) (h4 : w = b ∨ S.P (w + 1) < S.P w) : Top S i t a b (val S i w t) := by
  refine ⟨⟨w, h1, h2, rfl⟩, fun v v1 v2 => ?_⟩
  obtain ⟨W, g1, g2, g3⟩ := hS.each i (lt_of_get hi)
  have := hK S.X S.Y S.P S.Q S.Z₀ W p a b w t g1 hS.cutP hS.cutQ hS.under hS.tight ha hb ht (by rw [g2]; exact hl) hs h1 h2 h3 h4 v v1 v2
  have iv : ∀ v, a ≤ v → v ≤ b → IsV S.X S.Y v := fun v v1 v2 => ⟨by have := ha.1; omega, by have := hb.2; omega⟩
  rw [val, val, g3 p hi v (iv v v1 v2) (hs v v1 v2).1, g3 p hi w (iv w h1 h2) (hs w h1 h2).1, ← mat_from g2]
  exact this

/-! ### The invariant -/

/-- The tree describes the rows `a … b`; `I θ F` says that the table `θ` holds the function `F`. -/
def Ok (S : Shelf) (I : μ → (ℤ → ℤ) → Prop) : Node μ → ℤ → ℤ → Prop
  | .flat, a, b => ∀ e, a ≤ e → e < b → label S.P e ∉ labels S.Z₀ ∧ label S.P e ∉ labels S.Z
  | .fork θ l r, a, b => a < b ∧ Ok S I l a ((a + b) / 2) ∧ Ok S I r ((a + b) / 2 + 1) b ∧
      ∃ F, I θ F ∧ ∀ (i : ℕ) p t, S.src[i]? = some p → IsV S.X S.Y t → Sees S p t a b → (F i ≤ t ↔ Wins S i t a b)

/-- Two states of one strip. -/
structure Same (S' S : Shelf) : Prop where
  X : S'.X = S.X
  Y : S'.Y = S.Y
  P : S'.P = S.P
  Q : S'.Q = S.Q
  Z₀ : S'.Z₀ = S.Z₀
  src : S'.src = S.src

theorem Same.sees (h : Same S' S) {p : Point} {t : ℤ} : Sees S' p t a b ↔ Sees S p t a b := by simp only [Sees, h.P, h.Q]

/-- No difference between two of the rows `a … b` changed, for a source and a column that see both, and no label appeared on their edges. -/
structure Still (S' S : Shelf) (a b : ℤ) : Prop where
  flat : ∀ e, a ≤ e → e < b → label S.P e ∉ labels S'.Z → label S.P e ∉ labels S.Z
  diff : ∀ (i : ℕ) p t w w', S.src[i]? = some p → IsV S.X S.Y t → a ≤ w → w ≤ w' → w' ≤ b → Sees S p t w w' →
    val S i w' t - val S i w t = val S' i w' t - val S' i w t

theorem Still.sub {a' b' : ℤ} (h : Still S' S a b) (ha : a ≤ a') (hb : b' ≤ b) : Still S' S a' b' :=
  ⟨fun e h1 h2 => h.flat e (by omega) (by omega), fun i p t w w' h1 h2 h3 h4 h5 => h.diff i p t w w' h1 h2 (by omega) h4 (by omega)⟩

theorem Still.wins (h : Still S' S a b) {i : ℕ} {p : Point} {t : ℤ} (hi : S.src[i]? = some p) (ht : IsV S.X S.Y t) (hs : Sees S p t a b) :
    Wins S i t a b ↔ Wins S' i t a b :=
  wins_congr fun w w' h1 h2 h3 => h.diff i p t w w' hi ht h1 h2 h3 (hs.sub h1 h3)

theorem Ok.still {I : μ → (ℤ → ℤ) → Prop} (hE : Same S' S) : ∀ (T : Node μ) (a b : ℤ), Ok S' I T a b → Still S' S a b → Ok S I T a b
  | .flat, a, b, h, hs => fun e h1 h2 => by
    have := h e h1 h2
    rw [hE.P, hE.Z₀] at this
    exact ⟨this.1, hs.flat e h1 h2 this.2⟩
  | .fork θ l r, a, b, ⟨h1, h2, h3, F, h4, h5⟩, hs => by
    refine ⟨h1, Ok.still hE l _ _ h2 (hs.sub le_rfl (by omega)), Ok.still hE r _ _ h3 (hs.sub (by omega) le_rfl), F, h4, fun i p t hi ht hv => ?_⟩
    rw [hs.wins hi ht hv]
    exact h5 i p t (by rw [hE.src]; exact hi) (by rw [hE.X, hE.Y]; exact ht) (hE.sees.2 hv)

end DynLIS.CubeBlock.K5
