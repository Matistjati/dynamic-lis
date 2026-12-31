module

public import RangeLIS.CubeBlock.GridExt

/-!
# The density of a transfer matrix

`wmat φ ψ P Q Z` is the matrix of the continued, weighted scores from the vertices of `P` to those of `Q`; `mat P Q Z` is the case of all
labels, on the points between the cuts (`mat_eq`).

* Its density is nonnegative by the Monge property (`raw_nonneg`), and on the four sides of the index square the matrix is known (`side_*`),
  so without weights every row and every column of the density sums to one (`GridUnit`).
* A step of `P` across a coordinate that no point has changes no score, so there the density is that of the excess alone (`raw_label`),
  and the density of the excess joins equal labels (`raw_excess`).
* Double sums of a density telescope (`sum_raw`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS DirectLIS CubeOuter

namespace K1

variable {X Y : ℤ} {P Q : ℤ → ℤ} {L : Set (Bool × ℤ)} {φ ψ : ℤ → ℤ} {Z : Grid}

def wmat (φ ψ : ℤ → ℤ) (P Q : ℤ → ℤ) (Z : Grid) (s t : ℤ) : ℤ := wext φ ψ Z (vertex P s) (vertex Q t)

theorem mat_eq (P Q : ℤ → ℤ) (Z : Grid) : mat P Q Z = wmat id id P Q (between P Q Z) := by
  funext s t
  exact ext_eq _ _ _

/-! ### Sums of densities -/

/-- Double sums of a density telescope. -/
theorem sum_raw_row (m : ℤ → ℤ → ℤ) (e : ℤ) {c d : ℤ} (cd : c ≤ d) :
    ∑ j ∈ Finset.Ico c d, raw m e j = m (e + 1) d - m e d - m (e + 1) c + m e c := by
  induction d, cd using Int.leInduction with
  | base => simp
  | succ d cd ih =>
    have i : Finset.Ico c (d + 1) = insert d (Finset.Ico c d) := by ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [i, Finset.sum_insert (by simp), ih, raw]
    ring

theorem sum_raw_col (m : ℤ → ℤ → ℤ) (c : ℤ) {a b : ℤ} (ab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, raw m i c = m b (c + 1) - m b c - m a (c + 1) + m a c := by
  have := sum_raw_row (fun s t => m t s) c ab
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => by unfold raw; ring

theorem sum_raw (m : ℤ → ℤ → ℤ) {a b c d : ℤ} (ab : a ≤ b) (cd : c ≤ d) :
    ∑ i ∈ Finset.Ico a b, ∑ j ∈ Finset.Ico c d, raw m i j = m b d - m a d - m b c + m a c := by
  induction b, ab using Int.leInduction with
  | base => simp
  | succ b ab ih =>
    have i : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [i, Finset.sum_insert (by simp), ih, sum_raw_row m b cd]
    ring

/-- Nonnegative integers with sum one: a single one, the rest zero. -/
theorem single {S : Finset ℤ} {f : ℤ → ℤ} (pos : ∀ c ∈ S, 0 ≤ f c) (one : ∑ c ∈ S, f c = 1) :
    (∀ c ∈ S, f c = 0 ∨ f c = 1) ∧ ∃! c, c ∈ S ∧ f c = 1 := by
  have small : ∀ c ∈ S, f c = 0 ∨ f c = 1 := by
    intro c hc
    have := Finset.single_le_sum pos hc
    have := pos c hc
    omega
  refine ⟨small, ?_⟩
  have ex : ∃ c ∈ S, f c = 1 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero (fun c hc => (small c hc).resolve_right (h c hc))] at one
    omega
  obtain ⟨c, hc, fc⟩ := ex
  refine ⟨c, ⟨hc, fc⟩, ?_⟩
  rintro d ⟨hd, fd⟩
  by_contra ne
  have l := Finset.sum_le_sum_of_subset_of_nonneg (f := f) (s := {c, d}) (t := S)
    (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx; exacts [hc, Finset.mem_singleton.mp hx ▸ hd]) (fun i hi _ => pos i hi)
  rw [Finset.sum_pair (fun h => ne h.symm)] at l
  omega

/-! ### The four sides -/

theorem side_left (hP : IsCut X Y P) (hQ : IsCut X Y Q) {s : ℤ} (hs : IsV X Y s) :
    wmat φ ψ P Q Z s (-X) = - max 0 (φ (P s) - φ X) - max 0 (ψ (P s + s) - ψ 0) := by
  have := IsCut.box hP hs
  unfold wmat wext
  rw [score_zero (fun d => by have := d.2; simp only [vertex, hQ.first] at this; omega)]
  simp only [vertex, hQ.first]
  ring_nf

theorem side_right (hP : IsCut X Y P) (hQ : IsCut X Y Q) {s : ℤ} (hs : IsV X Y s) :
    wmat φ ψ P Q Z s Y = - max 0 (φ (P s) - φ 0) - max 0 (ψ (P s + s) - ψ Y) := by
  have := IsCut.box hP hs
  unfold wmat wext
  rw [score_zero (fun d => by have := d.1; simp only [vertex, hQ.last] at this; omega)]
  simp only [vertex, hQ.last]
  ring_nf

theorem side_bottom (hP : IsCut X Y P) (hQ : IsCut X Y Q) {t : ℤ} (ht : IsV X Y t) :
    wmat φ ψ P Q Z (-X) t = - max 0 (φ X - φ (Q t)) - max 0 (ψ 0 - ψ (Q t + t)) := by
  have := IsCut.box hQ ht
  unfold wmat wext
  rw [score_zero (fun d => by have := d.1; simp only [vertex, hP.first] at this; omega)]
  simp only [vertex, hP.first]
  ring_nf

theorem side_top (hP : IsCut X Y P) (hQ : IsCut X Y Q) {t : ℤ} (ht : IsV X Y t) :
    wmat φ ψ P Q Z Y t = - max 0 (φ 0 - φ (Q t)) - max 0 (ψ Y - ψ (Q t + t)) := by
  have := IsCut.box hQ ht
  unfold wmat wext
  rw [score_zero (fun d => by have := d.2; simp only [vertex, hP.last] at this; omega)]
  simp only [vertex, hP.last]
  ring_nf

/-! ### The density -/

theorem raw_nonneg (hZ : Sorted Z) (w : Wt L φ ψ) (hL : Inside L Z) (hP : IsCut X Y P) (hQ : IsCut X Y Q) {e c : ℤ} (he : IsE X Y e)
    (hc : IsE X Y c) : 0 ≤ raw (wmat φ ψ P Q Z) e c := by
  have := wext_monge hZ w hL (IsCut.nw hP (s := e) (t := e + 1) ⟨he.1, he.2.le⟩ ⟨by have := he.1; omega, he.2⟩ (by omega))
    (IsCut.nw hQ (s := c) (t := c + 1) ⟨hc.1, hc.2.le⟩ ⟨by have := hc.1; omega, hc.2⟩ (by omega))
  unfold raw wmat
  omega

/-- The excess part of `wmat`. -/
def excess (φ ψ : ℤ → ℤ) (P Q : ℤ → ℤ) (s t : ℤ) : ℤ := - max 0 (φ (P s) - φ (Q t)) - max 0 (ψ (P s + s) - ψ (Q t + t))

theorem wmat_split (e c : ℤ) : raw (wmat φ ψ P Q Z) e c = raw (fun s t => score Z (vertex P s) (vertex Q t)) e c + raw (excess φ ψ P Q) e c := by
  unfold raw wmat wext excess vertex
  ring

private theorem kink {f : ℤ → ℤ} {A : ℤ → Prop} (up : ∀ x, A x → f x = f (x - 1) + 1) (flat : ∀ x, ¬ A x → f x = f (x - 1)) (x y : ℤ)
    [Decidable (x = y ∧ A x)] :
    max 0 (f x - f (y - 1)) + max 0 (f (x - 1) - f y) - max 0 (f x - f y) - max 0 (f (x - 1) - f (y - 1)) = if x = y ∧ A x then 1 else 0 := by
  classical
  have mono : ∀ a b : ℤ, a ≤ b → f a ≤ f b := by
    intro a b ab
    induction b, ab using Int.leInduction with
    | base => exact le_rfl
    | succ b _ ih =>
      have e : b + 1 - 1 = b := by ring
      by_cases k : A (b + 1)
      · have := up _ k; rw [e] at this; omega
      · have := flat _ k; rw [e] at this; omega
  rcases lt_trichotomy x y with h | rfl | h
  · have a := mono x (y - 1) (by omega)
    have b := mono (x - 1) x (by omega)
    have c := mono (y - 1) y (by omega)
    rw [ite_eq_right (by omega)]
    omega
  · by_cases k : A x
    · have := up x k
      rw [ite_eq_left ⟨rfl, k⟩]
      omega
    · have := flat x k
      rw [ite_eq_right (fun h => k h.2)]
      omega
  · have a := mono y (x - 1) (by omega)
    have b := mono (x - 1) x (by omega)
    have c := mono (y - 1) y (by omega)
    rw [ite_eq_right (by omega)]
    omega

open Classical in
/-- The density of the excess joins equal labels in `L`. -/
theorem raw_excess (w : Wt L φ ψ) (hP : IsCut X Y P) (hQ : IsCut X Y Q) {e c : ℤ} (he : IsE X Y e) (hc : IsE X Y c) :
    raw (excess φ ψ P Q) e c = if label P e = label Q c ∧ label P e ∈ L then 1 else 0 := by
  have kx := kink (f := φ) (A := fun x => (false, x) ∈ L) w.inX w.outX (P e) (Q c)
  have ky := kink (f := ψ) (A := fun y => (true, y) ∈ L) w.inY w.outY (P e + e + 1) (Q c + c + 1)
  have r₁ : P e + e + 1 - 1 = P e + e := by ring
  have r₂ : Q c + c + 1 - 1 = Q c + c := by ring
  rw [r₁, r₂] at ky
  rcases hP.step e he.1 he.2 with a | a <;> rcases hQ.step c hc.1 hc.2 with b | b
  · have la : label P e = (true, P e + e + 1) := by simp [label, a]
    have lb : label Q c = (true, Q c + c + 1) := by simp [label, b]
    have r₃ : P e + (e + 1) = P e + e + 1 := by ring
    have r₄ : Q c + (c + 1) = Q c + c + 1 := by ring
    rw [la, lb]
    simp only [raw, excess, a, b, Prod.mk.injEq, true_and, r₃, r₄]
    rw [← ky]
    ring
  · have la : label P e = (true, P e + e + 1) := by simp [label, a]
    have lb : label Q c = (false, Q c) := by simp [label, b]
    have r₄ : Q c - 1 + (c + 1) = Q c + c := by ring
    rw [la, lb]
    simp only [raw, excess, a, b, Prod.mk.injEq, Bool.true_eq_false, false_and, ite_false, r₄]
    ring
  · have la : label P e = (false, P e) := by simp [label, a]
    have lb : label Q c = (true, Q c + c + 1) := by simp [label, b]
    have r₃ : P e - 1 + (e + 1) = P e + e := by ring
    rw [la, lb]
    simp only [raw, excess, a, b, Prod.mk.injEq, Bool.false_eq_true, false_and, ite_false, r₃]
    ring
  · have la : label P e = (false, P e) := by simp [label, a]
    have lb : label Q c = (false, Q c) := by simp [label, b]
    have r₃ : P e - 1 + (e + 1) = P e + e := by ring
    have r₄ : Q c - 1 + (c + 1) = Q c + c := by ring
    rw [la, lb]
    simp only [raw, excess, a, b, Prod.mk.injEq, true_and, r₃, r₄]
    rw [← kx]
    ring

theorem mem_labels {l : Bool × ℤ} : l ∈ labels Z ↔ ∃ z ∈ Z, l = (false, z.1) ∨ l = (true, z.2) := by
  simp only [labels, Finset.mem_union, List.mem_toFinset, List.mem_map]
  constructor
  · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    exacts [⟨z, hz, Or.inl rfl⟩, ⟨z, hz, Or.inr rfl⟩]
  · rintro ⟨z, hz, rfl | rfl⟩
    exacts [Or.inl ⟨z, hz, rfl⟩, Or.inr ⟨z, hz, rfl⟩]

private theorem score_congr {p q p' q' : Point} (h : ∀ z ∈ Z, (Dom p z ∧ z ≤ q) ↔ (Dom p' z ∧ z ≤ q')) : score Z p q = score Z p' q' := by
  unfold score
  rw [List.filter_congr (q := interior p' q')]
  intro z hz
  have := h z hz
  simp only [Dom, Prod.le_def] at this
  simp only [WaveLIS.interior, decide_eq_decide]
  tauto

/-- A step of the row across a coordinate without a point changes no score. -/
theorem row_free (hP : IsCut X Y P) {e : ℤ} (he : IsE X Y e) (h : label P e ∉ labels Z) (q : Point) :
    score Z (vertex P (e + 1)) q = score Z (vertex P e) q := by
  apply score_congr
  intro z hz
  have h₁ : label P e ≠ (false, z.1) := fun k => h (mem_labels.mpr ⟨z, hz, Or.inl k⟩)
  have h₂ : label P e ≠ (true, z.2) := fun k => h (mem_labels.mpr ⟨z, hz, Or.inr k⟩)
  apply and_congr_left'
  rcases hP.step e he.1 he.2 with a | a
  · have : P e + e + 1 ≠ z.2 := by simpa [label, a] using h₂
    simp only [Dom, vertex, a]
    omega
  · have : P e ≠ z.1 := by simpa [label, a] using h₁
    simp only [Dom, vertex, a]
    omega

/-- A step of the column across a coordinate without a point changes no score. -/
theorem col_free (hQ : IsCut X Y Q) {c : ℤ} (hc : IsE X Y c) (h : label Q c ∉ labels Z) (p : Point) :
    score Z p (vertex Q (c + 1)) = score Z p (vertex Q c) := by
  apply score_congr
  intro z hz
  have h₁ : label Q c ≠ (false, z.1) := fun k => h (mem_labels.mpr ⟨z, hz, Or.inl k⟩)
  have h₂ : label Q c ≠ (true, z.2) := fun k => h (mem_labels.mpr ⟨z, hz, Or.inr k⟩)
  apply and_congr_right'
  rcases hQ.step c hc.1 hc.2 with a | a
  · have : Q c + c + 1 ≠ z.2 := by simpa [label, a] using h₂
    simp only [Prod.le_def, vertex, a]
    omega
  · have : Q c ≠ z.1 := by simpa [label, a] using h₁
    simp only [Prod.le_def, vertex, a]
    omega

/-- Where one of the two labels has no point, the scores have no density. -/
theorem raw_score_free (hP : IsCut X Y P) (hQ : IsCut X Y Q) {e c : ℤ} (he : IsE X Y e) (hc : IsE X Y c)
    (h : label P e ∉ labels Z ∨ label Q c ∉ labels Z) : raw (fun s t => score Z (vertex P s) (vertex Q t)) e c = 0 := by
  unfold raw
  rcases h with h | h
  · simp only [row_free hP he h]; ring
  · simp only [col_free hQ hc h]; ring

open Classical in
theorem raw_label (w : Wt L φ ψ) (hP : IsCut X Y P) (hQ : IsCut X Y Q) {e c : ℤ} (he : IsE X Y e) (hc : IsE X Y c)
    (h : label P e ∉ labels Z ∨ label Q c ∉ labels Z) :
    raw (wmat φ ψ P Q Z) e c = if label P e = label Q c ∧ label P e ∈ L then 1 else 0 := by
  rw [wmat_split, raw_score_free hP hQ he hc h, raw_excess w hP hQ he hc, zero_add]

theorem mem_edges {e : ℤ} : e ∈ Finset.Ico (-X) Y ↔ IsE X Y e := Finset.mem_Ico

end K1

end DynLIS.CubeBlock
