module

public import RangeLIS.CubeBlock.GridAnt
public import RangeLIS.CubeBlock.GridLine
public import RangeLIS.CubeBlock.StripPatch
public import RangeLIS.CubeBlock.StripIdx

/-!
# Entries of a node from its children (`Halves`, `node_max`)

A node with the points `N` is halved at the position `d`. For a source `u` and a target `v`:
* if `v` is not right of `d`, or `u` not left of it, the score of `N` is the score of one half (`score_left`, `score_right`);
* otherwise it is the maximum over the keys `k` between `u` and `v` of the score of the left half from `u` to `(X, k)` plus the score of the
  right half from `(0, k)` to `v` (`split_line`, from `split_vertical`). These are entries of `mat P top` and `mat bot Q`.

`Halves` collects what the two factors satisfy: unit steps, Monge, and the key `K` between all sources and all targets of the box. From it follow the
hypotheses of `SideStmt` above `K` (`Halves.upper`) and, with both axes reversed, below `K` (`Halves.lower`); the larger one of the two
maxima is the entry (`node_max`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K6

open DynLIS.CubeOuter RangeLIS RangeLIS.Steps WaveLIS DirectLIS

variable {X Y : ℤ} {P Q : ℤ → ℤ} {N : Grid} {κ n : ℕ}

/-! ### Scores of the halves -/

theorem score_filter {f : Point → Bool} {p q p' q' : Point}
    (h : ∀ w ∈ N, (f w = true ∧ p.1 < w.1 ∧ p.2 < w.2 ∧ w.1 ≤ q.1 ∧ w.2 ≤ q.2) ↔ p'.1 < w.1 ∧ p'.2 < w.2 ∧ w.1 ≤ q'.1 ∧ w.2 ≤ q'.2) :
    score (N.filter f) p q = score N p' q' := by
  unfold score
  rw [List.filter_filter]
  congr 3
  refine List.filter_congr fun w hw => ?_
  rw [Bool.eq_iff_iff, Bool.and_eq_true, and_comm]
  unfold WaveLIS.interior
  rw [decide_eq_true_eq, decide_eq_true_eq]
  exact h w hw

/-- The points of the node `(l, r]`. -/
def pts (l r : ℤ) (Z : Grid) : Grid := Z.filter fun z => decide (l < z.1 ∧ z.1 ≤ r)

theorem mem_pts {l r : ℤ} {Z : Grid} {z : Point} : z ∈ pts l r Z ↔ z ∈ Z ∧ l < z.1 ∧ z.1 ≤ r := by simp [pts]

theorem pts_pts {l r l' r' : ℤ} {Z : Grid} (hl : l ≤ l') (hr : r' ≤ r) : pts l' r' (pts l r Z) = pts l' r' Z := by
  unfold pts
  rw [List.filter_filter]
  refine List.filter_congr fun z _ => ?_
  rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

theorem inGrid_pts {l r : ℤ} {Z : Grid} (h : InGrid X Y Z) : InGrid X Y (pts l r Z) := K1.InGrid.filter h _

variable {l r d : ℤ}

theorem score_left {Z : Grid} (h : d ≤ r) {u v : Point} (hv : v.1 ≤ d) : score (pts l r Z) u v = score (pts l d Z) u v := by
  rw [← pts_pts le_rfl h]
  refine (score_filter fun w hw => ?_).symm
  have := (mem_pts.1 hw).2
  simp only [decide_eq_true_eq]; omega

theorem score_right {Z : Grid} (h : l ≤ d) {u v : Point} (hu : d ≤ u.1) : score (pts l r Z) u v = score (pts d r Z) u v := by
  rw [← pts_pts h le_rfl]
  refine (score_filter fun w hw => ?_).symm
  have := (mem_pts.1 hw).2
  simp only [decide_eq_true_eq]; omega

theorem split_line {Z : Grid} (hZ : InGrid X Y Z) (hl : l ≤ d) (hr : d ≤ r) {u v : Point} (uv : u ≤ v) (hu : u.1 ≤ d) (hv : d ≤ v.1) :
    (∀ k, u.2 ≤ k → k ≤ v.2 → score (pts l d Z) u (X, k) + score (pts d r Z) (0, k) v ≤ score (pts l r Z) u v) ∧
      ∃ k, u.2 ≤ k ∧ k ≤ v.2 ∧ score (pts l d Z) u (X, k) + score (pts d r Z) (0, k) v = score (pts l r Z) u v := by
  have hS := (inGrid_pts (l := l) (r := r) hZ).sorted
  have e1 : ∀ k, score (pts l d Z) u (X, k) = score (pts l r Z) u (d, k) := fun k => by
    rw [← pts_pts le_rfl hr]
    refine score_filter fun w hw => ?_
    have := mem_pts.1 hw; have b := hZ.box w this.1
    simp only [decide_eq_true_eq]; omega
  have e2 : ∀ k, score (pts d r Z) (0, k) v = score (pts l r Z) (d, k) v := fun k => by
    rw [← pts_pts hl le_rfl]
    refine score_filter fun w hw => ?_
    have := mem_pts.1 hw; have b := hZ.box w this.1
    simp only [decide_eq_true_eq]; omega
  refine ⟨fun k h1 h2 => ?_, ?_⟩
  · rw [e1, e2]; exact score_join hS ⟨hu, h1⟩ ⟨hv, h2⟩
  · obtain ⟨C, hC, e⟩ := realize hS u v
    obtain ⟨g1, g2, g3⟩ := split_vertical hS hC e uv d hu hv
    refine ⟨(witness C u d).2, g1.2, g2.2, ?_⟩
    rw [e1, e2, g3]; rfl

/-! ### Unit steps of a score -/

theorem score_key_up (hN : Sorted N) (u : Point) (x k : ℤ) :
    score N u (x, k) ≤ score N u (x, k + 1) ∧ score N u (x, k + 1) ≤ score N u (x, k) + 1 := by
  constructor
  · exact K1.score_mono hN fun w _ a b => ⟨a, b.1, by have := b.2; simp only at this ⊢; omega⟩
  · have := K1.lipY hN K1.wt_id (K1.inside_univ _) u (x, k + 1) (show k ≤ k + 1 by omega)
    rw [K1.score_zero (p := (u.1, k + 1)) (q := (x, k + 1)) (fun h => lt_irrefl _ h.2)] at this
    simp only [id] at this; omega

theorem score_le_lis (N : Grid) (u v : Point) : score N u v ≤ (lis (N.map Prod.snd) : ℤ) := by
  unfold score
  exact_mod_cast DynLIS.lis_mono (List.filter_sublist.map _)

/-! ### Reading a kernel -/

theorem mat_nil (P Q : ℤ → ℤ) (s t : ℤ) : mat P Q [] s t = - max 0 (P s - Q t) - max 0 (P s + s - (Q t + t)) := by
  have : between P Q [] = [] := rfl
  rw [mat, this, K1.ext_eq]
  unfold K1.wext
  have z : score [] (vertex P s) (vertex Q t) = 0 := rfl
  rw [z]; simp only [id, vertex]; ring

variable {δ : Type} {O : DomOps δ} {invD : ℕ → δ → (ℤ → ℤ → ℤ) → Prop} {D : Price}

/-- The kernel of the points `N` from `P` to `Q`. -/
def KInv (invD : ℕ → δ → (ℤ → ℤ → ℤ) → Prop) (n : ℕ) (X Y : ℤ) (P Q : ℤ → ℤ) (N : Grid) : Option δ → Prop
  | none => N = []
  | some w => Holds invD n X Y (mat P Q N) (mat P Q []) w

theorem kread_spec (hO : DomGood O invD D) (hn : X + Y ≤ n) (hX : 0 ≤ X) (hY : 0 ≤ Y) {p q : Eye} (hp : Reads P p κ) (hq : Reads Q q κ) {w : Option δ}
    (hw : KInv invD n X Y P Q N w) {s t : ℤ} (hs : IsV X Y s) (ht : IsV X Y t) : Sees (kread O p q w) (mat P Q N) (2 * κ + D.unit n 0) s t := by
  have h1 := hp s; have h2 := hq t
  unfold IsV at hs ht
  have c1 := h1.2; have c2 := h2.2
  match w with
  | none =>
    have hw : N = [] := hw
    subst hw
    refine ⟨?_, ?_⟩
    · simp only [kread, val_bind, val_pure, h1.1, h2.1, mat_nil]
    · simp only [kread, cost_bind, cost_pure]; omega
  | some w =>
    obtain ⟨F, hF, eF⟩ := hw
    obtain ⟨g1, g2⟩ := ((hO n).2 w F hF).2 s t ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    refine ⟨?_, ?_⟩
    · simp only [kread, val_bind, val_pure, h1.1, h2.1, g1, eF s t hs ht, mat_nil]; ring
    · simp only [kread, cost_bind, cost_pure]; omega

/-! ### The two factors -/

/-- The factors `C`, `U` of a node for the sources `r₀ … r₁` (keys `u s`) and the targets `s₀ … s₁` (keys `v t`); `K` lies between them. -/
structure Halves (Y : ℤ) (C U : ℤ → ℤ → ℤ) (u v : ℤ → ℤ) (r₀ r₁ s₀ s₁ K : ℤ) : Prop where
  key : 0 ≤ K ∧ K ≤ Y
  src : ∀ s, r₀ ≤ s → s ≤ r₁ → 0 ≤ u s ∧ u s ≤ K
  tgt : ∀ t, s₀ ≤ t → t ≤ s₁ → K ≤ v t ∧ v t ≤ Y
  srcM : ∀ s s', r₀ ≤ s → s ≤ s' → s' ≤ r₁ → u s ≤ u s'
  tgtM : ∀ t t', s₀ ≤ t → t ≤ t' → t' ≤ s₁ → v t ≤ v t'
  stepC : ∀ s k, r₀ ≤ s → s ≤ r₁ → u s ≤ k → k < Y → C s k ≤ C s (k + 1) ∧ C s (k + 1) ≤ C s k + 1
  stepU : ∀ k t, s₀ ≤ t → t ≤ s₁ → 0 ≤ k → k < v t → U (k + 1) t ≤ U k t ∧ U k t ≤ U (k + 1) t + 1
  mongeC : ∀ s s' k k', r₀ ≤ s → s ≤ s' → s' ≤ r₁ → 0 ≤ k → k ≤ k' → k' ≤ Y → C s k' + C s' k ≤ C s k + C s' k'
  mongeU : ∀ k k' t t', s₀ ≤ t → t ≤ t' → t' ≤ s₁ → 0 ≤ k → k ≤ k' → k' ≤ Y → U k t' + U k' t ≤ U k t + U k' t'

variable {C U : ℤ → ℤ → ℤ} {u v : ℤ → ℤ} {r₀ r₁ s₀ s₁ K : ℤ}

theorem Halves.upper (H : Halves Y C U u v r₀ r₁ s₀ s₁ K) {a c : ℤ} (ha : r₀ ≤ a) (hc : c ≤ s₁) :
    SideHyp C U (fun k t => k ≤ v t) K Y a r₁ s₀ c := by
  have hk := H.key
  refine ⟨fun s k h1 h2 h3 h4 => H.stepC s k (by omega) h2 (by have := H.src s (by omega) h2; omega) h4, fun s s' k h1 h2 h3 h4 h5 => ?_,
    fun k t h1 h2 h3 h4 h5 => ⟨by omega, (H.stepU k t h3 (by omega) (by omega) (by omega)).1⟩, fun k k' t t' h1 h2 h3 h4 h5 h6 h7 => ⟨?_, ?_⟩,
    fun t h1 h2 => (H.tgt t h1 (by omega)).1⟩
  · have := H.mongeC s s' k (k + 1) (by omega) h2 h3 (by omega) (by omega) (by omega); omega
  · have := H.tgtM t t' h4 h5 (by omega); omega
  · have := H.mongeU k k' t t' h4 h5 (by omega) (by omega) h2 h3; omega

theorem Halves.lower (H : Halves Y C U u v r₀ r₁ s₀ s₁ K) {a c : ℤ} (ha : r₀ ≤ a) (hc : c ≤ s₁) :
    SideHyp (fun t k => U (-k) (-t)) (fun k s => C (-s) (-k)) (fun k s => u (-s) ≤ -k) (-K) 0 (-c) (-s₀) (-r₁) (-a) := by
  have hk := H.key
  refine ⟨fun s k h1 h2 h3 h4 => ?_, fun s s' k h1 h2 h3 h4 h5 => ?_, fun k t h1 h2 h3 h4 h5 => ⟨by omega, ?_⟩,
    fun k k' t t' h1 h2 h3 h4 h5 h6 h7 => ⟨?_, ?_⟩, fun t h1 h2 => ?_⟩
  · have := H.stepU (-(k + 1)) (-s) (by omega) (by omega) (by omega) (by have := H.tgt (-s) (by omega) (by omega); omega)
    rwa [show -(k + 1) + 1 = -k by ring] at this
  · have := H.mongeU (-(k + 1)) (-k) (-s') (-s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  · have := H.stepC (-t) (-(k + 1)) (by omega) (by omega) h5 (by omega)
    rw [show -(k + 1) + 1 = -k by ring] at this
    exact this.1
  · have := H.srcM (-t') (-t) (by omega) (by omega) (by omega); omega
  · have := H.mongeC (-t') (-t) (-k') (-k) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  · have := H.src (-t) (by omega) (by omega); omega

/-- The larger one of the two sides is the maximum over all keys between source and target. -/
theorem node_max (H : Halves Y C U u v r₀ r₁ s₀ s₁ K) {s t x y m : ℤ} (hs : r₀ ≤ s) (hs' : s ≤ r₁) (ht : s₀ ≤ t) (ht' : t ≤ s₁)
    (hx : IsMaxAt C U (fun k t => k ≤ v t) K Y s t x) (hy : IsMaxAt (fun t k => U (-k) (-t)) (fun k s => C (-s) (-k)) (fun k s => u (-s) ≤ -k)
      (-K) 0 (-t) (-s) y)
    (up : ∀ k, u s ≤ k → k ≤ v t → C s k + U k t ≤ m) (at' : ∃ k, u s ≤ k ∧ k ≤ v t ∧ C s k + U k t = m) : max x y = m := by
  have h1 := H.src s hs hs'; have h2 := H.tgt t ht ht'; have h3 := H.key
  obtain ⟨⟨k₁, a1, a2, a3, a4⟩, a5⟩ := hx
  obtain ⟨⟨k₂, b1, b2, b3, b4⟩, b5⟩ := hy
  simp only [neg_neg] at b3 b4 b5
  apply le_antisymm
  · refine max_le ?_ ?_
    · rw [← a4]; exact up k₁ (by omega) a3
    · rw [← b4, add_comm]; exact up (-k₂) b3 (by omega)
  · obtain ⟨k, c1, c2, c3⟩ := at'
    rw [← c3]
    rcases le_total K k with g | g
    · exact (a5 k g (by omega) c2).trans (le_max_left _ _)
    · have := b5 (-k) (by omega) (by omega) (by rw [neg_neg]; exact c1)
      rw [neg_neg, add_comm] at this
      exact this.trans (le_max_right _ _)

end DynLIS.CubeBlock.K6
