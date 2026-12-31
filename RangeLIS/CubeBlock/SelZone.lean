module

public import RangeLIS.CubeBlock.SelSource

/-!
# The shared selector: what one point more or less changes

`Zone S' S z`: the states before and after. The matrix differs only at rows below `z` and columns above it (`ToggleStmt`). `Edges S z d`: the rows
below `z` are `d.x + 1 … d.y`, the columns above it `d.c₁ … d.c₂`; so `d.x` and `d.y` are the two row edges of `z`, and a stretch that is not
`hot` has all its rows below `z` or none (`Edges.cases`).
* `Zone.still`: a stretch that is not hot and has no moved cell is as before: its rows differ by the same amounts (sum of the density).
* `Zone.moved_inside`: not hot, but with a moved cell: all its rows are below `z`. `Zone.not_flat`: and it is not a flat stretch.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.multiGoal false

namespace DynLIS.CubeBlock.K5

open WaveLIS DirectLIS CubeOuter RangeLIS RangeLIS.Steps K3

variable {S S' : Shelf} {n κ : ℕ} {o : Eyes} {g : Base} {a b : ℤ} {z : Point} {d : Edit}

structure Zone (S' S : Shelf) (z : Point) : Prop where
  same : Same S' S
  f : S.f = S'.f
  grid : InGrid S.X S.Y S.Z ∧ between S.P S.Q S.Z = S.Z
  grid' : InGrid S.X S.Y S'.Z ∧ between S.P S.Q S'.Z = S'.Z
  box : 1 ≤ z.1 ∧ z.1 ≤ S.X ∧ 1 ≤ z.2 ∧ z.2 ≤ S.Y
  inside : Past S.P z ∧ ¬ Past S.Q z
  labs : ∀ x, x ∈ labels S.Z → x ∈ labels S'.Z ∨ x = (false, z.1) ∨ x = (true, z.2)
  change : ∀ s t, IsV S.X S.Y s → IsV S.X S.Y t → mat S.P S.Q S.Z s t ≠ mat S.P S.Q S'.Z s t → DynLIS.Dom (vertex S.P s) z ∧ z ≤ vertex S.Q t

theorem mem_labels {Z : Grid} {x : Bool × ℤ} : x ∈ labels Z ↔ ∃ w ∈ Z, x = (false, w.1) ∨ x = (true, w.2) := by
  simp only [labels, Finset.mem_union, List.mem_toFinset, List.mem_map]
  constructor
  · rintro (⟨w, h, e⟩ | ⟨w, h, e⟩)
    · exact ⟨w, h, .inl e.symm⟩
    · exact ⟨w, h, .inr e.symm⟩
  · rintro ⟨w, h, e | e⟩
    · exact .inl ⟨w, h, e.symm⟩
    · exact .inr ⟨w, h, e.symm⟩

theorem zone_of (hT : ToggleStmt) (hS : S.Good n) (hS' : S'.Good n) (hE : Same S' S) (hf : S.f = S'.f) (hF : Flip S'.Z S.Z z)
    (hk : 0 < S.src.length) : Zone S' S z := by
  have g := good_grid hS hk
  have g' := good_grid hS' (by rw [hE.src]; exact hk)
  rw [hE.X, hE.Y, hE.P, hE.Q] at g'
  have put : ∀ Z Z' : Grid, InGrid S.X S.Y Z' → between S.P S.Q Z' = Z' → z ∈ Z' → Z = Z'.erase z → (Past S.P z ∧ ¬ Past S.Q z) ∧
      (1 ≤ z.1 ∧ z.1 ≤ S.X ∧ 1 ≤ z.2 ∧ z.2 ≤ S.Y) ∧ (∀ s t, IsV S.X S.Y s → IsV S.X S.Y t → mat S.P S.Q Z' s t ≠ mat S.P S.Q Z s t →
        DynLIS.Dom (vertex S.P s) z ∧ z ≤ vertex S.Q t) := by
    intro Z Z' h1 h2 h3 h4
    have h5 := h3
    rw [← h2, between, List.mem_filter, decide_eq_true_eq] at h5
    exact ⟨h5.2, h1.box z h3, fun s t hs ht => ((hT S.X S.Y S.P S.Q Z Z' z h1 h3 h4 hS.cutP hS.cutQ hS.under h5.2.1 h5.2.2).1 s t hs ht).2⟩
  rcases hF with ⟨_, h2, h3⟩ | ⟨h2, h3⟩
  · obtain ⟨p1, p2, p3⟩ := put _ _ g.1 g.2 h2 h3
    refine ⟨hE, hf, g, g', p2, p1, fun x hx => ?_, p3⟩
    obtain ⟨w, hw, e⟩ := mem_labels.1 hx
    by_cases hwz : w = z
    · subst hwz; exact .inr e
    · exact .inl (mem_labels.2 ⟨w, by rw [h3]; exact (List.mem_erase_of_ne hwz).2 hw, e⟩)
  · obtain ⟨p1, p2, p3⟩ := put _ _ g'.1 g'.2 h2 h3
    refine ⟨hE, hf, g, g', p2, p1, fun x hx => ?_, fun s t hs ht h => p3 s t hs ht h.symm⟩
    obtain ⟨w, hw, e⟩ := mem_labels.1 hx
    exact .inl (mem_labels.2 ⟨w, List.mem_of_mem_erase (h3 ▸ hw), e⟩)

/-! ### The place of the point -/

structure Edges (S : Shelf) (z : Point) (d : Edit) : Prop where
  row : ∀ w, IsV S.X S.Y w → (S.P w < z.1 ↔ d.x < w) ∧ (S.P w + w < z.2 ↔ w ≤ d.y)
  col : ∀ t, IsV S.X S.Y t → (z ≤ vertex S.Q t ↔ d.c₁ ≤ t ∧ t ≤ d.c₂)
  range : -S.X ≤ d.c₁ ∧ d.c₁ ≤ d.c₂ ∧ d.c₂ ≤ S.Y

theorem Edges.dom (h : Edges S z d) {w : ℤ} (hw : IsV S.X S.Y w) : DynLIS.Dom (vertex S.P w) z ↔ d.x < w ∧ w ≤ d.y := by
  rw [← (h.row w hw).1, ← (h.row w hw).2]; rfl

theorem locate_does (hU : Use S n κ o g) (hz : Zone S' S z) :
    Does (locate o g z) (4 * (lg g.N * (κ + 1) + 1)) (Edges S z) := by
  have hw := hU.wide
  have cP := hU.good.cutP; have cQ := hU.good.cutQ
  have rP : ∀ w, Does (o.P w) κ (· = S.P w) := hU.see.1
  have rQ : ∀ w, Does (o.Q w) κ (· = S.Q w) := hU.see.2.1
  have hb := hz.box
  have f1 := first_does (N := g.N) (κ := κ) (lo := -S.X) (hi := S.Y) (p := fun w => do let p ← o.P w; return decide (p < z.1))
    (G := fun w => S.P w < z.1) (by omega) (by omega)
    (fun w _ _ => ((rP w).imp (Q' := fun p => (decide (p < z.1) = true ↔ S.P w < z.1)) (by rintro _ rfl; simp)).out)
    (fun u w h1 h2 h3 h4 => by have := cut_mono cP h1 h2 h3; omega)
  have f2 := last_does (N := g.N) (κ := κ) (lo := -S.X) (hi := S.Y) (p := fun w => do let p ← o.P w; return decide (p + w < z.2))
    (G := fun w => S.P w + w < z.2) (by omega) (by omega)
    (fun w _ _ => ((rP w).imp (Q' := fun p => (decide (p + w < z.2) = true ↔ S.P w + w < z.2)) (by rintro _ rfl; simp)).out)
    (fun u w h1 h2 h3 h4 => by have := cut_mono cP h1 h2 h3; omega)
  have f3 := first_does (N := g.N) (κ := κ) (lo := -S.X) (hi := S.Y) (p := fun t => do let q ← o.Q t; return decide (z.2 ≤ q + t))
    (G := fun t => z.2 ≤ S.Q t + t) (by omega) (by omega)
    (fun t _ _ => ((rQ t).imp (Q' := fun q => (decide (z.2 ≤ q + t) = true ↔ z.2 ≤ S.Q t + t)) (by rintro _ rfl; simp)).out)
    (fun u w h1 h2 h3 h4 => by have := cut_mono cQ h1 h2 h3; omega)
  have f4 := last_does (N := g.N) (κ := κ) (lo := -S.X) (hi := S.Y) (p := fun t => do let q ← o.Q t; return decide (z.1 ≤ q))
    (G := fun t => z.1 ≤ S.Q t) (by omega) (by omega)
    (fun t _ _ => ((rQ t).imp (Q' := fun q => (decide (z.1 ≤ q) = true ↔ z.1 ≤ S.Q t)) (by rintro _ rfl; simp)).out)
    (fun u w h1 h2 h3 h4 => by have := cut_mono cQ h1 h2 h3; omega)
  unfold locate
  rw [hU.fits.X, hU.fits.Y]
  apply Does.le
  · step f1 with x ⟨x1, x2, x3⟩
    step f2 with y ⟨y1, y2, y3⟩
    step f3 with c₁ ⟨c1, c2, c3⟩
    refine Does.out (f4.imp fun c₂ ⟨d1, d2, d3⟩ => ⟨fun w hw => ?_, fun t ht => ?_, ?_⟩)
    · rw [← x3 w hw.1 hw.2, ← y3 w hw.1 hw.2]; exact ⟨by dsimp only; omega, Iff.rfl⟩
    · rw [c3 t ht.1 ht.2, d3 t ht.1 ht.2, Prod.le_def]; exact and_comm
    · -- the vertex of the upper cut on the diagonal of `z`
      have h := hz.inside.2
      simp only [Past, not_lt] at h
      have e1 := (c3 (z.2 - z.1) (by omega) (by omega)).2 (by omega)
      have e2 := (d3 (z.2 - z.1) (by omega) (by omega)).2 h
      exact ⟨c1, e1.trans e2, d2⟩
  · omega

/-- A stretch without a row edge of `z` inside has all its rows below `z`, or none. -/
theorem Edges.cases (h : Edges S z d) (ha : -S.X ≤ a) (hb : b ≤ S.Y) (hc : ¬ hot d.x d.y a b = true) :
    (∀ w, a ≤ w → w ≤ b → DynLIS.Dom (vertex S.P w) z) ∨ ∀ w, a ≤ w → w ≤ b → ¬ DynLIS.Dom (vertex S.P w) z := by
  simp only [hot, decide_eq_true_eq] at hc
  by_cases h1 : d.x < a ∧ b ≤ d.y
  · exact .inl fun w w1 w2 => (h.dom ⟨by omega, by omega⟩).2 (by omega)
  · exact .inr fun w w1 w2 => by rw [h.dom ⟨by omega, by omega⟩]; omega

theorem Edges.lab (h : Edges S z d) (hP : IsCut S.X S.Y S.P) (ha : -S.X ≤ a) (hb : b ≤ S.Y) (hc : ¬ hot d.x d.y a b = true) {e : ℤ} (h1 : a ≤ e)
    (h2 : e < b) : label S.P e ≠ (false, z.1) ∧ label S.P e ≠ (true, z.2) := by
  simp only [hot, decide_eq_true_eq] at hc
  have r1 := h.row e ⟨by omega, by omega⟩
  have r2 := h.row (e + 1) ⟨by omega, by omega⟩
  have c := cut_mono hP (s := e) (t := e + 1) (by omega) (by omega) (by omega)
  unfold label
  split_ifs with x <;> simp only [ne_eq, Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true, true_and, and_true] <;> omega

/-! ### Stretches that are not hot -/

/-- The moved cells of the row edges inside `a … b`. -/
def Moved (S' S : Shelf) (mv : List (ℤ × ℤ × ℤ)) (a b : ℤ) : Prop := ∀ e c c', (e, c, c') ∈ mv ↔ (a ≤ e ∧ e < b) ∧ IsE S.X S.Y c ∧ IsE S.X S.Y c' ∧
  c ≠ c' ∧ raw (mat S.P S.Q S'.Z) e c = 1 ∧ raw (mat S.P S.Q S.Z) e c' = 1

theorem Zone.first (hz : Zone S' S z) (hQ : IsCut S.X S.Y S.Q) {s : ℤ} (hs : IsV S.X S.Y s) :
    mat S.P S.Q S.Z s (-S.X) = mat S.P S.Q S'.Z s (-S.X) := by
  by_contra h
  have := (hz.change s (-S.X) hs ⟨le_rfl, hs.1.trans hs.2⟩ h).2.2
  simp only [vertex, hQ.first] at this
  have := hz.box; omega

/-- Without a moved cell on an edge its two rows changed by the same amount. -/
theorem Zone.unmoved (hz : Zone S' S z) (h1 : UnitStmt) (hS : S.Good n) {e : ℤ} (he : IsE S.X S.Y e)
    (hm : ∀ c c', IsE S.X S.Y c → IsE S.X S.Y c' → raw (mat S.P S.Q S'.Z) e c = 1 → raw (mat S.P S.Q S.Z) e c' = 1 → c = c') {t : ℤ}
    (ht : IsV S.X S.Y t) : mat S.P S.Q S.Z (e + 1) t - mat S.P S.Q S.Z e t = mat S.P S.Q S'.Z (e + 1) t - mat S.P S.Q S'.Z e t := by
  obtain ⟨u1, u2, -⟩ := h1 S.X S.Y S.P S.Q S.Z hz.grid.1 hS.cutP hS.cutQ hS.under
  obtain ⟨v1, v2, -⟩ := h1 S.X S.Y S.P S.Q S'.Z hz.grid'.1 hS.cutP hS.cutQ hS.under
  obtain ⟨ht1, ht2⟩ := ht
  induction t, ht1 using Int.leInduction with
  | base => rw [hz.first hS.cutQ ⟨he.1, he.2.le⟩, hz.first hS.cutQ ⟨by have := he.1; omega, he.2⟩]
  | succ t ht ih =>
    have := ih (by omega)
    have hc : IsE S.X S.Y t := ⟨ht, by omega⟩
    have hr : raw (mat S.P S.Q S.Z) e t = raw (mat S.P S.Q S'.Z) e t := by
      obtain ⟨c, ⟨c1, c2⟩, _⟩ := u2 e he
      obtain ⟨c', ⟨c1', c2'⟩, _⟩ := v2 e he
      rcases u1 e t he hc with h | h <;> rcases v1 e t he hc with h' | h'
      · rw [h, h']
      · rw [hm t c hc c1 h' c2, c2] at h; omega
      · rw [← hm c' t c1' hc c2' h, c2'] at h'; omega
      · rw [h, h']
    simp only [raw] at hr
    omega

theorem Zone.still (hz : Zone S' S z) (h1 : UnitStmt) (hS : S.Good n) (hd : Edges S z d) (ha : -S.X ≤ a) (hb : b ≤ S.Y)
    (hc : ¬ hot d.x d.y a b = true) (hm : Moved S' S [] a b) : Still S' S a b := by
  refine ⟨fun e h1 h2 h3 h4 => ?_, fun i p t w w' _ ht w1 w2 w3 hs => ?_⟩
  · have := hd.lab hS.cutP ha hb hc h1 h2
    rcases hz.labs _ h4 with h | h | h
    · exact h3 h
    · exact this.1 h
    · exact this.2 h
  · clear hs
    simp only [val, hz.f, hz.same.P, hz.same.Q]
    suffices mat S.P S.Q S.Z w' t - mat S.P S.Q S.Z w t = mat S.P S.Q S'.Z w' t - mat S.P S.Q S'.Z w t by omega
    induction w', w2 using Int.leInduction with
    | base => ring
    | succ e he ih =>
      have := ih (by omega)
      have := hz.unmoved h1 hS (e := e) ⟨by omega, by omega⟩ (fun c c' h2 h3 h4 h5 => by
        by_contra h6; exact absurd ((hm e c c').2 ⟨⟨by omega, by omega⟩, h2, h3, h6, h4, h5⟩) (by simp)) ht
      omega

/-- With a moved cell but without a row edge of `z` a stretch is below `z`. -/
theorem Zone.moved_inside (hz : Zone S' S z) (h1 : UnitStmt) (hS : S.Good n) (hd : Edges S z d) (ha : -S.X ≤ a) (hb : b ≤ S.Y)
    (hc : ¬ hot d.x d.y a b = true) {mv : List (ℤ × ℤ × ℤ)} (hm : Moved S' S mv a b) (h0 : mv ≠ []) {w : ℤ} (w1 : a ≤ w) (w2 : w ≤ b) :
    DynLIS.Dom (vertex S.P w) z := by
  obtain ⟨⟨e, c, c'⟩, hx⟩ := List.exists_mem_of_ne_nil _ h0
  obtain ⟨⟨e1, e2⟩, h2, h3, h4, h5, h6⟩ := (hm e c c').1 hx
  refine (hd.cases ha hb hc).elim (fun h => h w w1 w2) fun h => ?_
  have eq : ∀ s t, a ≤ s → s ≤ b → IsV S.X S.Y t → mat S.P S.Q S.Z s t = mat S.P S.Q S'.Z s t := fun s t s1 s2 ht => by
    by_contra h7; exact h s s1 s2 (hz.change s t ⟨by omega, by omega⟩ ht h7).1
  have hv : IsV S.X S.Y c ∧ IsV S.X S.Y (c + 1) := ⟨⟨h2.1, h2.2.le⟩, by have := h2.1; omega, h2.2⟩
  have h7 : raw (mat S.P S.Q S.Z) e c = 1 := by
    rw [← h5]; simp only [raw]
    rw [eq _ _ (by omega) (by omega) hv.2, eq _ _ e1 (by omega) hv.1, eq _ _ e1 (by omega) hv.2, eq _ _ (by omega) (by omega) hv.1]
  obtain ⟨_, _, u⟩ := (h1 S.X S.Y S.P S.Q S.Z hz.grid.1 hS.cutP hS.cutQ hS.under).2.1 e ⟨by omega, by omega⟩
  exact absurd ((u c ⟨h2, h7⟩).trans (u c' ⟨h3, h6⟩).symm) h4

/-- No cell moves in a flat stretch that is not hot. -/
theorem Zone.not_flat (hz : Zone S' S z) (hB : LabelStmt) (hS : S.Good n) (hd : Edges S z d) (ha : -S.X ≤ a) (hb : b ≤ S.Y)
    (hc : ¬ hot d.x d.y a b = true) {mv : List (ℤ × ℤ × ℤ)} (hm : Moved S' S mv a b)
    (hf : ∀ e, a ≤ e → e < b → label S.P e ∉ labels S'.Z) : mv = [] := by
  by_contra h0
  obtain ⟨⟨e, c, c'⟩, hx⟩ := List.exists_mem_of_ne_nil _ h0
  obtain ⟨⟨e1, e2⟩, h2, h3, h4, h5, h6⟩ := (hm e c c').1 hx
  have he : IsE S.X S.Y e := ⟨by omega, by omega⟩
  have l1 := hf e e1 e2
  have l2 : label S.P e ∉ labels S.Z := fun h => by
    have := hd.lab hS.cutP ha hb hc e1 e2
    rcases hz.labs _ h with h | h | h
    · exact l1 h
    · exact this.1 h
    · exact this.2 h
  rw [hB S.X S.Y S.P S.Q S'.Z e c hz.grid'.1 hS.cutP hS.cutQ hS.under he h2 (.inl (by rwa [hz.grid'.2]))] at h5
  rw [hB S.X S.Y S.P S.Q S.Z e c' hz.grid.1 hS.cutP hS.cutQ hS.under he h3 (.inl (by rwa [hz.grid.2]))] at h6
  have e3 : label S.P e = label S.Q c := by by_contra h; simp [h] at h5
  have e4 : label S.P e = label S.Q c' := by by_contra h; simp [h] at h6
  -- two edges of one cut with the same label
  have key : ∀ c c', IsE S.X S.Y c → IsE S.X S.Y c' → c < c' → label S.Q c ≠ label S.Q c' := by
    intro c c' h1 h2 h3
    have m1 := cut_mono hS.cutQ (s := c + 1) (t := c') (by have := h1.1; omega) (by omega) h2.2.le
    have m2 := cut_mono hS.cutQ (s := c) (t := c + 1) h1.1 (by omega) h1.2
    have m3 := cut_mono hS.cutQ (s := c') (t := c' + 1) h2.1 (by omega) h2.2
    unfold label
    split_ifs with x y y <;> simp only [ne_eq, Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true, true_and] <;> omega
  rcases lt_trichotomy c c' with h | h | h
  · exact key c c' h2 h3 h (e3.symm.trans e4)
  · exact h4 h
  · exact key c' c h3 h2 h (e4.symm.trans e3)

end DynLIS.CubeBlock.K5
