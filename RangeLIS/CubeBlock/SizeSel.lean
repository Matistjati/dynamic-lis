module

public import RangeLIS.CubeBlock.SizeStores

/-!
# The numbers of a selector

`K5.Held B s`: all numbers of the selector `s` are at most `B`, with a margin of one for the corners of the grid. A table keeps only columns from the grid `-X … Y` and the column after them, since each entry comes
from a binary search over a part of the grid, or from a cell that has passed a filter for such a part. Hence, **for any cuts, scores, cells and points**:

* `build_held`: a new selector is `Held`.
* `source_held`, `strip_held`: a change of the scores of one source and a change of the strip keep it `Held`, for the same `B`. So its numbers do not grow with the number of changes.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K5

open WaveLIS CubeOuter RangeLIS RangeLIS.Steps K3

/-- The numbers of the fixed part, with a margin. -/
structure Base.Fits (B : ℤ) (g : Base) : Prop where
  x : |g.X| + 1 ≤ B
  y : |g.Y| + 1 ≤ B
  num : (g.N : ℤ) ≤ B
  wide : Nums.Wide B g.N
  src : Nums.cut B g.src

/-- All numbers of a selector are at most `B`. -/
def Held (B : ℤ) (s : Sel SegMap) : Prop := s.base.Fits B ∧ Nums.node B s.root

theorem Held.nums {B : ℤ} : ∀ {s : Sel SegMap}, Held B s → Nums.sel B s
  | ⟨⟨_, _, _, _⟩, _⟩, ⟨g, h⟩ => ⟨by have := g.x; dsimp only at this; omega, by have := g.y; dsimp only at this; omega, g.num, g.src, h⟩

variable {B : ℤ} {g : Base}

/-- A column of the grid, or the one after it. -/
def Col (g : Base) (t : ℤ) : Prop := min (-g.X) (g.Y + 1) - 1 ≤ t ∧ t ≤ g.Y + 1

theorem Base.Fits.col (h : g.Fits B) {t : ℤ} (ht : Col g t) : |t| ≤ B := by
  have := h.x; have := h.y
  unfold Col at ht
  rw [abs_le]
  constructor
  · have := neg_abs_le g.Y; have := le_abs_self g.X; omega
  · have := le_abs_self g.Y; omega

/-- The columns of a node: `J.1 … J.2`. -/
def Cols (g : Base) (J : ℤ × ℤ) : Prop := min (-g.X) (g.Y + 1) ≤ J.1 ∧ J.1 ≤ g.Y + 1 ∧ min (-g.X) (g.Y + 1) - 1 ≤ J.2 ∧ J.2 ≤ g.Y

theorem cols_near (o : Eyes) (g : Base) (a b : ℤ) : Cols g (colsOf o g a b).val := by
  simp only [colsOf, val_bind, val_pure]
  exact ⟨(first_near _ _ _).1, (first_near _ _ _).2, (last_near _ _ _).1, (last_near _ _ _).2⟩

/-- A search between the columns of a node. -/
theorem Cols.first {J : ℤ × ℤ} (h : Cols g J) (p : ℤ → Run Bool) : Col g (first J.1 J.2 p).val := by
  have := first_near p J.1 J.2
  unfold Cols at h
  unfold Col; omega

/-! ### Tables -/

theorem sweep_nums {M : ℤ → ℤ → Run Bool} (i₁ : ℤ) {d : ℤ} (hd : |d| ≤ B) : ∀ (cs : List ℤ) (cur : ℤ) (θ : SegMap), (∀ c ∈ cs, |c| ≤ B) → Nums.segMap B θ → Nums.segMap B (sweep mapOps M i₁ d cs cur θ).val
  | [], cur, θ, _, h => Nums.set_map h _ _ hd
  | c :: cs, cur, θ, hc, h => by
    simp only [sweep, val_bind]
    exact sweep_nums i₁ hd cs _ _ (fun x hx => hc x (List.mem_cons_of_mem _ hx)) (Nums.set_map h _ _ (hc c List.mem_cons_self))

theorem anew_nums (hg : g.Fits B) {J : ℤ × ℤ} (hJ : Cols g J) (q : ℤ → ℤ → Run Bool) : ∀ (k : ℕ) (i : ℤ) (θ : SegMap), Nums.segMap B θ → Nums.segMap B (anew mapOps q J.1 J.2 k i θ).val
  | 0, i, θ, h => h
  | k + 1, i, θ, h => by
    simp only [anew, val_bind]
    exact anew_nums hg hJ q k _ _ (Nums.set_map h _ _ (hg.col (hJ.first _)))

/-- The cells that pass the filter for the columns `c₁ … c₂` give columns after `c₁`, up to `c₂`. -/
theorem events_near {c₁ c₂ : ℤ} (h1 : Col g c₁) (h2 : Col g c₂) (cs : Cells) : ∀ c ∈ ((cs.filter fun z => decide (c₁ ≤ z.2 ∧ z.2 < c₂)).map fun z => z.2 + 1), Col g c := by
  intro c hc
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hc
  have := of_decide_eq_true (List.mem_filter.1 hz).2
  unfold Col at *
  omega

/-! ### Build -/

theorem bld_nums (o : Eyes) (hg : g.Fits B) : ∀ (k : ℕ) (a b : ℤ) (cs : Cells), (b - a).toNat ≤ k → Nums.node B (bld mapOps o g cs a b).val := by
  intro k
  induction k with
  | zero => intro a b cs h; rw [bld]; simp [show ¬ a < b by omega, Nums.node]
  | succ k ih =>
    intro a b cs h
    rw [bld]
    simp only [val_bind]
    split_ifs with hab
    · have hc := Nums.const_map (v := 0) hg.wide (by have := hg.x; have := abs_nonneg g.X; simp; omega)
      have hJ := cols_near o g a b
      have c1 : Col g (colsOf o g a b).val.1 := by unfold Cols at hJ; unfold Col; omega
      have c2 : Col g (colsOf o g a b).val.2 := by unfold Cols at hJ; unfold Col; omega
      have c3 : Col g ((colsOf o g a b).val.2 + 1) := by unfold Cols at hJ; unfold Col; omega
      simp only [val_bind, val_ite, val_filterL, val_mapL]
      split_ifs
      · refine ⟨sweep_nums _ (hg.col c3) _ _ _ (fun c hc => ?_) hc, ih _ _ _ (by omega), ih _ _ _ (by omega)⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact hg.col c1
        · exact hg.col (events_near c1 c2 _ c hc)
      · exact ⟨hc, ih _ _ _ (by omega), ih _ _ _ (by omega)⟩
    · trivial

/-- **A new selector.** -/
theorem build_held {X Y : ℤ} (o : Eyes) (src : List Point) (cs : Cells) (hX : |X| + 1 ≤ B) (hY : |Y| + 1 ≤ B) (hw : 2 * max (X + Y) src.length + 3 ≤ B) (hs : ∀ p ∈ src, Nums.pt B p) :
    Held B (buildS mapOps X Y o src cs).val := by
  have hg : (⟨X, Y, max (X + Y).toNat src.toArray.size, src.toArray⟩ : Base).Fits B :=
    ⟨hX, hY, by dsimp only; rw [List.size_toArray]; omega, Nums.wide_of (by dsimp only; rw [List.size_toArray]; omega), by rw [List.size_toArray]; omega, fun p hp => hs p (by simpa using hp)⟩
  simp only [buildS, val_bind, val_ite]
  split_ifs
  · exact ⟨hg, trivial⟩
  · exact ⟨hg, bld_nums o hg _ _ _ _ le_rfl⟩

/-! ### Repair -/

theorem shift_nums (o : Eyes) (hg : g.Fits B) (i : ℕ) (x y : ℤ) : ∀ (t : Node SegMap) (a b : ℤ), Nums.node B t → Nums.node B (shift mapOps o g i x y t a b).val
  | .flat, _, _, _ => trivial
  | .fork θ l r, a, b, ⟨h1, h2, h3⟩ => by
    have l' := shift_nums o hg i x y l a ((a + b) / 2) h2
    have r' := shift_nums o hg i x y r ((a + b) / 2 + 1) b h3
    simp only [shift, val_bind, val_ite]
    split_ifs
    · exact ⟨Nums.set_map h1 _ _ (hg.col ((cols_near o g a b).first _)), l', r'⟩
    · exact ⟨h1, l', r'⟩
    · exact ⟨h1, h2, h3⟩

/-- **The scores of one source change.** -/
theorem source_held {s : Sel SegMap} (h : Held B s) (o : Eyes) (i : ℕ) (a b : ℤ) : Held B (sourceS mapOps o s i a b).val := ⟨h.1, shift_nums o h.1 i _ _ _ _ _ h.2⟩

theorem kids_nums (hg : g.Fits B) : ∀ {t : Node SegMap}, Nums.node B t → Nums.segMap B (kids mapOps g t).val.1 ∧ Nums.node B (kids mapOps g t).val.2.1 ∧ Nums.node B (kids mapOps g t).val.2.2
  | .flat, _ => ⟨Nums.const_map (v := 0) hg.wide (by have := hg.x; have := abs_nonneg g.X; simp; omega), trivial, trivial⟩
  | .fork .., h => h

theorem fix_nums (o : Eyes) (hg : g.Fits B) {d : Edit} (d1 : Col g d.c₁) (d2 : Col g d.c₂) (d3 : Col g (d.c₂ + 1)) :
    ∀ (k : ℕ) (a b : ℤ) (mv : List (ℤ × ℤ × ℤ)) (box : Cells) (t : Node SegMap), (b - a).toNat ≤ k → Nums.node B t → Nums.node B (fix mapOps o g d mv box t a b).val := by
  intro k
  induction k with
  | zero => intro a b mv box t h ht; rw [fix]; simpa [show ¬ a < b by omega] using ht
  | succ k ih =>
    intro a b mv box t h ht
    rw [fix]
    simp only [val_bind]
    split
    · next hab =>
      obtain ⟨k1, k2, k3⟩ := kids_nums hg ht
      have hJ := cols_near o g a b
      have l' := fun ml bl => ih a ((a + b) / 2) ml bl _ (by omega) k2
      have r' := fun mr br => ih ((a + b) / 2 + 1) b mr br _ (by omega) k3
      simp only [val_bind, val_ite, val_filterL, val_mapL]
      split_ifs
      · exact ⟨anew_nums hg hJ _ _ _ _ k1, l' _ _, r' _ _⟩
      · refine ⟨?_, l' _ _, r' _ _⟩
        simp only [patch, val_bind]
        refine sweep_nums _ (hg.col d3) _ _ _ (fun c hc => ?_) k1
        rcases List.mem_cons.1 hc with rfl | hc
        · exact hg.col d1
        · exact hg.col (events_near d1 d2 _ c hc)
      · exact ⟨k1, l' _ _, r' _ _⟩
    · exact ht

/-- **A point of the strip comes or goes**: for any point, moves and cells. -/
theorem strip_held {s : Sel SegMap} (h : Held B s) (o : Eyes) (z : Point) (mv : List (ℤ × ℤ × ℤ)) (box : Cells) : Held B (stripS mapOps o s z mv box).val := by
  simp only [stripS, val_bind, val_ite]
  split_ifs
  · exact h
  · refine ⟨h.1, fix_nums o h.1 ?_ ?_ ?_ _ _ _ _ _ _ le_rfl h.2⟩ <;> simp only [locate, val_bind, val_pure] <;> unfold Col
    · have := first_near (fun t => do let q ← o.Q t; return decide (z.2 ≤ q + t)) (-s.base.X) s.base.Y; omega
    · have := last_near (fun t => do let q ← o.Q t; return decide (z.1 ≤ q)) (-s.base.X) s.base.Y; omega
    · have := last_near (fun t => do let q ← o.Q t; return decide (z.1 ≤ q)) (-s.base.X) s.base.Y; omega

end DynLIS.CubeBlock.K5
