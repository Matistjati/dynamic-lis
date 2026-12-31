module

public import RangeLIS.CubeOuter.CalmDefs
public import RangeLIS.CubeOuter.Column

/-!
# Combining the answers of the parts of a block

An answer is a value with two thresholds and perhaps a pivot. `Sound`: the value is really reached at both thresholds, and the pivot is right. `Serves
b i`: the answer `b` is at least as good as the threshold `i`, and if it is only equally good, then `i` is between its extreme thresholds (up to row
values). `HasTip b x`: `b` is better than `x`, or it is as good and has a pivot. `better` keeps all three (`above_left`, `above_right`,
`Sound.better`).

So if every winner is served by some part, the combined answer has the best value and both extreme winners: `ends_of`. A layer and a short window
serve what their contracts say: `layer_sound`, `layer_serves`, `short_sound`, `short_serves`. `tip_best`: a weight that was found in a window is the
weight among all thresholds, if the chain through the pivot is best.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O5

open WaveLIS DirectLIS CubeBlock S5

variable {D e : ℤ → ℤ} {X : Grid} {V : Finset ℤ} {l r j i : ℤ} {b b' x y : Found × Option Tip} {tr : Tip → ℤ → Prop} {w : Win} {f : Found}

/-- `e i` is the value of the threshold `i`. -/
def Serves (V : Finset ℤ) (e : ℤ → ℤ) (b : Found × Option Tip) (i : ℤ) : Prop :=
  e i ≤ b.1.value ∧ (e i = b.1.value → i ≤ b.1.hi ∧ ∀ v ∈ V, i < v → b.1.lo < v)

def HasTip (b : Found × Option Tip) (x : ℤ) : Prop := x ≤ b.1.value ∧ (x = b.1.value → b.2 ≠ none)

/-- `tr u v`: the pivot `u` is right for the value `v`. -/
structure Sound (tr : Tip → ℤ → Prop) (e : ℤ → ℤ) (j : ℤ) (b : Found × Option Tip) : Prop where
  order : b.1.lo ≤ b.1.hi
  le : b.1.hi ≤ j
  lo : b.1.value ≤ e b.1.lo
  hi : b.1.value ≤ e b.1.hi
  tip : ∀ u ∈ b.2, tr u b.1.value

/-- Everything that `b` serves, `b'` serves. -/
def Above (V : Finset ℤ) (e : ℤ → ℤ) (b b' : Found × Option Tip) : Prop :=
  (∀ i, Serves V e b i → Serves V e b' i) ∧ ∀ x, HasTip b x → HasTip b' x

theorem Above.refl (b : Found × Option Tip) : Above V e b b := ⟨fun _ h => h, fun _ h => h⟩

theorem Above.trans {c : Found × Option Tip} (h : Above V e b b') (h' : Above V e b' c) : Above V e b c :=
  ⟨fun i g => h'.1 i (h.1 i g), fun x g => h'.2 x (h.2 x g)⟩

theorem above_left (x y : Found × Option Tip) : Above V e x (better x y) := by
  unfold better
  constructor
  · intro i ⟨h1, h2⟩
    split_ifs with c1 c2
    · exact ⟨h1.trans c1.le, fun h => absurd h (h1.trans_lt c1).ne⟩
    · exact ⟨h1, h2⟩
    · refine ⟨h1, fun h => ?_⟩
      obtain ⟨a, b⟩ := h2 h
      exact ⟨a.trans (le_max_left _ _), fun v hv iv => (min_le_left _ _).trans_lt (b v hv iv)⟩
  · intro v ⟨h1, h2⟩
    split_ifs with c1 c2
    · exact ⟨h1.trans c1.le, fun h => absurd h (h1.trans_lt c1).ne⟩
    · exact ⟨h1, h2⟩
    · refine ⟨h1, fun h => ?_⟩
      dsimp only
      split
      · exact h2 h
      · simp

theorem above_right (x y : Found × Option Tip) : Above V e y (better x y) := by
  unfold better
  constructor
  · intro i ⟨h1, h2⟩
    split_ifs with c1 c2
    · exact ⟨h1, h2⟩
    · exact ⟨h1.trans c2.le, fun h => absurd h (h1.trans_lt c2).ne⟩
    · have c : x.1.value = y.1.value := le_antisymm (not_lt.1 c2) (not_lt.1 c1)
      refine ⟨h1.trans c.ge, fun h => ?_⟩
      obtain ⟨a, b⟩ := h2 (h.trans c)
      exact ⟨a.trans (le_max_right _ _), fun v hv iv => (min_le_right _ _).trans_lt (b v hv iv)⟩
  · intro v ⟨h1, h2⟩
    split_ifs with c1 c2
    · exact ⟨h1, h2⟩
    · exact ⟨h1.trans c2.le, fun h => absurd h (h1.trans_lt c2).ne⟩
    · have c : x.1.value = y.1.value := le_antisymm (not_lt.1 c2) (not_lt.1 c1)
      refine ⟨h1.trans c.ge, fun h => ?_⟩
      have := h2 (h.trans c)
      dsimp only
      split
      · contradiction
      · simp

theorem Sound.better (hx : Sound tr e j x) (hy : Sound tr e j y) : Sound tr e j (better x y) := by
  unfold O5.better
  split_ifs with c1 c2
  · exact hy
  · exact hx
  · have c : x.1.value = y.1.value := le_antisymm (not_lt.1 c2) (not_lt.1 c1)
    refine ⟨(min_le_left _ _).trans (hx.order.trans (le_max_left _ _)), max_le hx.le hy.le, ?_, ?_, ?_⟩
    · dsimp only
      rcases min_choice x.1.lo y.1.lo with h | h <;> rw [h]
      · exact hx.lo
      · exact c.le.trans hy.lo
    · dsimp only
      rcases max_choice x.1.hi y.1.hi with h | h <;> rw [h]
      · exact hx.hi
      · exact c.le.trans hy.hi
    · intro u hu
      dsimp only at hu ⊢
      split at hu
      · exact hx.tip u hu
      · next h => rw [c]; exact hy.tip u (by rw [h]; exact hu)

/-- **The end of a probe.** -/
theorem ends_of (hD : IsProfile D) (hs : Sound tr (fun i => entry D X l i (r, j)) j b)
    (h : ∀ i, Winner none D X l (r, j) i → Serves V (fun i => entry D X l i (r, j)) b i) : Ends none V D X l (r, j) b.1 := by
  obtain ⟨i₀, w₀⟩ := winner_exists (a := none) (q := (r, j)) hD X l (by simp)
  have ge := (h i₀ w₀).1
  have lo := w₀.2 b.1.lo (by simp) (hs.order.trans hs.le)
  have hi := w₀.2 b.1.hi (by simp) hs.le
  have h1 := hs.lo
  have h2 := hs.hi
  dsimp only at ge h1 h2
  have wl : Winner none D X l (r, j) b.1.lo := ⟨⟨by simp, hs.order.trans hs.le⟩, fun i' a c => (w₀.2 i' a c).trans (ge.trans h1)⟩
  have wh : Winner none D X l (r, j) b.1.hi := ⟨⟨by simp, hs.le⟩, fun i' a c => (w₀.2 i' a c).trans (ge.trans h2)⟩
  refine ⟨wl, wh, le_antisymm (lo.trans ge) h1, fun i wi => (h i wi).2 ?_⟩
  have := winner_eq wi w₀
  dsimp only
  omega

/-! ### What the parts serve -/

/-- Row values outside the window do not matter for a threshold and a column of the window. -/
theorem widen (hc : w.Covers i j) (hf : f.lo ≤ j) (h : ∀ v ∈ V.filter (fun v => w.Holds v), i < v → f.lo < v) : ∀ v ∈ V, i < v → f.lo < v := by
  intro v hv iv
  by_cases g : w.Holds v
  · exact h v (Finset.mem_filter.2 ⟨hv, g⟩) iv
  · by_contra hn
    exact g ⟨fun a ha => (hc.1 a ha).trans_lt iv, fun b hb => (not_lt.1 hn).trans (hf.trans (hc.2 b hb))⟩

theorem short_sound {U : Finset ℤ} (h : Ends w.a U D X l (r, j) f) : Sound tr (fun i => entry D X l i (r, j)) j (f, none) :=
  ⟨(h.2.2.2 _ h.1).1, h.2.1.1.2, h.2.2.1.ge, (h.2.2.1.symm.trans (winner_eq h.1 h.2.1)).le, by simp⟩

theorem short_serves (h : Ends w.a (V.filter fun v => w.Holds v) D X l (r, j) f) (hc : w.Covers i j) (wi : Winner none D X l (r, j) i) :
    Serves V (fun i => entry D X l i (r, j)) (f, none) i := by
  have w' : Winner w.a D X l (r, j) i := ⟨⟨hc.1, hc.2 |> fun _ => wi.1.2⟩, fun i' _ g => wi.2 i' (by simp) g⟩
  obtain ⟨a, b⟩ := h.2.2.2 i w'
  exact ⟨((winner_eq w' h.1).trans h.2.2.1).le, fun _ => ⟨a, widen hc h.1.1.2 b⟩⟩

variable {ps : List Point} {a t q : ℕ} {W : ℤ} {o : Option (Found × ℕ × ℤ)} {p : Point}

theorem layer_sound (h : LayerProbe l r ⟨w, V.filter fun v => w.Holds v, D, X, ps, a⟩ j (some (f, t, W))) (hp : ps[t]? = some p)
    (ht : p.2 ≤ j → IsBest w.a D X l p W → W + score X p (r, j) = f.value → tr ⟨w, q, t, p, W⟩ f.value) :
    Sound tr (fun i => entry D X l i (r, j)) j (f, some ⟨w, q, t, p, W⟩) := by
  obtain ⟨h1, h2, h3, h4, p', h5, h6, h7, h8⟩ := h.1 f t W rfl
  obtain rfl : p' = p := Option.some.inj (h5.symm.trans hp)
  refine ⟨h1, h2, h3, h4, fun u hu => ?_⟩
  obtain rfl := Option.some.inj hu
  exact ht h6 h7 h8

theorem layer_serves (h : LayerProbe l r ⟨w, V.filter fun v => w.Holds v, D, X, ps, a⟩ j o) (hc : w.Covers i j)
    (hi : ∃ p ∈ ps, i ≤ p.2 ∧ p.2 ≤ j ∧ route X (l, i) (r, j) p = score X (l, i) (r, j)) : ∃ f t W, o = some (f, t, W) ∧
      ∀ u, Serves V (fun i => entry D X l i (r, j)) (f, some u) i ∧ HasTip (f, some u) (entry D X l i (r, j)) := by
  obtain ⟨f, t, W, rfl, h1, h2⟩ := h.2 i hc hi
  have h3 := h.1 f t W rfl
  exact ⟨f, t, W, rfl, fun u => ⟨⟨h1, fun g => ⟨(h2 g).1, widen hc (h3.1.trans h3.2.1) (h2 g).2⟩⟩, h1, by simp⟩⟩

/-- The weight of a pivot on a best chain, found in a window, is its weight among all thresholds. -/
theorem tip_best (hX : Sorted X) (h1 : l ≤ p.1) (h2 : p.1 ≤ r) (h3 : p.2 ≤ j) (hW : IsBest w.a D X l p W)
    (hf : Ends none V D X l (r, j) f) (e : W + score X p (r, j) = f.value) : IsBest none D X l p W := by
  obtain ⟨i, wi, rfl⟩ := hW
  refine ⟨i, ⟨⟨by simp, wi.1.2⟩, fun i' _ g => ?_⟩, rfl⟩
  have a := hf.1.2 i' (by simp) (g.trans h3)
  have b := score_join hX (show ((l, i') : Point) ≤ p from ⟨h1, g⟩) (show p ≤ (r, j) from ⟨h2, h3⟩)
  have c := hf.2.2.1
  unfold entry at *
  omega

end DynLIS.CubeOuter.O5
