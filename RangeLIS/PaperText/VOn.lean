import RangeLIS.PaperText.VDivide

/-!
# The test whether a piece is on the path of a source, for the division of `VTree.lean`

`onV`: one way down in the halving tree of the main piece of the source, or, for a piece behind that main piece, the question whether it is a main piece: `f + 2` steps.  `onV_spec`.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps

variable {f k : ℕ} {a b c s P X : ℤ} {L : ℤ × ℤ}

/-- Is `L` a maximal interval of the tree of `(a,b]` behind `s`?  One way down. -/
def walkT : ℕ → ℤ → ℤ → ℤ → ℤ × ℤ → Steps Bool
  | 0, a, b, _, L => do tick; return decide (L = (a, b))
  | f + 1, a, b, s, L => do
    tick
    if s ≤ a then return decide (L = (a, b))
    else if (a + b) / 2 ≤ s then walkT f ((a + b) / 2) b s L
    else if L.1 < (a + b) / 2 then walkT f a ((a + b) / 2) s L
    else return decide (L = ((a + b) / 2, b))

/-- **The test whether a piece is on the path of a source**, for "`D :=` the piece on the path of `v` that contains this slot" and "the next piece of the path" (`Route`).  `V` are the slots of the sources. -/
def onV (f : ℕ) (P X : ℤ) (V : Array ℤ) (i : ℕ) (L : ℤ × ℤ) : Steps Bool := do
  tick
  let s := V.getD i 0
  if s < X then
    if L.1 < leftV P s + P then walkT f (leftV P s) (min X (leftV P s + P)) s L
    else return decide (P * (L.1 / P) = L.1 ∧ L.2 = min X (L.1 + P))
  else return false

theorem walkT_spec (h : L.1 < L.2) : ∀ (f : ℕ) (a b s : ℤ), a ≤ b → (walkT f a b s L).val = decide (L ∈ treeV f a b s) ∧ (walkT f a b s L).cost ≤ f + 1
  | 0, a, b, s, _ => by simp [walkT, treeV]
  | f + 1, a, b, s, hab => by
    unfold treeV
    simp only [walkT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
    obtain ⟨h1, h2⟩ := walkT_spec h f ((a + b) / 2) b s (by omega)
    obtain ⟨h3, h4⟩ := walkT_spec h f a ((a + b) / 2) s (by omega)
    split_ifs with c1 c2 c3
    · exact ⟨by simp, by omega⟩
    · exact ⟨h1, by omega⟩
    · refine ⟨h3.trans (decide_eq_decide.2 ?_), by omega⟩
      rw [List.mem_append, List.mem_singleton]
      exact ⟨.inl, fun h => h.resolve_right fun e => by rw [e] at c3; exact lt_irrefl _ c3⟩
    · refine ⟨decide_eq_decide.2 ?_, by omega⟩
      rw [List.mem_append, List.mem_singleton]
      exact ⟨.inr, fun h' => h'.resolve_left fun e => by have := treeV_sub (by omega) e; omega⟩

theorem onV_spec (hP : 0 < P) (hk : X ≤ k * P) {V : Array ℤ} {i : ℕ} (hs : V.getD i 0 = s) (h0 : 0 ≤ s) (hL : L.1 < L.2) (hX : L.1 < X) (hL0 : 0 ≤ L.1) :
    (onV f P X V i L).val = decide (L ∈ pathV f k P X s) ∧ (onV f P X V i L).cost ≤ f + 2 := by
  obtain ⟨l1, l2⟩ := leftV_spec (s := s) hP
  have l0 : 0 ≤ leftV P s := mul_nonneg hP.le (Int.ediv_nonneg h0 hP.le)
  unfold pathV
  simp only [onV, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, hs]
  split_ifs with c1 c2
  · obtain ⟨w1, w2⟩ := walkT_spec hL f (leftV P s) (min X (leftV P s + P)) s (by omega)
    refine ⟨w1.trans (decide_eq_decide.2 ?_), by omega⟩
    rw [List.mem_append]
    refine ⟨.inl, fun h => h.resolve_right fun e => ?_⟩
    obtain ⟨j, e1, -, -⟩ := (mem_mainsV (by omega) hP).1 e
    have : 0 ≤ (j : ℤ) * P := by positivity
    omega
  · refine ⟨decide_eq_decide.2 ?_, by omega⟩
    rw [List.mem_append, mem_mainsV (by omega) hP]
    constructor
    · rintro ⟨h1, h2⟩
      have q : leftV P s = P * (s / P) := rfl
      have d : s / P + 1 ≤ L.1 / P := by
        have : P * (s / P + 1) ≤ P * (L.1 / P) := by rw [h1]; linarith
        exact le_of_mul_le_mul_left this hP
      refine .inr ⟨(L.1 / P - (s / P + 1)).toNat, ?_, hX, h2⟩
      rw [Int.toNat_of_nonneg (by omega), q]
      linear_combination -h1
    · rintro (h | ⟨j, e1, e2, e3⟩)
      · have := treeV_sub (by omega) h; omega
      · refine ⟨?_, e3⟩
        have : L.1 = P * (s / P + 1 + j) := by rw [e1]; unfold leftV; ring
        rw [this, Int.mul_ediv_cancel_left _ hP.ne']
  · exact ⟨by simp, by omega⟩

end RangeLIS.PaperText.Below
