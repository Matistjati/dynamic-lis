import RangeLIS.PaperText.CPlanRanks

/-! # The plan of a copy, 4: the cuts and the windows of one scale

`Build`: "for each scale `D`: find `β₁, β₂, …` by binary search with `T₀`". Section 5 of paper 1: "`β_{j+1}` is the largest `β ≤ Y` with `T₀(β_j,β) ≤ 400D`", "A window of scale `D` is an interval
`(β_{j-1},β_{j+1}]` with `0<j<g`, or `(0,Y]` if `g=1`". The points come by increasing key; each piece takes its points from the front (`spanL`), and a window has the points of two pieces. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {M Y D κ : ℕ} {P : Finset (ℕ × ℕ)} {rt : ℕ → ℕ → Steps ℕ}

/-- The next cut after `α`. `rt` reads `T₀`. -/
def cutS (rt : ℕ → ℕ → Steps ℕ) (D Y α : ℕ) : Steps ℕ := do
  let i ← TreeAlg.searchS (fun b => do let t ← rt α b; return decide (400 * D < t)) α (Y+1)
  return i - 1

/-- `rt` reads `T₀` in `κ` steps. -/
def ReadsT (M Y : ℕ) (P : Finset (ℕ × ℕ)) (rt : ℕ → ℕ → Steps ℕ) (κ : ℕ) : Prop := ∀ x z, x ≤ z → z ≤ Y → ((rt x z).val : ℤ) = T M P x z ∧ (rt x z).cost ≤ κ

theorem cutS_spec (hr : ReadsT M Y P rt κ) (j : ℕ) :
    (cutS rt D Y (cut M Y P D j)).val = cut M Y P D (j+1) ∧ (cutS rt D Y (cut M Y P D j)).cost ≤ lgY Y * (κ + 1) + 1 := by
  have a0 := cut_le (M := M) (Y := Y) (P0 := P) (D := D) j
  obtain ⟨s1, s2⟩ := TreeAlg.searchS_spec (fun b => do let t ← rt (cut M Y P D j) b; return decide (400 * D < t)) (cut M Y P D j) (Y+1) κ (Y+1)
    (fun i h1 h2 => by simpa using (hr _ i h1 (by omega)).2) (by omega)
  obtain ⟨c1, c2, c3⟩ := cut_spec (M := M) (Y := Y) (P0 := P) (D := D) j a0
  unfold cutS
  simp only [val_bind, cost_bind, val_pure, cost_pure, add_zero]
  refine ⟨?_, by unfold lgY; exact s2⟩
  rw [s1, bsearch_eq_of_iff (v := cut M Y P D (j+1) + 1) _ (by omega) (by omega), Nat.add_sub_cancel]
  intro i h1 h2
  simp only [val_bind, val_pure, decide_eq_true_eq]
  have e := (hr _ i h1 (by omega)).1
  constructor
  · intro h
    by_contra h3
    have := T_mono (M := M) (P := P) le_rfl h1 (show i ≤ cut M Y P D (j+1) by omega); omega
  · intro h; have := cut_max (M := M) (Y := Y) (P0 := P) (D := D) j i (by omega) (by omega); omega

/-- The points with keys `≤ β` from the front, and the rest. -/
def spanL (β : ℕ) : List (ℕ × ℕ) → Steps (List (ℕ × ℕ) × List (ℕ × ℕ))
  | [] => do tick; return ([], [])
  | p :: K => do
    tick
    if p.2 ≤ β then
      let r ← spanL β K
      return (p :: r.1, r.2)
    else return ([], p :: K)

theorem spanL_spec (β : ℕ) : ∀ K : List (ℕ × ℕ), ByKey K → (spanL β K).val = (K.filter fun p => decide (p.2 ≤ β), K.filter fun p => decide (β < p.2)) ∧
    (spanL β K).cost ≤ (K.filter fun p => decide (p.2 ≤ β)).length + 1 := by
  intro K; induction K with
  | nil => intro _; simp [spanL]
  | cons p K ih =>
    intro h
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    obtain ⟨v, w⟩ := ih h2
    simp only [spanL, val_bind, cost_bind, cost_tick]
    by_cases hp : p.2 ≤ β
    · rw [ite_eq_left hp]
      simp only [val_bind, cost_bind, val_pure, cost_pure, v]
      rw [List.filter_cons_of_pos (by simpa using hp), List.filter_cons_of_neg (by simpa using hp), List.length_cons]
      exact ⟨rfl, by omega⟩
    · rw [ite_eq_right hp]
      simp only [val_pure, cost_pure]
      have f1 : (p :: K).filter (fun p => decide (p.2 ≤ β)) = [] := List.filter_eq_nil_iff.2 fun q hq => by
        rcases List.mem_cons.1 hq with rfl | hq
        · simpa using hp
        · have := h1 q hq; simp only [decide_eq_true_eq]; omega
      have f2 : (p :: K).filter (fun p => decide (β < p.2)) = p :: K := List.filter_eq_self.2 fun q hq => by
        rcases List.mem_cons.1 hq with rfl | hq
        · simpa using hp
        · have := h1 q hq; simp only [decide_eq_true_eq]; omega
      rw [f1, f2]; exact ⟨rfl, by simp⟩

/-- The pieces from the cut `α` on, with their points. -/
def piecesL (rt : ℕ → ℕ → Steps ℕ) (D Y : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Steps (List ((ℕ × ℕ) × List (ℕ × ℕ)))
  | 0, _, _ => do tick; return []
  | f+1, α, K => do
    tick
    if Y ≤ α then return []
    else
      let β ← cutS rt D Y α
      let s ← spanL β K
      let r ← piecesL rt D Y f β s.2
      return ((α, β), s.1) :: r

/-- The points with keys in `W`, by increasing key. -/
def slice (K : List (ℕ × ℕ)) (W : ℕ × ℕ) : List (ℕ × ℕ) := K.filter fun p => decide (W.1 < p.2 ∧ p.2 ≤ W.2)

theorem slice_append {K : List (ℕ × ℕ)} (hK : ByKey K) {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) : slice K (a, b) ++ slice K (b, c) = slice K (a, c) := by
  unfold slice; dsimp only
  induction K with
  | nil => rfl
  | cons p K ih =>
    obtain ⟨g1, g2⟩ := List.pairwise_cons.1 hK
    have ih := ih g2
    simp only [List.filter_cons, decide_eq_true_eq]
    by_cases c1 : a < p.2 ∧ p.2 ≤ b
    · rw [ite_eq_left c1, ite_eq_right (by omega : ¬ (b < p.2 ∧ p.2 ≤ c)), ite_eq_left (by omega : a < p.2 ∧ p.2 ≤ c), List.cons_append, ih]
    · rw [ite_eq_right c1]
      by_cases c2 : b < p.2 ∧ p.2 ≤ c
      · have e : K.filter (fun q => decide (a < q.2 ∧ q.2 ≤ b)) = [] := List.filter_eq_nil_iff.2 fun q hq => by have := g1 q hq; simp only [decide_eq_true_eq]; omega
        rw [ite_eq_left c2, ite_eq_left (by omega : a < p.2 ∧ p.2 ≤ c), e, List.nil_append]
        rw [e, List.nil_append] at ih; rw [ih]
      · rw [ite_eq_right c2, ite_eq_right (by omega : ¬ (a < p.2 ∧ p.2 ≤ c)), ih]

theorem piecesL_spec (hP : IsPts M Y P) (hD : 1 ≤ D) (hr : ReadsT M Y P rt κ) {K : List (ℕ × ℕ)} (hK : ByKey K) : ∀ m f j, j + m = pieces M Y P D → m < f →
    let r := piecesL rt D Y f (cut M Y P D j) (K.filter fun p => decide (cut M Y P D j < p.2))
    r.val = (List.range' j m).map (fun i => ((cut M Y P D i, cut M Y P D (i+1)), slice K (cut M Y P D i, cut M Y P D (i+1)))) ∧
    r.cost ≤ m * (lgY Y * (κ + 1) + 3) + (K.filter fun p => decide (cut M Y P D j < p.2)).length + 1 := by
  obtain ⟨p1, p2⟩ := pieces_spec (D := D) hP hD
  intro m; induction m with
  | zero =>
    intro f j hj hf
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f-1, by omega⟩
    rw [add_zero] at hj; subst hj
    simp [piecesL, p1]
  | succ m ih =>
    intro f j hj hf
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f-1, by omega⟩
    have hlt := p2 j (by omega)
    obtain ⟨c1, c2⟩ := cutS_spec (D := D) hr j
    obtain ⟨v, w⟩ := ih f (j+1) (by omega) (by omega)
    have hle := cut_le_succ (M := M) (Y := Y) (P0 := P) (D := D) j
    have hK' : ByKey (K.filter fun p => decide (cut M Y P D j < p.2)) := hK.filter _
    obtain ⟨s1, s2⟩ := spanL_spec (cut M Y P D (j+1)) _ hK'
    have e1 : (K.filter fun p => decide (cut M Y P D j < p.2)).filter (fun p => decide (p.2 ≤ cut M Y P D (j+1))) = slice K (cut M Y P D j, cut M Y P D (j+1)) := by
      unfold slice; rw [List.filter_filter]; refine List.filter_congr fun p _ => ?_
      rw [← Bool.decide_and]; exact decide_eq_decide.2 (by dsimp only; omega)
    have e2 : (K.filter fun p => decide (cut M Y P D j < p.2)).filter (fun p => decide (cut M Y P D (j+1) < p.2)) = K.filter fun p => decide (cut M Y P D (j+1) < p.2) := by
      rw [List.filter_filter]; refine List.filter_congr fun p _ => ?_
      rw [← Bool.decide_and]; exact decide_eq_decide.2 (by omega)
    have e3 : (K.filter fun p => decide (cut M Y P D j < p.2)).length = (slice K (cut M Y P D j, cut M Y P D (j+1))).length + (K.filter fun p => decide (cut M Y P D (j+1) < p.2)).length := by
      rw [← e1, ← e2, List.length_eq_length_filter_add fun p : ℕ × ℕ => decide (p.2 ≤ cut M Y P D (j+1))]
      congr 2; refine List.filter_congr fun p _ => ?_
      rw [← decide_not]; exact decide_eq_decide.2 (by omega)
    rw [e1] at s1 s2; rw [e2] at s1
    intro r
    have hr' : r = piecesL rt D Y (f+1) (cut M Y P D j) (K.filter fun p => decide (cut M Y P D j < p.2)) := rfl
    rw [piecesL, ite_eq_right (not_le.2 hlt)] at hr'
    rw [hr']
    simp only [val_bind, cost_bind, cost_tick, val_pure, cost_pure, c1, s1]
    constructor
    · rw [v, List.range'_succ, List.map_cons]
    · rw [e3, add_mul, one_mul]; omega

end RangeLIS.PaperText.Cube
