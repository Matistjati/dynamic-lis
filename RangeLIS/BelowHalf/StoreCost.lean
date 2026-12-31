module

public import RangeLIS.BelowHalf.StoreTree

/-!
# Part 3, stores: depth of the tree, and steps

`dep` counts the split ranges on a path; a store over a range of length at most `2 ^ d` keeps it at most `d + 1` (`edit_dep`; one more than `d`,
since a single place may carry a tag).

* `read_cost`: one path, and one reading of the initial function.
* `low_cost`, `edit_cost`: at most four nodes a level, as for `paint` in `CubeBlock/StoreMap.lean`. If one end of the interval is outside the range, one
  half is covered or missed (`low_cost_left`, …, `edit_cost_right`); in general there is one node at which the interval splits into two such
  halves. Each node reads at most two minima of the initial function.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Store

open Steps
open DynLIS.CubeBlock.K3 (mid mid_le halves)

variable {f : ℤ → ℤ} {l h c lo hi a b i : ℤ} {C : Cold} {κ d : ℕ}

namespace Node

def dep : Node → ℕ
  | tag _ _ l r => max l.dep r.dep + 1
  | _ => 0

theorem dep_left {t : Node} (H : t.dep ≤ d + 1) : t.left.dep ≤ d := by cases t <;> simp only [dep, left] at H ⊢ <;> omega

theorem dep_right {t : Node} (H : t.dep ≤ d + 1) : t.right.dep ≤ d := by cases t <;> simp only [dep, right] at H ⊢ <;> omega

theorem whole_dep (set : Bool) {t : Node} (H : t.dep ≤ d + 1) : (t.whole C set c a b).val.dep ≤ d + 1 := by
  cases set
  · cases t with
    | cold => simp [whole, dep]
    | flat v => exact H
    | tag k m l r => exact H
  · simp [whole, dep]

theorem edit_dep (set : Bool) (l h : ℤ) : ∀ (d : ℕ) (c a b : ℤ) (t : Node), t.dep ≤ d + 1 → (edit C set l h d c a b t).val.dep ≤ d + 1 := by
  intro d
  induction d with
  | zero =>
    intro c a b t H
    simp only [edit, val_bind, val_ite, val_pure]
    split_ifs
    · exact H
    · exact whole_dep set H
  | succ d ih =>
    intro c a b t H
    simp only [edit, val_bind, val_ite, val_pure]
    generalize (if set = true then c - t.tagOf else c) = c'
    have hx := ih c' a (mid a b) t.left (dep_left H)
    have hy := ih c' (mid a b) b t.right (dep_right H)
    split_ifs
    · exact H
    · exact whole_dep set H
    · simp only [dep]; omega

theorem read_cost (h : (C.at' i).cost ≤ κ) : ∀ (t : Node) (a b : ℤ), (read C i t a b).cost ≤ t.dep + 1 + κ := by
  intro t
  induction t with
  | cold => intro a b; simp only [read, dep, cost_bind, cost_tick]; omega
  | flat v => intro a b; simp only [read, dep, cost_bind, cost_tick, cost_pure]; omega
  | tag k m x y hx hy =>
    intro a b
    have h1 := hx a (mid a b)
    have h2 := hy (mid a b) b
    simp only [read, dep, cost_bind, cost_tick, cost_ite, cost_pure]
    split_ifs <;> omega

/-! ### Minima -/

/-- A covered range. -/
theorem low_cost_one (hC : C.Reads κ lo hi f) (t : Node) (h1 : lo ≤ a) (h2 : a < b) (h3 : b ≤ hi + 1) (h4 : l ≤ a) (h5 : b ≤ h + 1) :
    (low C l h t a b).cost ≤ κ + 1 := by
  cases t with
  | cold => have := hC.least_cost (max l a) (min h (b - 1)) (by omega) (by omega) (by omega); simp only [low, cost_bind, cost_tick]; omega
  | flat v => simp [low]
  | tag k m x y => simp [low, h4, h5]

theorem low_cost_left (hC : C.Reads κ lo hi f) : ∀ (t : Node) (a b : ℤ), lo ≤ a → b ≤ hi + 1 → a < b → l ≤ a → a ≤ h →
    (low C l h t a b).cost ≤ (2 * t.dep + 1) * (κ + 1) := by
  intro t
  induction t with
  | cold =>
    intro a b h1 h2 h3 h4 h5
    have := hC.least_cost (max l a) (min h (b - 1)) (by omega) (by omega) (by omega)
    simp only [low, dep, cost_bind, cost_tick]; omega
  | flat v => intro a b _ _ _ _ _; simp [low, dep]
  | tag k m x y hx hy =>
    intro a b h1 h2 h3 h4 h5
    have hm := mid_le a b
    simp only [low, cost_bind, cost_tick, cost_ite, cost_pure]
    have e : (2 * (tag k m x y).dep + 1) * (κ + 1) = (2 * max x.dep y.dep + 1) * (κ + 1) + 2 * (κ + 1) := by simp only [dep]; ring
    have dx : (2 * x.dep + 1) * (κ + 1) ≤ (2 * max x.dep y.dep + 1) * (κ + 1) := Nat.mul_le_mul_right _ (by omega)
    have dy : (2 * y.dep + 1) * (κ + 1) ≤ (2 * max x.dep y.dep + 1) * (κ + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [e]
    split_ifs with c1 c2 c3
    · omega
    · have := hx a (mid a b) h1 (by omega) (by omega) h4 h5; omega
    · omega
    · have p := low_cost_one (l := l) (h := h) hC x h1 (show a < mid a b by omega) (by omega) h4 (by omega)
      have q := hy (mid a b) b (by omega) h2 (by omega) (by omega) (by omega)
      omega

theorem low_cost_right (hC : C.Reads κ lo hi f) : ∀ (t : Node) (a b : ℤ), lo ≤ a → b ≤ hi + 1 → a < b → b ≤ h + 1 → l < b →
    (low C l h t a b).cost ≤ (2 * t.dep + 1) * (κ + 1) := by
  intro t
  induction t with
  | cold =>
    intro a b h1 h2 h3 h4 h5
    have := hC.least_cost (max l a) (min h (b - 1)) (by omega) (by omega) (by omega)
    simp only [low, dep, cost_bind, cost_tick]; omega
  | flat v => intro a b _ _ _ _ _; simp [low, dep]
  | tag k m x y hx hy =>
    intro a b h1 h2 h3 h4 h5
    have hm := mid_le a b
    simp only [low, cost_bind, cost_tick, cost_ite, cost_pure]
    have e : (2 * (tag k m x y).dep + 1) * (κ + 1) = (2 * max x.dep y.dep + 1) * (κ + 1) + 2 * (κ + 1) := by simp only [dep]; ring
    have dx : (2 * x.dep + 1) * (κ + 1) ≤ (2 * max x.dep y.dep + 1) * (κ + 1) := Nat.mul_le_mul_right _ (by omega)
    have dy : (2 * y.dep + 1) * (κ + 1) ≤ (2 * max x.dep y.dep + 1) * (κ + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [e]
    split_ifs with c1 c2 c3
    · omega
    · omega
    · have := hy (mid a b) b (by omega) h2 (by omega) h4 h5; omega
    · have p := hx a (mid a b) h1 (by omega) (by omega) (by omega) (by omega)
      have q := low_cost_one (l := l) (h := h) hC y (show lo ≤ mid a b by omega) (by omega) h2 (by omega) h4
      omega

theorem low_cost (hC : C.Reads κ lo hi f) : ∀ (t : Node) (a b : ℤ), lo ≤ a → b ≤ hi + 1 → a < b → l ≤ h → a ≤ h → l < b →
    (low C l h t a b).cost ≤ (4 * t.dep + 1) * (κ + 1) := by
  intro t
  induction t with
  | cold =>
    intro a b h1 h2 h3 h4 h5 h6
    have := hC.least_cost (max l a) (min h (b - 1)) (by omega) (by omega) (by omega)
    simp only [low, dep, cost_bind, cost_tick]; omega
  | flat v => intro a b _ _ _ _ _ _; simp [low, dep]
  | tag k m x y hx hy =>
    intro a b h1 h2 h3 h4 h5 h6
    have hm := mid_le a b
    simp only [low, cost_bind, cost_tick, cost_ite, cost_pure]
    have e : (4 * (tag k m x y).dep + 1) * (κ + 1) = (4 * max x.dep y.dep + 1) * (κ + 1) + 4 * (κ + 1) := by simp only [dep]; ring
    have dx : (4 * x.dep + 1) * (κ + 1) ≤ (4 * max x.dep y.dep + 1) * (κ + 1) := Nat.mul_le_mul_right _ (by omega)
    have dy : (4 * y.dep + 1) * (κ + 1) ≤ (4 * max x.dep y.dep + 1) * (κ + 1) := Nat.mul_le_mul_right _ (by omega)
    split_ifs with c1 c2 c3
    · rw [e]; omega
    · have := hx a (mid a b) h1 (by omega) (by omega) h4 h5 (by omega); rw [e]; omega
    · have := hy (mid a b) b (by omega) h2 (by omega) h4 (by omega) h6; rw [e]; omega
    · have p := low_cost_right (l := l) (h := h) hC x a (mid a b) h1 (by omega) (by omega) (by omega) (by omega)
      have q := low_cost_left (l := l) (h := h) hC y (mid a b) b (by omega) h2 (by omega) (by omega) (by omega)
      have r : (2 * x.dep + 1) * (κ + 1) + (2 * y.dep + 1) * (κ + 1) ≤ (4 * max x.dep y.dep + 1) * (κ + 1) + (κ + 1) := by
        rw [← Nat.add_mul, show (4 * max x.dep y.dep + 1) * (κ + 1) + (κ + 1) = (4 * max x.dep y.dep + 2) * (κ + 1) by ring]
        exact Nat.mul_le_mul_right _ (by omega)
      rw [e]; omega

/-! ### Edits -/

theorem top_cost (hC : C.Reads κ lo hi f) (t : Node) (h1 : lo ≤ a) (h2 : a < b) (h3 : b ≤ hi + 1) : (t.top C a b).cost ≤ κ := by
  cases t with
  | cold => exact hC.least_cost a (b - 1) h1 (by omega) (by omega)
  | flat v => simp [top]
  | tag k m x y => simp [top]

theorem whole_cost (hC : C.Reads κ lo hi f) (set : Bool) (c : ℤ) (t : Node) (h1 : lo ≤ a) (h2 : a < b) (h3 : b ≤ hi + 1) :
    (t.whole C set c a b).cost ≤ κ := by
  have := hC.least_cost a (b - 1) h1 (by omega) (by omega)
  cases set <;> cases t <;> simp [whole, this]

/-- A range that is missed or covered. -/
theorem edit_cost_one (hC : C.Reads κ lo hi f) (set : Bool) (d : ℕ) (c : ℤ) (t : Node) (h1 : lo ≤ a) (h2 : a < b) (h3 : b ≤ hi + 1)
    (h4 : (h < a ∨ b ≤ l) ∨ l ≤ a ∧ b ≤ h + 1) : (edit C set l h d c a b t).cost ≤ κ + 1 := by
  have hw := whole_cost hC set c t h1 h2 h3
  cases d with
  | zero => simp only [edit, cost_bind, cost_tick, cost_ite, cost_pure]; split_ifs <;> omega
  | succ d =>
    simp only [edit, cost_bind, cost_tick, cost_ite, cost_pure]
    generalize (if set = true then c - t.tagOf else c) = c'
    split_ifs with c1 c2
    · omega
    · omega
    · exact absurd h4 (by tauto)

/-- The three bounds together: `j = 2` if one end of the interval is outside of the range, `j = 4` in general. -/
theorem edit_cost_all (hC : C.Reads κ lo hi f) (set : Bool) : ∀ (d : ℕ) (c a b : ℤ) (t : Node), lo ≤ a → a < b → b ≤ hi + 1 →
    ((l ≤ a ∨ b ≤ h + 1) → (edit C set l h d c a b t).cost ≤ (2 * d + 1) * (2 * κ + 1)) ∧ (edit C set l h d c a b t).cost ≤ (4 * d + 1) * (2 * κ + 1) := by
  intro d
  induction d with
  | zero =>
    intro c a b t h1 h2 h3
    have hw := whole_cost hC set c t h1 h2 h3
    have : (edit C set l h 0 c a b t).cost ≤ κ + 1 := by simp only [edit, cost_bind, cost_tick, cost_ite, cost_pure]; split_ifs <;> omega
    constructor <;> intros <;> omega
  | succ d ih =>
    intro c a b t h1 h2 h3
    have e2 : (2 * (d + 1) + 1) * (2 * κ + 1) = (2 * d + 1) * (2 * κ + 1) + 2 * (2 * κ + 1) := by ring
    have e4 : (4 * (d + 1) + 1) * (2 * κ + 1) = (4 * d + 1) * (2 * κ + 1) + 4 * (2 * κ + 1) := by ring
    have e : 2 * ((2 * d + 1) * (2 * κ + 1)) = (4 * d + 1) * (2 * κ + 1) + (2 * κ + 1) := by ring
    by_cases hc : (h < a ∨ b ≤ l) ∨ l ≤ a ∧ b ≤ h + 1
    · have := edit_cost_one (l := l) (h := h) hC set (d + 1) c t h1 h2 h3 hc
      constructor <;> intros <;> omega
    · obtain ⟨n1, n2⟩ := not_or.1 hc
      obtain ⟨h4, h5⟩ := inner n1 n2 h2
      simp only [edit, cost_bind, cost_tick, cost_ite, cost_pure, n1, n2, if_false]
      generalize (if set = true then c - t.tagOf else c) = c'
      have ux := top_cost hC (edit C set l h d c' a (mid a b) t.left).val h1 h4 (by omega)
      have uy := top_cost hC (edit C set l h d c' (mid a b) b t.right).val (show lo ≤ mid a b by omega) h5 h3
      obtain ⟨x2, x4⟩ := ih c' a (mid a b) t.left h1 h4 (by omega)
      obtain ⟨y2, y4⟩ := ih c' (mid a b) b t.right (by omega) h5 h3
      have x1 := edit_cost_one (l := l) (h := h) hC set d c' t.left h1 h4 (by omega)
      have y1 := edit_cost_one (l := l) (h := h) hC set d c' t.right (show lo ≤ mid a b by omega) h5 h3
      rw [e2, e4]
      by_cases p : l ≤ a ∨ b ≤ h + 1
      · have : (edit C set l h d c' a (mid a b) t.left).cost + (edit C set l h d c' (mid a b) b t.right).cost ≤ (2 * d + 1) * (2 * κ + 1) + (κ + 1) := by
          rcases p with p | p
          · by_cases q : mid a b ≤ h + 1
            · have := x1 (Or.inr ⟨p, q⟩); have := y2 (Or.inl (by omega)); omega
            · have := x2 (Or.inl p); have := y1 (Or.inl (Or.inl (by omega))); omega
          · by_cases q : l ≤ mid a b
            · have := x2 (Or.inr (by omega)); have := y1 (Or.inr ⟨q, p⟩); omega
            · have := x1 (Or.inl (Or.inr (by omega))); have := y2 (Or.inr p); omega
        constructor <;> intros <;> omega
      · refine ⟨fun p' => absurd p' p, ?_⟩
        by_cases q1 : mid a b ≤ l
        · have := x1 (Or.inl (Or.inr q1)); omega
        · by_cases q2 : h < mid a b
          · have := y1 (Or.inl (Or.inl q2)); omega
          · have := x2 (Or.inr (by omega)); have := y2 (Or.inl (by omega)); omega

theorem edit_cost (hC : C.Reads κ lo hi f) (set : Bool) (d : ℕ) (c : ℤ) (t : Node) (h1 : lo ≤ a) (h2 : a < b) (h3 : b ≤ hi + 1) :
    (edit C set l h d c a b t).cost ≤ (4 * d + 1) * (2 * κ + 1) := (edit_cost_all hC set d c a b t h1 h2 h3).2

end Node

end RangeLIS.BelowHalf.Store
