module

public import RangeLIS.BelowHalf.StoreContracts

/-!
# Part 3, stores: the tree of the lazy store

The programs are in `StoreDefs.lean`; depth and steps are in `StoreCost.lean`, the store itself is in `StoreVec.lean`.

* `Node.val f t a b i`: the value that the tree `t` over `[a, b)` gives to `i`, if untouched ranges have the values of `f`. `read_val`, `read_cost`.
* `Node.Right`: the number `m` of every split range is its least value. `low_val`: then `low` is right. Values never need this, so stores of
  which no minimum is asked are right with any `m`.
* `edit_val`, `edit_right`: what an edit does to the values and to the minima.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Store

open Steps
open DynLIS.CubeBlock.K3 (mid mid_le halves)

/-! ### Least values -/

variable {f g : ℤ → ℤ} {l h m k u v c lo hi a b i : ℤ} {C : Cold} {κ d : ℕ}

theorem IsLow.shift (H : IsLow g l h v) (e : ∀ i, l ≤ i → i ≤ h → f i = k + g i) : IsLow f l h (k + v) := by
  obtain ⟨⟨i, h1, h2, rfl⟩, h3⟩ := H
  exact ⟨⟨i, h1, h2, e i h1 h2⟩, fun j j1 j2 => by have := h3 j j1 j2; rw [e j j1 j2]; omega⟩

theorem IsLow.congr (H : IsLow g l h v) (e : ∀ i, l ≤ i → i ≤ h → f i = g i) : IsLow f l h v := by
  simpa using H.shift (k := 0) fun i h1 h2 => by rw [e i h1 h2, zero_add]

theorem IsLow.join (H : IsLow f l (m - 1) u) (H' : IsLow f m h v) : IsLow f l h (min u v) := by
  obtain ⟨⟨i, h1, h2, e1⟩, h3⟩ := H
  obtain ⟨⟨j, h4, h5, e2⟩, h6⟩ := H'
  constructor
  · rcases le_total u v with h | h
    · exact ⟨i, h1, by omega, by omega⟩
    · exact ⟨j, by omega, h5, by omega⟩
  · intro x x1 x2
    by_cases hx : x < m
    · have := h3 x x1 (by omega); omega
    · have := h6 x (by omega) x2; omega

namespace Node

/-! ### Values -/

def val (f : ℤ → ℤ) : Node → ℤ → ℤ → ℤ → ℤ
  | cold, _, _, i => f i
  | flat v, _, _, _ => v
  | tag k _ l r, a, b, i => k + if i < mid a b then l.val f a (mid a b) i else r.val f (mid a b) b i

theorem val_split (t : Node) : t.val f a b i = t.tagOf + if i < mid a b then t.left.val f a (mid a b) i else t.right.val f (mid a b) b i := by
  cases t <;> simp [val, tagOf, left, right]

theorem read_val (h : (C.at' i).val = f i) : ∀ (t : Node) (a b : ℤ), (read C i t a b).val = t.val f a b i := by
  intro t
  induction t with
  | cold => intro a b; simp [read, val, h]
  | flat v => intro a b; simp [read, val]
  | tag k m x y hx hy =>
    intro a b
    simp only [read, val, val_bind, val_ite, val_pure, hx, hy]
    split_ifs <;> rfl

theorem whole_val (set : Bool) (t : Node) : (t.whole C set c a b).val.val f a b i = if set then c else t.val f a b i + c := by
  cases set
  · cases t <;> simp only [whole, Bool.false_eq_true, ↓reduceIte, val_bind, val_pure, val]
    · split_ifs <;> omega
    · omega
  · simp [whole, val]

theorem edit_val (set : Bool) (l h : ℤ) : ∀ (d : ℕ) (c a b : ℤ) (t : Node), b - a ≤ 2 ^ d → a ≤ i → i < b →
    (edit C set l h d c a b t).val.val f a b i = if l ≤ i ∧ i ≤ h then (if set then c else t.val f a b i + c) else t.val f a b i := by
  intro d
  induction d with
  | zero =>
    intro c a b t hd h1 h2
    rw [pow_zero] at hd
    simp only [edit, val_bind, val_ite, val_pure]
    by_cases hm : h < a ∨ b ≤ l
    · rw [ite_eq_left hm, ite_eq_right (by omega)]
    · rw [ite_eq_right hm, whole_val, ite_eq_left (c := l ≤ i ∧ i ≤ h) (by omega)]
  | succ d ih =>
    intro c a b t hd h1 h2
    obtain ⟨h3, h4⟩ := halves hd
    simp only [edit, val_bind, val_ite, val_pure]
    by_cases hm : h < a ∨ b ≤ l
    · rw [ite_eq_left hm, ite_eq_right (by omega)]
    rw [ite_eq_right hm]
    by_cases hc : l ≤ a ∧ b ≤ h + 1
    · rw [ite_eq_left hc, whole_val, ite_eq_left (c := l ≤ i ∧ i ≤ h) (by omega)]
    rw [ite_eq_right hc]
    simp only [val]
    rw [val_split t]
    by_cases hi : i < mid a b
    · simp only [hi, ↓reduceIte]
      rw [ih _ _ _ _ h3 h1 hi]
      cases set <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> omega
    · simp only [hi, ↓reduceIte]
      rw [ih _ _ _ _ h4 (by omega) h2]
      cases set <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> omega

/-! ### Minima -/

/-- Every split range knows its least value. -/
def Right (f : ℤ → ℤ) : Node → ℤ → ℤ → Prop
  | tag k m l r, a, b => IsLow ((tag k m l r).val f a b) a (b - 1) m ∧ l.Right f a (mid a b) ∧ r.Right f (mid a b) b
  | _, _, _ => True

theorem Right.halves {t : Node} (H : t.Right f a b) : t.left.Right f a (mid a b) ∧ t.right.Right f (mid a b) b := by
  cases t with
  | cold => exact ⟨trivial, trivial⟩
  | flat v => exact ⟨trivial, trivial⟩
  | tag k m l r => exact H.2

theorem isLow_const (hab : a ≤ b) (v : ℤ) : IsLow (fun _ => v) a b v := ⟨⟨a, le_rfl, hab, rfl⟩, fun _ _ _ => le_rfl⟩

theorem top_val (hC : C.Mins lo hi f) {t : Node} (H : t.Right f a b) (h1 : lo ≤ a) (h2 : a < b) (h3 : b ≤ hi + 1) :
    IsLow (t.val f a b) a (b - 1) (t.top C a b).val := by
  cases t with
  | cold => exact hC a (b - 1) h1 (by omega) (by omega)
  | flat v => exact isLow_const (by omega) v
  | tag k m l r => exact H.1

theorem whole_right (hC : C.Mins lo hi f) (set : Bool) (c : ℤ) {t : Node} (H : t.Right f a b) (h1 : lo ≤ a) (h2 : a < b) (h3 : b ≤ hi + 1) :
    (t.whole C set c a b).val.Right f a b := by
  cases set
  · cases t with
    | cold =>
      have := hC a (b - 1) h1 (by omega) (by omega)
      refine ⟨?_, trivial, trivial⟩
      exact this.shift fun i _ _ => by simp [val]
    | flat v => exact trivial
    | tag k m l r =>
      refine ⟨?_, H.2⟩
      rw [add_comm m c]
      exact H.1.shift fun i _ _ => by simp only [val]; omega
  · exact trivial

/-- A range that is met and not covered has two nonempty halves. -/
theorem inner (h1 : ¬ (h < a ∨ b ≤ l)) (h2 : ¬ (l ≤ a ∧ b ≤ h + 1)) (h3 : a < b) : a < mid a b ∧ mid a b < b := by
  have := mid_le a b; omega

theorem edit_right (hC : C.Mins lo hi f) (set : Bool) (l h : ℤ) : ∀ (d : ℕ) (c a b : ℤ) (t : Node), t.Right f a b → lo ≤ a → a < b → b ≤ hi + 1 →
    (edit C set l h d c a b t).val.Right f a b := by
  intro d
  induction d with
  | zero =>
    intro c a b t H h1 h2 h3
    simp only [edit, val_bind, val_ite, val_pure]
    split_ifs
    · exact H
    · exact whole_right hC set c H h1 h2 h3
  | succ d ih =>
    intro c a b t H h1 h2 h3
    simp only [edit, val_bind, val_ite, val_pure]
    generalize (if set = true then c - t.tagOf else c) = c'
    split_ifs with hm hc
    · exact H
    · exact whole_right hC set c H h1 h2 h3
    · obtain ⟨h4, h5⟩ := inner hm hc h2
      have hx := ih c' a (mid a b) t.left H.halves.1 h1 h4 (by omega)
      have hy := ih c' (mid a b) b t.right H.halves.2 (by omega) h5 h3
      refine ⟨?_, hx, hy⟩
      have ux := top_val hC hx h1 h4 (by omega)
      have uy := top_val hC hy (by omega) h5 h3
      refine IsLow.shift (IsLow.join (ux.congr (f := fun i => if i < mid a b then _ else _) fun i i1 i2 => ?_)
        (uy.congr (f := fun i => if i < mid a b then _ else _) fun i i1 i2 => ?_)) fun i _ _ => rfl
      · simp only [show i < mid a b by omega, ↓reduceIte]
      · simp only [show ¬ i < mid a b by omega, ↓reduceIte]

theorem low_val (hC : C.Mins lo hi f) (l h : ℤ) : ∀ (t : Node) (a b : ℤ), t.Right f a b → lo ≤ a → b ≤ hi + 1 → max l a ≤ min h (b - 1) →
    IsLow (t.val f a b) (max l a) (min h (b - 1)) (low C l h t a b).val := by
  intro t
  induction t with
  | cold => intro a b _ h1 h2 h3; exact hC _ _ (by omega) h3 (by omega)
  | flat v => intro a b _ h1 h2 h3; exact isLow_const h3 v
  | tag k m x y hx hy =>
    intro a b H h1 h2 h3
    have hm := mid_le a b
    simp only [low, val_bind, val_ite, val_pure]
    split_ifs with c1 c2 c3
    · rw [max_eq_right c1.1, min_eq_right (by omega)]; exact H.1
    · have := hx a (mid a b) H.2.1 h1 (by omega) (by omega)
      rw [show min h (mid a b - 1) = min h (b - 1) by omega] at this
      exact this.shift fun i _ i2 => by simp only [val, show i < mid a b by omega, ↓reduceIte]
    · have := hy (mid a b) b H.2.2 (by omega) h2 (by omega)
      rw [show max l (mid a b) = max l a by omega] at this
      exact this.shift fun i i1 _ => by simp only [val, show ¬ i < mid a b by omega, ↓reduceIte]
    · have p := hx a (mid a b) H.2.1 h1 (by omega) (by omega)
      have q := hy (mid a b) b H.2.2 (by omega) h2 (by omega)
      rw [show min h (mid a b - 1) = mid a b - 1 by omega] at p
      rw [show max l (mid a b) = mid a b by omega] at q
      refine IsLow.shift (IsLow.join (p.congr (f := fun i => if i < mid a b then _ else _) fun i i1 i2 => ?_)
        (q.congr (f := fun i => if i < mid a b then _ else _) fun i i1 i2 => ?_)) fun i _ _ => rfl
      · simp only [show i < mid a b by omega, ↓reduceIte]
      · simp only [show ¬ i < mid a b by omega, ↓reduceIte]

end Node

end RangeLIS.BelowHalf.Store
