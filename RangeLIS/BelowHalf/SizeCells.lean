module

public import RangeLIS.CubeBlock.StoreDefs

/-!
# The size of the numbers in the stores of the imported indices

* `CellSum` (`CubeBlock/StoreDefs.lean`): weighted cells, changed by adding `v` at a cell. A node keeps the sum of the cells in one half of its range. `add_size`: one addition raises the
  bound for all nodes by `|v|`, for any cell, also outside of the range. **`Adds.size`**: after `k` additions of 1 or -1 every node is at most `k`, and a rectangle sum, with each of its partial
  sums, at most `(d + 1) ^ 2 k` for the depth `d`.
* `SegMap`: only values that were given are kept (`paint_size`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K3

open RangeLIS RangeLIS.Steps

variable {α : Type}

/-- Everything that the nodes keep has the property `P`. -/
def Tr.All (P : α → Prop) : Tr α → Prop
  | .nil => True
  | .node x l r => P x ∧ l.All P ∧ r.All P

theorem Tr.All.mono {P Q : α → Prop} (h : ∀ x, P x → Q x) : ∀ {t : Tr α}, t.All P → t.All Q
  | .nil, _ => trivial
  | .node .., ⟨a, b, c⟩ => ⟨h _ a, b.mono h, c.mono h⟩

theorem put_all {P Q : α → Prop} {z : α} {f : α → Steps α} (hz : P z) (hf : ∀ x, P x → Q (f x).val) (hPQ : ∀ x, P x → Q x) (c : ℤ) :
    ∀ (k : ℕ) (a b : ℤ) (t : Tr α), t.All P → (put z f c k a b t).val.All Q
  | 0, a, b, t, h => by
    cases t with
    | nil => exact ⟨hf _ hz, trivial, trivial⟩
    | node x l r => exact ⟨hf _ h.1, h.2.1.mono hPQ, h.2.2.mono hPQ⟩
  | k + 1, a, b, t, h => by
    have top : P (t.top z) := by cases t with | nil => exact hz | node x l r => exact h.1
    have l : t.left.All P := by cases t with | nil => trivial | node x l r => exact h.2.1
    have r : t.right.All P := by cases t with | nil => trivial | node x l r => exact h.2.2
    simp only [put, val_bind, val_ite, val_pure]
    split_ifs
    · exact ⟨hf _ top, put_all hz hf hPQ c k _ _ _ l, r.mono hPQ⟩
    · exact ⟨hPQ _ top, l.mono hPQ, put_all hz hf hPQ c k _ _ _ r⟩

def Tr.dep : Tr α → ℕ
  | .nil => 0
  | .node _ l r => max l.dep r.dep + 1

theorem put_dep {z : α} {f : α → Steps α} (c : ℤ) : ∀ (k : ℕ) (a b : ℤ) (t : Tr α), t.dep ≤ k + 1 → (put z f c k a b t).val.dep ≤ k + 1
  | 0, a, b, t, h => by cases t <;> simp_all [put, Tr.dep, Tr.left, Tr.right]
  | k + 1, a, b, t, h => by
    have l : t.left.dep ≤ k + 1 := by cases t with | nil => simp [Tr.left, Tr.dep] | node x l r => simp only [Tr.dep, Tr.left] at h ⊢; omega
    have r : t.right.dep ≤ k + 1 := by cases t with | nil => simp [Tr.right, Tr.dep] | node x l r => simp only [Tr.dep, Tr.right] at h ⊢; omega
    have l' := put_dep (z := z) (f := f) c k a (mid a b) _ l
    have r' := put_dep (z := z) (f := f) c k (mid a b) b _ r
    simp only [put, val_bind, val_ite, val_pure]
    split_ifs <;> simp only [Tr.dep] <;> omega

/-- A sum along a path, with each partial sum. -/
theorem ask_all {P : α → Prop} {g : α → Steps ℤ} {Y : ℤ} (hY : 0 ≤ Y) (hg : ∀ x, P x → |(g x).val| ≤ Y) (s : ℤ) : ∀ (t : Tr α) (a b : ℤ), t.All P → |(ask g s t a b).val| ≤ t.dep * Y
  | .nil, a, b, _ => by simp [ask, Tr.dep]
  | .node x l r, a, b, ⟨h1, h2, h3⟩ => by
    have l' := ask_all hY hg s l a (mid a b) h2
    have r' := ask_all hY hg s r (mid a b) b h3
    have x' := hg x h1
    have m1 : (l.dep : ℤ) * Y ≤ (max l.dep r.dep : ℕ) * Y := mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left _ _) hY
    have m2 : (r.dep : ℤ) * Y ≤ (max l.dep r.dep : ℕ) * Y := mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right _ _) hY
    simp only [ask, val_bind, val_ite, val_pure, Tr.dep]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    split_ifs <;> rw [abs_le] at * <;> omega

theorem paint_size {V : ℤ} (lo hi v : ℤ) (hv : |v| ≤ V) (P : Seg → Prop) (hl : ∀ x, P (.leaf x) ↔ |x| ≤ V) (hn : ∀ l r, P (.node l r) ↔ P l ∧ P r) :
    ∀ (k : ℕ) (a b : ℤ) (t : Seg), P t → P (paint lo hi v k a b t).val
  | 0, a, b, t, h => by
    simp only [paint, val_bind, val_ite]
    split_ifs
    · exact (hl v).2 hv
    · exact h
  | k + 1, a, b, t, h => by
    have l : P t.left := by cases t with | leaf x => exact h | node y z => exact ((hn y z).1 h).1
    have r : P t.right := by cases t with | leaf x => exact h | node y z => exact ((hn y z).1 h).2
    simp only [paint, val_bind, val_ite, val_pure]
    split_ifs
    · exact h
    · exact (hl v).2 hv
    · exact (hn _ _).2 ⟨paint_size lo hi v hv P hl hn k _ _ _ l, paint_size lo hi v hv P hl hn k _ _ _ r⟩

end DynLIS.CubeBlock.K3

namespace DynLIS.CubeBlock.CellSum

open RangeLIS RangeLIS.Steps K3

/-- Every node of both levels is at most `Y`. -/
def Fits (Y : ℤ) (d : CellSum) : Prop := d.t.All (fun u => u.All fun x => |x| ≤ Y) ∧ d.t.All (fun u => u.dep ≤ d.k + 1) ∧ d.t.dep ≤ d.k + 1

theorem empty_size (n : ℕ) (Y : ℤ) : (empty n).val.Fits Y := ⟨trivial, trivial, Nat.zero_le _⟩

/-- **One addition**, at any cell. -/
theorem add_size {Y : ℤ} {d : CellSum} (hY : 0 ≤ Y) (h : d.Fits Y) (e c v : ℤ) : (d.add e c v).val.Fits (Y + |v|) := by
  have v0 := abs_nonneg v
  refine ⟨?_, ?_, put_dep e _ _ _ _ h.2.2⟩
  · refine put_all (P := fun u : Tr ℤ => u.All fun x => |x| ≤ Y) (Q := fun u : Tr ℤ => u.All fun x => |x| ≤ Y + |v|) (z := .nil) trivial (fun u hu => ?_) (fun u hu => hu.mono fun x hx => by omega) e _ _ _ _ h.1
    exact put_all (P := fun x => |x| ≤ Y) (Q := fun x => |x| ≤ Y + |v|) (by simpa using hY) (fun x hx => (abs_add_le x v).trans (by simpa using hx)) (fun x hx => by omega) c _ _ _ _ hu
  · exact put_all (P := fun u : Tr ℤ => u.dep ≤ d.k + 1) (Q := fun u : Tr ℤ => u.dep ≤ d.k + 1) (z := .nil) (Nat.zero_le _) (fun u hu => put_dep c _ _ _ _ hu) (fun _ h => h) e _ _ _ _ h.2.1

/-- **A sum over a rectangle.** -/
theorem sum_size {Y : ℤ} {d : CellSum} (hY : 0 ≤ Y) (h : d.Fits Y) (s t : ℤ) : |(d.sum s t).val| ≤ (d.k + 1) ^ 2 * Y := by
  have both : d.t.All (fun u => (u.All fun x => |x| ≤ Y) ∧ u.dep ≤ d.k + 1) := by
    obtain ⟨h1, h2, -⟩ := h
    revert h1 h2
    generalize d.t = t
    induction t with
    | nil => intros; trivial
    | node x l r ihl ihr => rintro ⟨a, b, c⟩ ⟨a', b', c'⟩; exact ⟨⟨a, a'⟩, ihl b b', ihr c c'⟩
  have Y1 : 0 ≤ ((d.k : ℤ) + 1) * Y := by positivity
  have i := ask_all (g := fun u => K3.ask (fun x => (return x : Steps ℤ)) t u (-d.w) d.w) Y1 (fun u hu => by
    refine (ask_all (g := fun x => (return x : Steps ℤ)) hY (fun x hx => hx) t u _ _ hu.1).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu.2) hY) s d.t (-d.w) d.w both
  refine i.trans ?_
  calc _ ≤ ((d.k : ℤ) + 1) * ((d.k + 1) * Y) := mul_le_mul_of_nonneg_right (by exact_mod_cast h.2.2) Y1
    _ = _ := by ring

/-- What `k` additions of 1 or -1 can make. -/
inductive Adds (n : ℕ) : ℕ → CellSum → Prop
  | empty : Adds n 0 (CellSum.empty n).val
  | add {k : ℕ} {d : CellSum} (e c v : ℤ) (hv : |v| ≤ 1) (h : Adds n k d) : Adds n (k + 1) (d.add e c v).val

theorem Adds.size {n k : ℕ} {d : CellSum} (h : Adds n k d) : d.Fits k ∧ ∀ s t, |(d.sum s t).val| ≤ (d.k + 1) ^ 2 * k := by
  have f : d.Fits k := by
    induction h with
    | empty => exact empty_size n _
    | add e c v hv h ih =>
      have a := add_size (by positivity) ih e c v
      exact ⟨a.1.mono fun u hu => hu.mono fun x hx => by push_cast; omega, a.2⟩
  exact ⟨f, fun s t => sum_size (by positivity) f s t⟩

end DynLIS.CubeBlock.CellSum
