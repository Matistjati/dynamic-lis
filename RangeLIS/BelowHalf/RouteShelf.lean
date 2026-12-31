module

public import RangeLIS.BelowHalf.RouteStrand
public import RangeLIS.BelowHalf.StoreArr

/-!
# Part 8: the present points of a piece, in the order of their columns

A new installation needs the present points of the piece as a sorted list, and an edit may not read them all. They are kept in an array with sharing (`StoreArr.lean`) with one entry for
each column: the height of the point, or nothing. `Shelf.list` walks only through the paths that were written. After `k` writings it takes `O(k log n)` steps.

`Shelf.Is n x₀ x₁ S Z k`: the shelf `S` for the columns `x₀ … x₁` has the points `Z` after `k` writings. `fill_spec`, `put_spec`, `list_spec`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS Store
open Piece (Turns)
open DynLIS.CubeBlock.K3 (mid mid_le halves)
open DynLIS.CubeOuter (lg)

/-- The points in the columns `[a, b)` of the tree, before the list `Z`. -/
def listTree : Store.Arr (Option ℤ) → ℤ → ℤ → List Point → Steps (List Point)
  | .nil, _, _, Z => do tick; return Z
  | .leaf none, _, _, Z => do tick; return Z
  | .leaf (some h), a, b, Z => do tick; return if a < b then (a, h) :: Z else Z
  | .node l r, a, b, Z => do
    tick
    let Z' ← listTree r (mid a b) b Z
    listTree l a (mid a b) Z'

abbrev Shelf := Table (Option ℤ)

namespace Shelf

/-- The point `z` comes (`up`) or goes. -/
def put (S : Shelf) (z : Point) (up : Bool) : Steps Shelf := Table.put S z.1 (if up then some z.2 else none)

/-- The shelf with these points, for the columns `x₀ … x₁`. -/
def fill (x₀ x₁ : ℤ) : List Point → Steps Shelf
  | [] => do tick; Table.start x₀ x₁
  | z :: Z => do
    tick
    let S ← fill x₀ x₁ Z
    put S z true

def list (S : Shelf) : Steps (List Point) := listTree S.t S.lo (S.hi + 1) []

end Shelf

/-! ### The tree -/

def size {α : Type} : Store.Arr α → ℕ
  | .node l r => size l + size r + 1
  | _ => 1

theorem size_put {α : Type} (i : ℤ) (x : α) : ∀ (d : ℕ) (a b : ℤ) (t : Store.Arr α), size (Store.Arr.put i x d a b t).val ≤ size t + 2 * d
  | 0, a, b, t => by cases t <;> simp [Store.Arr.put, size]
  | d + 1, a, b, t => by
    have h1 := size_put i x d a (mid a b) t.left
    have h2 := size_put i x d (mid a b) b t.right
    simp only [Store.Arr.put, val_bind, val_ite, val_pure]
    split_ifs <;> cases t <;> simp only [size, Store.Arr.left, Store.Arr.right] at h1 h2 ⊢ <;> omega

theorem listTree_cost : ∀ (t : Store.Arr (Option ℤ)) (a b : ℤ) (Z : List Point), (listTree t a b Z).cost = size t
  | .nil, _, _, _ => rfl
  | .leaf none, _, _, _ => rfl
  | .leaf (some _), _, _, _ => rfl
  | .node l r, a, b, Z => by
    simp only [listTree, cost_bind, cost_tick, size, listTree_cost r, listTree_cost l]; omega

/-- The points of the tree, by column, are those that can be looked up. -/
theorem listTree_val : ∀ (t : Store.Arr (Option ℤ)) (a b : ℤ) (Z : List Point), a ≤ b → t.Ok a b → ∃ L, (listTree t a b Z).val = L ++ Z ∧ Sorted L ∧
    ∀ i h, (i, h) ∈ L ↔ (a ≤ i ∧ i < b) ∧ (Store.Arr.look i t a b).val = some (some h)
  | .nil, a, b, Z, _, _ => ⟨[], rfl, .nil, by simp [Store.Arr.look]⟩
  | .leaf none, a, b, Z, _, _ => ⟨[], rfl, .nil, by simp [Store.Arr.look]⟩
  | .leaf (some y), a, b, Z, hab, ok => by
    simp only [Store.Arr.Ok] at ok
    by_cases h : a < b
    · refine ⟨[(a, y)], by simp [listTree, h], List.pairwise_singleton _ _, fun i h' => ?_⟩
      simp only [List.mem_singleton, Prod.mk.injEq, Store.Arr.look, val_bind, val_pure, Option.some.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨le_rfl, h⟩, rfl⟩
      · rintro ⟨h1, rfl⟩; exact ⟨by omega, rfl⟩
    · exact ⟨[], by simp [listTree, h], .nil, fun i h' => by simp only [List.not_mem_nil, false_iff]; omega⟩
  | .node l r, a, b, Z, hab, ok => by
    have hm := mid_le a b
    obtain ⟨R, r1, r2, r3⟩ := listTree_val r (mid a b) b Z (by omega) ok.2
    obtain ⟨L, l1, l2, l3⟩ := listTree_val l a (mid a b) (R ++ Z) (by omega) ok.1
    refine ⟨L ++ R, by simp only [listTree, val_bind, r1, l1, List.append_assoc], List.pairwise_append.2 ⟨l2, r2, ?_⟩, fun i h => ?_⟩
    · rintro ⟨i, h⟩ hi ⟨i', h'⟩ hi'
      have := ((l3 i h).1 hi).1; have := ((r3 i' h').1 hi').1
      change i < i'; omega
    · rw [List.mem_append, l3, r3]
      simp only [Store.Arr.look, val_bind, val_ite]
      by_cases c : i < mid a b
      · rw [if_pos c]
        exact ⟨fun h => h.elim (fun h => ⟨by omega, h.2⟩) fun h => by omega, fun h => Or.inl ⟨by omega, h.2⟩⟩
      · rw [if_neg c]
        exact ⟨fun h => h.elim (fun h => by omega) fun h => ⟨by omega, h.2⟩, fun h => Or.inr ⟨by omega, h.2⟩⟩

/-! ### The shelf -/

variable {n k : ℕ} {x₀ x₁ : ℤ} {S : Shelf} {Z Z' : List Point} {z : Point}

theorem sorted_unique (hZ : Sorted Z) {p q : Point} (hp : p ∈ Z) (hq : q ∈ Z) (h : p.1 = q.1) : p = q := by
  by_contra hne
  have := List.Pairwise.forall_of_forall_of_flip (R := fun p q : Point => p.1 = q.1 → p = q) (fun _ _ _ => rfl)
    (hZ.imp fun {a b} h e => absurd e (ne_of_lt h)) (hZ.imp fun {a b} h e => absurd e.symm (ne_of_lt h))
  exact hne (this hp hq h)

/-- The shelf has the points `Z`, after `k` writings. -/
structure Shelf.Is (n : ℕ) (x₀ x₁ : ℤ) (S : Shelf) (Z : List Point) (k : ℕ) : Prop where
  tab : ∃ F, Table.Is x₀ x₁ S F ∧ ∀ i h, x₀ ≤ i → i ≤ x₁ → (F i = some (some h) ↔ (i, h) ∈ Z)
  size : Route.size S.t ≤ (2 * lg n + 2) * k + 1

theorem table_spec (h : x₀ ≤ x₁) (hn : x₁ - x₀ ≤ n) : Table.Is x₀ x₁ (Table.start (α := Option ℤ) x₀ x₁).val (fun _ => none) ∧
    (Table.start (α := Option ℤ) x₀ x₁).cost ≤ lg n + 2 := by
  obtain ⟨a, b, c, d⟩ := DynLIS.CubeBlock.K3.wide_spec (x₁ - x₀).toNat
  have hl := DynLIS.CubeBlock.K3.lg_mono (show (x₁ - x₀).toNat ≤ n by omega)
  refine ⟨⟨rfl, rfl, ?_, fun n hn => c.trans (Nat.succ_le_succ (DynLIS.CubeBlock.K3.lg_mono (by omega))), trivial, Nat.zero_le _, fun i _ _ => rfl⟩, ?_⟩
  · simp only [Table.start, val_bind, val_pure]; omega
  · simp only [Table.start, cost_bind, cost_pure]; omega

theorem Shelf.put_spec (hn : x₁ - x₀ ≤ n) (H : S.Is n x₀ x₁ Z k) {up : Bool} (ht : Turns up z Z Z') (hZ : Sorted Z) (hZ' : Sorted Z') (hz : x₀ ≤ z.1 ∧ z.1 ≤ x₁) :
    (S.put z up).val.Is n x₀ x₁ Z' (k + 1) ∧ (S.put z up).cost ≤ lg n + 2 := by
  obtain ⟨F, hF, hm⟩ := H.tab
  have hd := hF.small n hn
  generalize hx : (if up then some z.2 else none : Option ℤ) = x
  obtain ⟨p1, p2, p3, p4⟩ := Store.Arr.put_ok z.1 x S.d x₀ (x₁ + 1) S.t hF.ok hF.dep (by have := hF.wide; omega) hz.1 (by omega)
  have hs := size_put z.1 x S.d x₀ (x₁ + 1) S.t
  refine ⟨⟨⟨fun j => if j = z.1 then some x else F j, ⟨hF.lo_eq, hF.hi_eq, hF.wide, hF.small, ?_, ?_, fun i i1 i2 => ?_⟩, fun i h i1 i2 => ?_⟩, ?_⟩, ?_⟩
  · simp only [Shelf.put, Table.put, val_bind, val_pure, hF.lo_eq, hF.hi_eq, hx]; exact p1
  · simp only [Shelf.put, Table.put, val_bind, val_pure, hF.lo_eq, hF.hi_eq, hx]; exact p2
  · simp only [Shelf.put, Table.put, val_bind, val_pure, hF.lo_eq, hF.hi_eq, hx]
    rw [p4 i i1 (by omega), hF.val i i1 i2]
  · simp only
    cases up with
    | true =>
      obtain ⟨h1, rfl⟩ := ht
      by_cases e : i = z.1
      · subst hx
        rw [if_pos e]
        simp only [↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl; rw [e]; exact h1
        · intro h'; exact congrArg Prod.snd (sorted_unique hZ' h1 h' e.symm)
      · rw [if_neg e, hm i h i1 i2, List.mem_erase_of_ne (fun h' => e (congrArg Prod.fst h'))]
    | false =>
      obtain ⟨h1, rfl⟩ := ht
      by_cases e : i = z.1
      · subst hx
        rw [if_pos e]
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_iff]
        intro h'
        have h2 := sorted_unique hZ h1 (List.mem_of_mem_erase h') e.symm
        have nd : Z.Nodup := hZ.imp fun h e => h.ne (congrArg Prod.fst e)
        rw [← h2] at h'
        exact nd.not_mem_erase h'
      · rw [if_neg e, hm i h i1 i2, List.mem_erase_of_ne (fun h' => e (congrArg Prod.fst h'))]
  · simp only [Shelf.put, Table.put, val_bind, val_pure, hF.lo_eq, hF.hi_eq, hx]
    have := H.size
    rw [Nat.mul_succ]; omega
  · simp only [Shelf.put, Table.put, cost_bind, cost_pure, hF.lo_eq, hF.hi_eq, hx]; omega

theorem Shelf.fill_spec (h : x₀ ≤ x₁) (hn : x₁ - x₀ ≤ n) : ∀ {Z : List Point}, Sorted Z → (∀ z ∈ Z, x₀ < z.1 ∧ z.1 ≤ x₁) →
    (Shelf.fill x₀ x₁ Z).val.Is n x₀ x₁ Z Z.length ∧ (Shelf.fill x₀ x₁ Z).cost ≤ (lg n + 3) * (Z.length + 1)
  | [], _, _ => by
    obtain ⟨a, b⟩ := table_spec h hn
    refine ⟨⟨⟨_, by simpa [Shelf.fill] using a, by simp⟩, by simp [Shelf.fill, Table.start, Route.size]⟩, ?_⟩
    simp only [Shelf.fill, cost_bind, cost_tick, List.length_nil]; omega
  | z :: Z, hZ, hi => by
    obtain ⟨a, b⟩ := Shelf.fill_spec h hn (List.Pairwise.of_cons hZ) fun z hz => hi z (by simp [hz])
    have hz := hi z (by simp)
    obtain ⟨c, d⟩ := Shelf.put_spec (z := z) (up := true) (Z' := z :: Z) hn a ⟨by simp, by simp⟩ (List.Pairwise.of_cons hZ) hZ ⟨hz.1.le, hz.2⟩
    refine ⟨by simpa [Shelf.fill] using c, ?_⟩
    simp only [Shelf.fill, cost_bind, cost_tick, List.length_cons]
    rw [Nat.mul_succ]; omega

theorem Shelf.list_spec (h : x₀ ≤ x₁) (H : S.Is n x₀ x₁ Z k) (hZ : Sorted Z) (hi : ∀ z ∈ Z, x₀ < z.1 ∧ z.1 ≤ x₁) :
    S.list.val = Z ∧ S.list.cost ≤ (2 * lg n + 2) * k + 1 := by
  obtain ⟨F, hF, hm⟩ := H.tab
  obtain ⟨L, a, b, c⟩ := listTree_val S.t x₀ (x₁ + 1) [] (by omega) hF.ok
  refine ⟨?_, by rw [Shelf.list, listTree_cost]; exact H.size⟩
  rw [Shelf.list, hF.lo_eq, hF.hi_eq, a, List.append_nil]
  refine List.Pairwise.eq_of_mem_iff b hZ fun p => ?_
  rw [show p = (p.1, p.2) from rfl, c]
  constructor
  · rintro ⟨h1, h2⟩
    rw [hF.val _ h1.1 (by omega)] at h2
    exact (hm _ _ h1.1 (by omega)).1 h2
  · intro hp
    have := hi _ hp
    exact ⟨by simp only at this; omega, by rw [hF.val _ this.1.le this.2]; exact (hm _ _ this.1.le this.2).2 hp⟩

end RangeLIS.BelowHalf.Route
