module

public import RangeLIS.CubeOuter.CalmTable

/-!
# The tree that is searched by number: values and steps

`Tr.toList` are the entries in order, `Tr.Ok` says that the stored sizes are right, `Tr.depth` counts the nodes on a path. `grow_spec`: the tree of
the first `n` entries, depth at most `k + 1` for `n ≤ 2 ^ k`, at most `2 n + 1` steps. `get_val`, `set_list`: as for lists; one step for each node on
the path.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O5

open RangeLIS RangeLIS.Steps CubeBlock

variable {α : Type}

def Tr.toList : Tr α → List α
  | nil => []
  | leaf x => [x]
  | node _ l r => l.toList ++ r.toList

def Tr.Ok : Tr α → Prop
  | nil => True
  | leaf _ => True
  | node s l r => s = l.toList.length ∧ l.Ok ∧ r.Ok

def Tr.depth : Tr α → ℕ
  | nil => 1
  | leaf _ => 1
  | node _ l r => max l.depth r.depth + 1

theorem get_val : ∀ (t : Tr α) (i : ℕ), t.Ok → (get t i).val = t.toList[i]? := by
  intro t
  induction t with
  | nil => intro i _; simp [get, Tr.toList]
  | leaf x =>
    intro i _
    by_cases h : i = 0
    · subst h; simp [get, Tr.toList]
    · simp [get, Tr.toList, h]
  | node s l r ihl ihr =>
    intro i h
    obtain ⟨rfl, h1, h2⟩ := h
    simp only [get, val_bind, val_ite, Tr.toList]
    split_ifs with h
    · rw [ihl i h1, List.getElem?_append_left h]
    · rw [ihr _ h2, List.getElem?_append_right (not_lt.1 h)]

theorem get_cost : ∀ (t : Tr α) (i : ℕ), (get t i).cost ≤ t.depth := by
  intro t
  induction t with
  | nil => intro i; simp [get, Tr.depth]
  | leaf x => intro i; simp [get, Tr.depth]
  | node s l r ihl ihr =>
    intro i
    have := ihl i
    have := ihr (i - s)
    simp only [get, cost_bind, cost_tick, cost_ite, Tr.depth]
    split_ifs <;> omega

theorem set_list : ∀ (t : Tr α) (i : ℕ) (y : α), t.Ok →
    (set t i y).val.toList = t.toList.set i y ∧ (set t i y).val.Ok ∧ (set t i y).val.depth = t.depth := by
  intro t
  induction t with
  | nil => intro i y _; simp [set, Tr.toList, Tr.Ok]
  | leaf x =>
    intro i y _
    cases i with
    | zero => simp [set, Tr.toList, Tr.Ok, Tr.depth]
    | succ i => simp [set, Tr.toList, Tr.Ok, Tr.depth]
  | node s l r ihl ihr =>
    intro i y h
    obtain ⟨rfl, h1, h2⟩ := h
    simp only [set, val_bind, val_ite, Tr.toList]
    split_ifs with h
    · obtain ⟨a, b, c⟩ := ihl i y h1
      refine ⟨?_, ⟨?_, b, h2⟩, ?_⟩
      · simp only [val_pure, Tr.toList]
        rw [a, List.set_append_left _ _ h]
      · rw [a, List.length_set]
      · simp only [val_pure, Tr.depth, c]
    · obtain ⟨a, b, c⟩ := ihr (i - l.toList.length) y h2
      refine ⟨?_, ⟨rfl, h1, b⟩, ?_⟩
      · simp only [val_pure, Tr.toList]
        rw [a, List.set_append_right _ _ (not_lt.1 h)]
      · simp only [val_pure, Tr.depth, c]

theorem set_cost : ∀ (t : Tr α) (i : ℕ) (y : α), (set t i y).cost ≤ t.depth := by
  intro t
  induction t with
  | nil => intro i y; simp [set, Tr.depth]
  | leaf x => intro i y; simp only [set, cost_bind, cost_tick, cost_ite, cost_pure, Tr.depth]; split_ifs <;> omega
  | node s l r ihl ihr =>
    intro i y
    have := ihl i y
    have := ihr (i - s) y
    simp only [set, cost_bind, cost_tick, cost_ite, cost_pure, Tr.depth]
    split_ifs <;> omega

theorem grow_spec : ∀ (n : ℕ) (xs : List α), n ≤ xs.length →
    (grow n xs).val.2 = xs.drop n ∧ (grow n xs).val.1.toList = xs.take n ∧ (grow n xs).val.1.Ok ∧
      (∀ k, n ≤ 2 ^ k → (grow n xs).val.1.depth ≤ k + 1) ∧ (1 ≤ n → (grow n xs).cost + 1 ≤ 2 * n) ∧ (grow n xs).cost ≤ 2 * n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro xs hn
    rw [grow.eq_def]
    by_cases h2 : 2 ≤ n
    · obtain ⟨a1, a2, a3, a4, a5, _⟩ := ih (n / 2) (by omega) xs (by omega)
      obtain ⟨b1, b2, b3, b4, b5, _⟩ := ih (n - n / 2) (by omega) (xs.drop (n / 2)) (by rw [List.length_drop]; omega)
      simp only [h2, ↓reduceDIte, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a1]
      rw [← a1] at b5 ⊢
      have a5 := a5 (by omega)
      have b5 := b5 (by omega)
      rw [a1] at b5 ⊢
      refine ⟨?_, ?_, ⟨?_, a3, b3⟩, ?_, ?_, ?_⟩
      · rw [b1, List.drop_drop]; congr 1; omega
      · rw [Tr.toList, a2, b2, ← List.take_add]; congr 1; omega
      · rw [a2, List.length_take]; omega
      · intro k hk
        cases k with
        | zero => omega
        | succ k =>
          rw [pow_succ] at hk
          have := a4 k (by omega)
          have := b4 k (by omega)
          simp only [Tr.depth]; omega
      · intro _; omega
      · omega
    · simp only [h2, ↓reduceDIte, val_bind, cost_bind, cost_tick, val_ite, cost_ite]
      by_cases h0 : n = 0
      · subst h0
        simp [Tr.toList, Tr.Ok, Tr.depth]
      · obtain rfl : n = 1 := by omega
        cases xs with
        | nil => simp at hn
        | cons x xs => simp [Tr.toList, Tr.Ok, Tr.depth]

end DynLIS.CubeOuter.O5
