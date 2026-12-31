import RangeLIS.Machine.Passes
import RangeLIS.Machine.Derive

/-!
# Arrays

An array is its size and a tree with the elements at the leaves, halved at `m / 2`. The operations are programs in `Steps`, translated as every
other one. They take `O(log m)` steps, but on a machine that is not slowed down (`W = 1`), so with the slowdown `W ≥ L` they are a constant
(`absorb`). This is how everything is handled that a counted program does for free and that is not constant on the machine.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps V

variable {α β : Type}

inductive Tr (α : Type) where
  | leaf (a : α)
  | node (l r : Tr α)

namespace Tr

def get : Tr α → ℕ → ℕ → Steps α
  | leaf a, _, _ => do tick; return a
  | node l r, m, i => do
    tick
    if i < m / 2 then get l (m / 2) i else get r (m - m / 2) (i - m / 2)

def set (x : α) : Tr α → ℕ → ℕ → Steps (Tr α)
  | leaf _, _, _ => do tick; return leaf x
  | node l r, m, i => do
    tick
    if i < m / 2 then
      let l ← set x l (m / 2) i
      return node l r
    else
      let r ← set x r (m - m / 2) (i - m / 2)
      return node l r

/-- A tree of the first `m` elements, and the others. -/
def build (m : ℕ) (l : List α) : Steps (Option (Tr α × List α)) := do
  tick
  if m ≤ 1 then
    match l with
    | [] => return none
    | x :: l => return some (leaf x, l)
  else
    let a ← build (m / 2) l
    match a with
    | none => return none
    | some (a, l) =>
      let b ← build (m - m / 2) l
      match b with
      | none => return none
      | some (b, l) => return some (node a b, l)
termination_by m
decreasing_by all_goals omega

def list : Tr α → List α
  | leaf a => [a]
  | node l r => l.list ++ r.list

/-- The shape of a tree with `m` elements. -/
def Ok : ℕ → Tr α → Prop
  | m, leaf _ => m = 1
  | m, node l r => 2 ≤ m ∧ Ok (m / 2) l ∧ Ok (m - m / 2) r

theorem Ok.length : ∀ {m : ℕ} {t : Tr α}, Ok m t → t.list.length = m
  | _, leaf _, h => h.symm
  | m, node l r, ⟨_, h1, h2⟩ => by simp only [list, List.length_append, h1.length, h2.length]; omega

theorem get_val : ∀ (t : Tr α) (m i : ℕ), Ok m t → i < m → t.list[i]? = some (get t m i).val
  | leaf a, m, i, h, hi => by obtain rfl : i = 0 := by change m = 1 at h; omega
                              simp [list, get]
  | node l r, m, i, ⟨h, h1, h2⟩, hi => by
    have e := h1.length
    by_cases c : i < m / 2
    · simp only [list, get, c, ite_true, val_bind, List.getElem?_append_left (e ▸ c), get_val l _ i h1 c]
    · simp only [list, get, c, ite_false, val_bind]
      rw [List.getElem?_append_right (by omega), e, get_val r _ _ h2 (by omega)]

theorem get_cost : ∀ (t : Tr α) (m i d : ℕ), Ok m t → m ≤ 2 ^ d → (get t m i).cost ≤ d + 1
  | leaf a, m, i, d, _, _ => by simp [get]
  | node l r, m, i, 0, ⟨h, _⟩, hd => by simp at hd; omega
  | node l r, m, i, d + 1, ⟨h, h1, h2⟩, hd => by
    rw [Nat.pow_succ] at hd
    have a := get_cost l (m / 2) i d h1 (by omega)
    have b := get_cost r (m - m / 2) (i - m / 2) d h2 (by omega)
    simp only [get, cost_bind, cost_tick, cost_ite]
    split_ifs <;> omega

theorem set_ok (x : α) : ∀ (t : Tr α) (m i : ℕ), Ok m t → i < m → Ok m (set x t m i).val ∧ (set x t m i).val.list = t.list.set i x
  | leaf a, m, i, h, hi => by obtain rfl : i = 0 := by change m = 1 at h; omega
                              exact ⟨h, rfl⟩
  | node l r, m, i, ⟨h, h1, h2⟩, hi => by
    have e := h1.length
    by_cases c : i < m / 2
    · obtain ⟨a, b⟩ := set_ok x l _ i h1 c
      simp only [set, c, ite_true, val_bind, val_pure, list, b, List.set_append, e]
      exact ⟨⟨h, a, h2⟩, trivial⟩
    · obtain ⟨a, b⟩ := set_ok x r (m - m / 2) (i - m / 2) h2 (by omega)
      simp only [set, c, ite_false, val_bind, val_pure, list, b, List.set_append, e]
      exact ⟨⟨h, h1, a⟩, trivial⟩

theorem set_cost (x : α) : ∀ (t : Tr α) (m i d : ℕ), Ok m t → m ≤ 2 ^ d → (set x t m i).cost ≤ d + 1
  | leaf a, m, i, d, _, _ => by simp [set]
  | node l r, m, i, 0, ⟨h, _⟩, hd => by simp at hd; omega
  | node l r, m, i, d + 1, ⟨h, h1, h2⟩, hd => by
    rw [Nat.pow_succ] at hd
    have a := set_cost x l (m / 2) i d h1 (by omega)
    have b := set_cost x r (m - m / 2) (i - m / 2) d h2 (by omega)
    simp only [set, cost_bind, cost_tick, cost_ite, cost_pure]
    split_ifs <;> simp <;> omega

theorem build_eq (m : ℕ) (l : List α) (h : 1 ≤ m) (h' : m ≤ l.length) :
    ∃ t, (build m l).val = some (t, l.drop m) ∧ Ok m t ∧ t.list = l.take m ∧ (build m l).cost + 1 = 2 * m := by
  induction m using Nat.strongRecOn generalizing l with | ind m ih => ?_
  rw [build.eq_def]
  by_cases c : m ≤ 1
  · obtain rfl : m = 1 := by omega
    cases l with
    | nil => simp at h'
    | cons x l => exact ⟨leaf x, by simp, rfl, by simp [list], by simp⟩
  · obtain ⟨a, a1, a2, a3, a4⟩ := ih (m / 2) (by omega) l (by omega) (by omega)
    obtain ⟨b, b1, b2, b3, b4⟩ := ih (m - m / 2) (by omega) (l.drop (m / 2)) (by omega) (by simp; omega)
    refine ⟨node a b, ?_, ⟨by omega, a2, b2⟩, ?_, ?_⟩
    · simp only [c, ite_false, val_bind, a1, b1, val_pure, List.drop_drop]
      rw [show m / 2 + (m - m / 2) = m by omega]
    · rw [list, a3, b3]
      conv_rhs => rw [show m = m / 2 + (m - m / 2) by omega, List.take_add]
    · simp only [c, ite_false, val_bind, cost_bind, cost_tick, a1, b1, cost_pure]
      omega

end Tr

/-- The size and the tree. -/
abbrev Arr (α : Type) := ℕ × Option (Tr α)

namespace Arr

def Is (p : Arr α) (a : Array α) : Prop := p.1 = a.size ∧ match p.2 with
  | none => a.size = 0
  | some t => Tr.Ok p.1 t ∧ t.list = a.toList

def getD (p : Arr α) (i : ℕ) (d : α) : Steps α := if i < p.1 then match p.2 with
    | none => return d
    | some t => t.get p.1 i
  else return d

def get? (p : Arr α) (i : ℕ) : Steps (Option α) := if i < p.1 then match p.2 with
    | none => return none
    | some t => do
      let x ← t.get p.1 i
      return some x
  else return none

def set (p : Arr α) (i : ℕ) (x : α) : Steps (Arr α) := if i < p.1 then match p.2 with
    | none => return p
    | some t => do
      let t ← t.set x p.1 i
      return (p.1, some t)
  else return p

def ofList (l : List α) : Steps (Arr α) := do
  let m ← lenL l
  if m = 0 then return (0, none)
  else
    let r ← Tr.build m l
    match r with
    | none => return (0, none)
    | some r => return (m, some r.1)

theorem getD_val {p : Arr α} {a : Array α} (h : p.Is a) (i : ℕ) (d : α) : (p.getD i d).val = a.getD i d := by
  obtain ⟨m, t⟩ := p
  obtain ⟨rfl, h2⟩ := h
  cases t with
  | none => change a.size = 0 at h2; have : ¬i < a.size := by omega
            simp [getD, Array.getD, this]
  | some t =>
    by_cases c : i < a.size
    · have := Tr.get_val t _ i h2.1 c
      rw [h2.2] at this
      simp only [getD, c, ite_true, Array.getD, dite_true]
      simpa [c] using this.symm
    · simp [getD, Array.getD, c]

theorem get?_val {p : Arr α} {a : Array α} (h : p.Is a) (i : ℕ) : (p.get? i).val = a[i]? := by
  obtain ⟨m, t⟩ := p
  obtain ⟨rfl, h2⟩ := h
  cases t with
  | none => simp only [get?]; change a.size = 0 at h2; split_ifs <;> simp [h2]
  | some t =>
    by_cases c : i < a.size
    · have := Tr.get_val t _ i h2.1 c
      rw [h2.2] at this
      simp only [get?, c, ite_true, val_bind, val_pure, ← this]
      simp
    · simp [get?, c]

theorem set_is {p : Arr α} {a : Array α} (h : p.Is a) (i : ℕ) (x : α) : (p.set i x).val.Is (a.setIfInBounds i x) := by
  obtain ⟨m, t⟩ := p
  obtain ⟨rfl, h2⟩ := h
  by_cases c : i < a.size
  · cases t with
    | none => change a.size = 0 at h2; omega
    | some t =>
      obtain ⟨h3, h4⟩ := Tr.set_ok x t _ i h2.1 c
      simp only [set, c, ite_true, val_bind, val_pure]
      exact ⟨by simp, h3, by simp [h4, h2.2]⟩
  · rw [Array.setIfInBounds_eq_of_size_le (by omega)]
    simp only [set, c, ite_false, val_pure]
    exact ⟨rfl, h2⟩

theorem ofList_is (l : List α) : (ofList l).val.Is l.toArray ∧ (ofList l).cost ≤ 3 * l.length + 1 := by
  by_cases h : l.length = 0
  · obtain rfl := List.eq_nil_of_length_eq_zero h
    exact ⟨⟨rfl, rfl⟩, by simp [ofList]⟩
  · obtain ⟨t, h1, h2, h3, h4⟩ := Tr.build_eq l.length l (by omega) le_rfl
    simp only [ofList, val_bind, val_lenL, h, ite_false, h1, val_pure, cost_bind, cost_lenL, cost_pure]
    exact ⟨⟨by simp, h2, by simp [h3]⟩, by omega⟩

/-- A read or a write passes one path of the tree. -/
theorem cost_le {p : Arr α} {a : Array α} (h : p.Is a) {d : ℕ} (hd : a.size ≤ 2 ^ d) (i : ℕ) (x : α) :
    (p.getD i x).cost ≤ d + 1 ∧ (p.get? i).cost ≤ d + 1 ∧ (p.set i x).cost ≤ d + 1 := by
  obtain ⟨m, t⟩ := p
  obtain ⟨rfl, h2⟩ := h
  cases t with
  | none => simp only [getD, get?, set]; split_ifs <;> simp
  | some t =>
    have h3 : (t.get a.size i).cost ≤ d + 1 := Tr.get_cost t _ i d h2.1 hd
    have h4 : (t.set x a.size i).cost ≤ d + 1 := Tr.set_cost x t _ i d h2.1 hd
    simp only [getD, get?, set]
    split_ifs <;> simp <;> omega

end Arr

end RangeLIS.Machine

encode RangeLIS.Machine.Tr
translate RangeLIS.Machine.Arr.getD RangeLIS.Machine.Arr.get? RangeLIS.Machine.Arr.set RangeLIS.Machine.Arr.ofList
