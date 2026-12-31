import RangeLIS.Machine.Translate
import RangeLIS.Machine.Switch

/-!
# The passes of the cost model

The passes of `RangeLIS/CostModel.lean` are defined by a value and a count. Here are equations that say how they do it, step by step; they are
exact, value and count, and `translate` takes them in place of the definitions.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps

variable {α β : Type}

theorem ext {a b : Steps α} (h : a.val = b.val) (h' : a.cost = b.cost) : a = b := by cases a; cases b; simp_all

@[cert_eqn] theorem lenL_eqn (l : List α) : lenL l = (match l with
    | [] => do tick; return 0
    | _ :: l => do
      tick
      let r ← lenL l
      return r + 1) := by cases l <;> exact ext (by simp) (by simp; try omega)

@[cert_eqn] theorem mapL_eqn (f : α → β) (l : List α) : mapL f l = (match l with
    | [] => do tick; return []
    | x :: l => do
      tick
      let r ← mapL f l
      return f x :: r) := by cases l <;> exact ext (by simp) (by simp; try omega)

@[cert_eqn] theorem filterL_eqn (p : α → Bool) (l : List α) : filterL p l = (match l with
    | [] => do tick; return []
    | x :: l => do
      tick
      let r ← filterL p l
      return if p x then x :: r else r) := by cases l <;> exact ext (by simp [List.filter_cons]) (by simp; try omega)

@[cert_eqn] theorem appendL_eqn (l l' : List α) : appendL l l' = (match l with
    | [] => do tick; return l'
    | x :: l => do
      tick
      let r ← appendL l l'
      return x :: r) := by cases l <;> exact ext (by simp) (by simp; try omega)

@[cert_eqn] theorem takeL_eqn (k : ℕ) (l : List α) : takeL k l = (match k with
    | 0 => do tick; return []
    | k + 1 => do
      tick
      match l with
      | [] => takeL k []
      | x :: l => do
        let r ← takeL k l
        return x :: r) := by cases k <;> cases l <;> exact ext (by simp) (by simp; try omega)

@[cert_eqn] theorem dropL_eqn (k : ℕ) (l : List α) : dropL k l = (match k with
    | 0 => do tick; return l
    | k + 1 => do
      tick
      match l with
      | [] => dropL k []
      | _ :: l => dropL k l) := by cases k <;> cases l <;> exact ext (by simp) (by simp; try omega)

@[cert_eqn] theorem replicateL_eqn (k : ℕ) (x : α) : replicateL k x = (match k with
    | 0 => do tick; return []
    | k + 1 => do
      tick
      let r ← replicateL k x
      return x :: r) := by cases k <;> exact ext (by simp [List.replicate_succ]) (by simp; try omega)

@[cert_eqn] theorem and_eqn (a b : Bool) : (a && b) = if a then b else false := by cases a <;> rfl
@[cert_eqn] theorem or_eqn (a b : Bool) : (a || b) = if a then true else b := by cases a <;> rfl

end RangeLIS.Machine

translate RangeLIS.Steps.lenL RangeLIS.Steps.mapL RangeLIS.Steps.filterL RangeLIS.Steps.appendL RangeLIS.Steps.takeL RangeLIS.Steps.dropL
  RangeLIS.Steps.replicateL RangeLIS.Steps.traverseL
