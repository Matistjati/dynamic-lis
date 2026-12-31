import RangeLIS.CostModel
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Linarith

/-!
# Short proof: lists of answers of the layers

The programs for one group keep, for each layer, one answer for each pair of a list.  In the proofs a list for `n` pairs is `List.ofFn a` with `a : Fin n → β`.

* `zipT`: two lists, place by place.
* `foldT`: many lists of the same length, place by place, from the last list to the first one.
* `optT`: an operation is called for the places with `some`, and the answers go back to these places.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps

variable {α β γ δ : Type}

/-- `f` must be constant-time. -/
def zipT (f : α → β → γ) : List α → List β → Steps (List γ)
  | a :: A, b :: B => do tick; let r ← zipT f A B; return f a b :: r
  | _, _ => do tick; return []

/-- Place by place over many lists, the last list first; `z` is the start. -/
def foldT (f : β → γ → γ) (z : List γ) : List (List β) → Steps (List γ)
  | [] => do tick; return z
  | A :: As => do tick; let r ← foldT f z As; zipT f A r

/-- The members that are there. -/
def someT : List (Option α) → Steps (List α)
  | [] => do tick; return []
  | none :: U => do tick; someT U
  | some a :: U => do tick; let r ← someT U; return a :: r

/-- Answers go back to the places of the questions. -/
def backT : List (Option α) → List β → Steps (List (Option β))
  | none :: U, B => do tick; let r ← backT U B; return none :: r
  | some _ :: U, b :: B => do tick; let r ← backT U B; return some b :: r
  | _, _ => do tick; return []

/-- The operation `f` for the questions that are there; an empty list makes no call. -/
def optT (f : List α → Steps (List β)) (U : List (Option α)) : Steps (List (Option β)) := do
  let R ← someT U
  match R with
  | [] => mapL (fun _ => none) U
  | _ => do let B ← f R; backT U B

theorem zipT_spec (f : α → β → γ) : ∀ (A : List α) (B : List β), (zipT f A B).val = List.zipWith f A B ∧ (zipT f A B).cost ≤ A.length + 1
  | [], _ => by simp [zipT]
  | _ :: _, [] => by simp [zipT]
  | a :: A, b :: B => by
    obtain ⟨h1, h2⟩ := zipT_spec f A B
    simp only [zipT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, h1, List.length_cons, List.zipWith_cons_cons]
    exact ⟨trivial, by omega⟩

theorem zipWith_ofFn {n : ℕ} (f : α → β → γ) (a : Fin n → α) (b : Fin n → β) : List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn fun i => f (a i) (b i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => by simp

theorem zipT_ofFn {n : ℕ} (f : α → β → γ) (a : Fin n → α) (b : Fin n → β) : (zipT f (List.ofFn a) (List.ofFn b)).val = List.ofFn fun i => f (a i) (b i) := by
  rw [(zipT_spec f _ _).1, zipWith_ofFn]

/-- **`foldT` place by place**, for the lists `a x`, `x ∈ X`. -/
theorem foldT_ofFn {n : ℕ} (f : β → γ → γ) (z : Fin n → γ) (a : δ → Fin n → β) : ∀ X : List δ, (foldT f (List.ofFn z) (X.map fun x => List.ofFn (a x))).val = List.ofFn (fun i => X.foldr (fun x r => f (a x i) r) (z i)) ∧
    (foldT f (List.ofFn z) (X.map fun x => List.ofFn (a x))).cost ≤ X.length * (n + 2) + 1
  | [] => by simp [foldT]
  | x :: X => by
    obtain ⟨h1, h2⟩ := foldT_ofFn f z a X
    have c := (zipT_spec f (List.ofFn (a x)) (List.ofFn fun i => X.foldr (fun x r => f (a x i) r) (z i))).2
    rw [List.length_ofFn] at c
    simp only [List.map_cons, foldT, val_bind, cost_bind, cost_tick, h1, List.length_cons]
    refine ⟨by rw [zipT_ofFn]; rfl, ?_⟩
    have : (X.length + 1) * (n + 2) = X.length * (n + 2) + (n + 2) := by ring
    omega

/-- The members that are there. -/
def there (U : List (Option α)) : List α := U.filterMap id

@[simp] theorem there_nil : there ([] : List (Option α)) = [] := rfl
@[simp] theorem there_none (U : List (Option α)) : there (none :: U) = there U := by simp [there]
@[simp] theorem there_some (a : α) (U : List (Option α)) : there (some a :: U) = a :: there U := by simp [there]
theorem mem_there {U : List (Option α)} {a : α} : a ∈ there U ↔ some a ∈ U := by simp [there]

/-- The answer `b` belongs to the question `u`. -/
def Opt (R : α → β → Prop) (u : Option α) (b : Option β) : Prop := (b = none ∧ u = none) ∨ ∃ x y, u = some x ∧ b = some y ∧ R x y

theorem someT_spec : ∀ U : List (Option α), (someT U).val = (there U) ∧ (someT U).cost ≤ U.length + 1
  | [] => by simp [someT]
  | none :: U => by
    obtain ⟨h1, h2⟩ := someT_spec U
    simp only [someT, val_bind, cost_bind, cost_tick, h1, List.length_cons, there_none]; exact ⟨trivial, by omega⟩
  | some a :: U => by
    obtain ⟨h1, h2⟩ := someT_spec U
    simp only [someT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, h1, List.length_cons, there_some]; exact ⟨trivial, by omega⟩

theorem backT_spec {R : α → β → Prop} : ∀ (U : List (Option α)) (B : List β), List.Forall₂ R (there U) B → List.Forall₂ (Opt R) U (backT U B).val ∧ (backT U B).cost ≤ U.length + 1
  | [], B, _ => by simp [backT]
  | none :: U, B, h => by
    obtain ⟨h1, h2⟩ := backT_spec U B (by simpa using h)
    simp only [backT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons]
    exact ⟨.cons (Or.inl ⟨rfl, rfl⟩) h1, by omega⟩
  | some a :: U, [], h => by rw [there_some] at h; cases h
  | some a :: U, b :: B, h => by
    rw [there_some] at h
    cases h with
    | cons h0 h =>
      obtain ⟨h1, h2⟩ := backT_spec U B h
      simp only [backT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons]
      exact ⟨.cons (Or.inr ⟨a, b, rfl, rfl, h0⟩) h1, by omega⟩

/-- **`optT` is right**; `c` bounds the call. -/
theorem optT_spec {R : α → β → Prop} {f : List α → Steps (List β)} {U : List (Option α)} {c : ℕ} (h : (there U) ≠ [] → List.Forall₂ R (there U) (f (there U)).val ∧ (f (there U)).cost ≤ c) :
    List.Forall₂ (Opt R) U (optT f U).val ∧ (optT f U).cost ≤ c + 2 * U.length + 2 := by
  obtain ⟨s1, s2⟩ := someT_spec U
  unfold optT
  simp only [val_bind, cost_bind, s1]
  cases e : (there U) with
  | nil =>
    refine ⟨?_, by simp only [cost_mapL]; omega⟩
    have : ∀ u ∈ U, u = none := fun u hu => by
      cases u with
      | none => rfl
      | some a => have := mem_there.2 hu; rw [e] at this; simp at this
    simp only [val_mapL]
    clear e s1 s2 h
    induction U with
    | nil => exact .nil
    | cons u U ih => exact .cons (Or.inl ⟨rfl, this u List.mem_cons_self⟩) (ih fun u hu => this u (List.mem_cons_of_mem _ hu))
  | cons a A =>
    obtain ⟨h1, h2⟩ := h (by simp [e])
    rw [e] at h1 h2
    obtain ⟨b1, b2⟩ := backT_spec (R := R) U (f (a :: A)).val (e.symm ▸ h1)
    simp only [val_bind, cost_bind]
    exact ⟨b1, by omega⟩

/-- Lists that stand for the places `0 … n-1`. -/
theorem forall_ofFn {n : ℕ} {R : α → β → Prop} {a : Fin n → α} {B : List β} (h : List.Forall₂ R (List.ofFn a) B) : ∃ b : Fin n → β, B = List.ofFn b ∧ ∀ i, R (a i) (b i) := by
  have l := h.length_eq
  rw [List.length_ofFn] at l
  refine ⟨fun i => B[i.1]'(by omega), List.ext_getElem (by simp; omega) fun i h1 h2 => by simp, fun i => ?_⟩
  have := h.get (i := i.1) (by simp) (by omega)
  simpa using this

theorem list_ofFn (L : List α) : ∃ a : Fin L.length → α, L = List.ofFn a := ⟨L.get, (List.ofFn_get L).symm⟩

theorem forall_ofFn' {n : ℕ} {R : α → β → Prop} {a : Fin n → α} {b : Fin n → β} (h : ∀ i, R (a i) (b i)) : List.Forall₂ R (List.ofFn a) (List.ofFn b) := by
  refine List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => ?_⟩
  simpa using h ⟨i, by simpa using h1⟩

theorem pairwise_ofFn' {n : ℕ} {R : α → α → Prop} {a : Fin n → α} : (List.ofFn a).Pairwise R ↔ ∀ i j, i < j → R (a i) (a j) := List.pairwise_ofFn

/-- The questions that are there, in their order. -/
theorem reduce_pairwise {R : α → α → Prop} {n : ℕ} {u : Fin n → Option α} (h : ∀ i j, i < j → ∀ x ∈ u i, ∀ y ∈ u j, R x y) : (there (List.ofFn u)).Pairwise R := by
  unfold there
  refine List.pairwise_filterMap.2 (pairwise_ofFn'.2 fun i j ij x hx y hy => h i j ij x hx y hy)

theorem reduce_mem {n : ℕ} {u : Fin n → Option α} {x : α} (h : x ∈ (there (List.ofFn u))) : ∃ i, u i = some x := by
  have := mem_there.1 h
  obtain ⟨i, hi⟩ := (List.mem_ofFn' u _).1 this
  exact ⟨i, hi⟩

theorem reduce_length {n : ℕ} (u : Fin n → Option α) : (there (List.ofFn u)).length ≤ n := (List.length_filterMap_le _ _).trans (by simp)

/-- A sum over the questions that are there. -/
theorem reduce_sum {n : ℕ} (u : Fin n → Option α) (w : α → ℕ) (v : Fin n → ℕ) (h : ∀ i, ∀ x ∈ u i, w x ≤ v i) : ((there (List.ofFn u)).map w).sum ≤ (List.ofFn v).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih (fun i => u i.succ) (fun i => v i.succ) fun i => h i.succ
    rw [List.ofFn_succ, List.ofFn_succ, List.sum_cons]
    cases e : u 0 with
    | none => rw [there_none]; omega
    | some x => rw [there_some, List.map_cons, List.sum_cons]; have := h 0 x e; omega

end RangeLIS.Short.Grp
