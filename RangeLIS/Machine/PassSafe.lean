import RangeLIS.Machine.Arr
import Mathlib.Tactic.Linarith

/-!
# The conditions of the passes

What a pass over a list needs: the numbers up to the length fit into a word, and the function that it gets is only called on elements of the list.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps C.RangeLIS.Steps

variable {α β : Type}

theorem Setting.nat {σ : Setting} {a : ℕ} (h : a ≤ 2 ^ (σ.L - 1)) : σ.fits a := σ.small _ (by rwa [Int.natAbs_natCast])

theorem Setting.lim_fits {σ : Setting} {a : ℕ} (h : a ≤ σ.lim) : σ.fits a := Setting.nat (h.trans σ.lim_le)

variable (σ : Setting)

theorem lenL_safe {l : List α} (h : l.length ≤ 2 ^ (σ.L - 1)) : lenL.Safe σ α l :=
  ⟨fun l => l.length ≤ 2 ^ (σ.L - 1), h, fun l h => ⟨fun x xs e => by subst e; simp only [List.length_cons] at h; omega, fun x xs e y ey => by
    subst e ey; exact Setting.nat (by simpa using h)⟩⟩

theorem mapL_safe {f : α → β} {l : List α} {D : α → Prop} (h : ∀ x ∈ l, D x) : mapL.Safe σ α β f l D :=
  ⟨fun l => ∀ x ∈ l, D x, h, fun l h => ⟨fun x xs e y hy => h y (e ▸ List.mem_cons_of_mem _ hy), fun x xs e => h x (e ▸ List.mem_cons_self)⟩⟩

theorem filterL_safe {p : α → Bool} {l : List α} {D : α → Prop} (h : ∀ x ∈ l, D x) : filterL.Safe σ α p l D :=
  ⟨fun l => ∀ x ∈ l, D x, h, fun l h => ⟨fun x xs e y hy => h y (e ▸ List.mem_cons_of_mem _ hy), fun x xs e => h x (e ▸ List.mem_cons_self)⟩⟩

theorem traverseL_safe {f : α → Steps β} {l : List α} {D : α → Prop} (h : ∀ x ∈ l, D x) : traverseL.Safe σ α β f l D :=
  ⟨fun l => ∀ x ∈ l, D x, h, fun l h => ⟨fun x xs e => h x (e ▸ List.mem_cons_self), fun x xs e y hy => h y (e ▸ List.mem_cons_of_mem _ hy)⟩⟩

theorem ofList_safe {l : List α} (h : l.length ≤ 2 ^ (σ.L - 1)) : C.RangeLIS.Machine.Arr.ofList.Safe σ α l := lenL_safe σ h

/-- `fits` of a sum or product of natural numbers that is at most something small. -/
macro "small" : tactic => `(tactic| (first | assumption | exact Setting.nat (by omega) | exact Setting.nat (by nlinarith)))

end RangeLIS.Machine
