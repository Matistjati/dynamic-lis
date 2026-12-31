import RangeLIS.PaperText.DBackRing
import RangeLIS.PaperText.DBackgroundProof

/-! # "Every single assignment: copies in the background", 7: one event on one copy, and what a log says

`apply_spec`: `External` and `Local` on a stored copy, with the price in the units of the text. `Leads H f l H' f'`: the events of the log `l` lead from the point sets `H` and the profile `f`
to `H'` and `f'`. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps Background

variable {c : Par} {Q τ b1 lam β B g : ℕ} {b2 : ℕ → ℕ → ℕ} {χ : Fin Q → ℕ} {Sc : Scores c.S c.M c.Y τ b1 b2} {Dc : Dict c.Y τ}

/-- "There is a number `G` such that an external event takes at most `G` steps, a local event at most `G(S+⌊M/S⌋)` and a build at most `G(M+1)`." `g` is such a number. -/
structure IsBudget (c : Par) (Q lam τ B β g : ℕ) : Prop where
  ext : extPrice Q c.M lam τ ≤ g
  loc : locPrice Q c.S c.M lam τ B ≤ g * VV c.S c.M
  build : β ≤ g * (c.M + 1)

/-- The entry `it` of the log is right for an event that changes the point set of the block from `P` to `P'` and the profile before it from `f` to `f'`. -/
def ItemOk (c : Par) (Dc : Dict c.Y τ) (P P' : Finset (ℕ × ℕ)) (f f' : ℕ → ℕ) : Item Dc → Prop
  | .ext t t' a b up => P' = P ∧ ∃ t0 t1, f = cnt t0 ∧ f' = cnt t1 ∧ Dc.rep t0 t ∧ Dc.rep t1 t' ∧ IsProf c.Y f ∧ IsProf c.Y f' ∧ Moves c.Y f f' a b up
  | .loc t p up => f' = f ∧ ∃ t0, f = cnt t0 ∧ Dc.rep t0 t ∧ IsProf c.Y f ∧ if up then p ∉ P ∧ P' = insert p P else p ∉ P' ∧ P = insert p P'

/-- The point sets of a copy after the event: "external events do not count for the age". -/
def Item.hist (it : Item Dc) (P' : Finset (ℕ × ℕ)) (H : Hist) : Hist := match it with
  | .ext .. => H
  | .loc .. => P' :: H

/-- "logged external event: `1`, logged local event: `V = S+⌊M/S⌋`". -/
def Item.units (S M : ℕ) : Item Dc → ℕ
  | .ext .. => 1
  | .loc .. => VV S M

theorem Item.units_pos (hS : 1 ≤ c.S) (it : Item Dc) : 1 ≤ it.units c.S c.M := by
  cases it with
  | ext => exact le_rfl
  | loc => exact hS.trans (Nat.le_add_right _ _)

/-- **One event on one stored copy** (`thm:block`), with the price in units: at most `g` steps for each unit. -/
theorem apply_spec (hS : 2 ≤ c.S) (hl : 1 ≤ lam) (hlam : c.Y + 1 ≤ 2 ^ lam) (hB1 : b1 ≤ B) (hB : ∀ D r, IsScale c.S c.M D → 2 * c.S ≤ D → r * D ≤ c.M → b2 D r ≤ B)
    (hg : IsBudget c Q lam τ B β g) {it : Item Dc} {P P' : Finset (ℕ × ℕ)} {r : Hist} {f f' : ℕ → ℕ} (g1 : GoodHist c.S c.M c.Y χ (P :: r)) (g2 : GoodHist c.S c.M c.Y χ (it.hist P' (P :: r)))
    (hi : ItemOk c Dc P P' f f' it) {s : Slot Q Sc Dc} (hs : Stored c χ Sc Dc lam (P :: r) f s) :
    let R := applyW Sc Dc (4 * c.S * Q + c.S + 2) s it
    Stored c χ Sc Dc lam (it.hist P' (P :: r)) f' R.val.1 ∧ (∀ a b, R.val.2 = some (a, b) → a ≤ b ∧ b ≤ c.Y) ∧
    (∀ z ≤ c.Y, InI R.val.2 z ↔ fo c.M P' f' z ≠ fo c.M P f z) ∧ R.cost ≤ g * it.units c.S c.M := by
  have hS1 : 1 ≤ c.S := by omega
  have hSM : c.S ≤ c.M := by unfold Par.M; rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hY : 1 ≤ c.Y := Nat.mul_pos (by omega) (Nat.succ_pos _)
  cases it with
  | ext t t' a b up =>
    obtain ⟨rfl, t0, t1, rfl, rfl, h1, h2, h3, h4, h5⟩ := hi
    obtain ⟨x1, x2, x3, x4⟩ := externalS_spec (C := viewOf c.S c.M c.Y χ (P' :: r) P' (cnt t0)) (f := cnt t0) (g := cnt t1) (rfo := Dc.rank t) (rfn := Dc.rank t') (Sc := Sc)
      (g1.view hS1 hSM hY (by simp) h3) (g1.cov P' (by simp)) h3 h4 h5 hs.copy (fun z hz => Dc.rank_ok h1 z hz) (fun z hz => Dc.rank_ok h2 z hz) hl hlam
    intro R
    simp only [R, applyW, val_bind, cost_bind, val_pure, cost_pure, add_zero]
    refine ⟨⟨x1, hs.ks, hs.age⟩, x2, x3, ?_⟩
    change (externalS Sc (Dc.rank t) (Dc.rank t') a b up s.G).cost ≤ g * 1
    change (externalS Sc (Dc.rank t) (Dc.rank t') a b up s.G).cost ≤ 9200 * ((Q + 1) * (Nat.log 2 c.M + 1) * (lam ^ 2 * (lam + 2 * τ))) at x4
    have := hg.ext; unfold extPrice at this; omega
  | loc t p up =>
    obtain ⟨rfl, t0, rfl, h1, h3, h5⟩ := hi
    obtain ⟨u1, u2, u3, u4⟩ := local_slot (B := B) (p := p) (up := up) hS h3 g1 g2 h5 hl hlam hB1 hB hs (rf := Dc.rank t) (fun z hz => Dc.rank_ok h1 z hz)
    intro R
    simp only [R, applyW, val_bind, cost_bind, val_pure, cost_pure, add_zero]
    exact ⟨u1, u2, u3, by have := hg.loc; change _ ≤ g * VV c.S c.M; omega⟩

/-- **The log leads from `H`, `f` to `H'`, `f'`**, and every event of it meets all hypotheses of `thm:block`. -/
inductive Leads (c : Par) (χ : Fin Q → ℕ) (Dc : Dict c.Y τ) : Hist → (ℕ → ℕ) → List (Item Dc) → Hist → (ℕ → ℕ) → Prop
  | nil {H f} : Leads c χ Dc H f [] H f
  | cons {P P' r f f' it l H2 f2} : GoodHist c.S c.M c.Y χ (P :: r) → GoodHist c.S c.M c.Y χ (it.hist P' (P :: r)) → ItemOk c Dc P P' f f' it →
      Leads c χ Dc (it.hist P' (P :: r)) f' l H2 f2 → Leads c χ Dc (P :: r) f (it :: l) H2 f2

/-- "append it to the log" -/
theorem Leads.snoc {H0 : Hist} {f0 : ℕ → ℕ} {l : List (Item Dc)} {P P' : Finset (ℕ × ℕ)} {r : Hist} {f f' : ℕ → ℕ} {it : Item Dc} (h : Leads c χ Dc H0 f0 l (P :: r) f)
    (g1 : GoodHist c.S c.M c.Y χ (P :: r)) (g2 : GoodHist c.S c.M c.Y χ (it.hist P' (P :: r))) (hi : ItemOk c Dc P P' f f' it) : Leads c χ Dc H0 f0 (l ++ [it]) (it.hist P' (P :: r)) f' := by
  generalize e : P :: r = H at h
  induction h with
  | nil => subst e; exact .cons g1 g2 hi .nil
  | cons a1 a2 a3 _ ih => exact .cons a1 a2 a3 (ih hi e)

end RangeLIS.PaperText.Cube
