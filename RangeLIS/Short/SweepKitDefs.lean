import RangeLIS.Short.SweepRun
import RangeLIS.Short.ColdKit

/-!
# Short proof: the desk of a low calculation as a kit (programs)

**Paper:** `sec:sweep`, `lem:cold-desk`; the contract `LowKit` of `ClaimsDesk.lean`.

| words of the text | here |
|---|---|
| "*Sweep* makes the desk anew at each save" | `KitSt.low`, from `lowSweepT` |
| a unit that is suspended in the middle of a period leaves one new ordinary term, "also in a low calculation" | `coldLowT`: the desk of the term is put into a dictionary, under the number of its group and its corner |
| the desk (D1) to (D3) | `lowDesk`; a term is looked up among the cold ones first |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Low (famReadT)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open Pass (Term)

/-- The desk of a low calculation with `t` groups. -/
structure KitSt where
  n : ℕ
  t : ℕ
  low : LowSt

/-- The number of a cold term: its group and its corner. -/
def coldKey (n f : ℕ) (t : Term) : ℕ := f * 2 ^ (2 * L n) + corner n t

/-- The desk of the term with the rectangle `t` in the group `f`. -/
def KitSt.find (S : KitSt) (f : ℕ) (t : Term) : Steps (Option TermDesk) := do
  let E ← Dic.getT (3 * L S.n) (coldKey S.n f t) S.low.cold
  match E with
  | some E => return some E
  | none => match S.low.groups[f - 1]? with
    | some g => groupDesk S.n g t
    | none => return none

/-- The old profiles: what the sweep keeps of the group `f + 1` are the profiles west of it. -/
def KitSt.prof (S : KitSt) (f : ℕ) : Entry := if f < S.t then
    match S.low.groups[f]? with
    | some g => famReadT g.kept.store
    | none => fun _ _ => return 0
  else famReadT S.low.last

/-- The desk of the term `j` of the group `f`, for the views `G`. -/
def KitSt.term (S : KitSt) (G : ℕ → GView) (f j : ℕ) : Steps (Option TermDesk) := do
  let τ ← (G f).term j
  match τ with
  | some τ => S.find f τ.box
  | none => return none

/-- (D1) to (D3). -/
def lowDesk (S : KitSt) (G : ℕ → GView) : Desk DeskVer where
  prof := S.prof
  live f j := lateOld .none' (do let E ← S.term G f j; return E.map fun E => E.live)
  site f j q := lateOld .none' (do let E ← S.term G f j; return E.map fun E => E.site q)
  pivot f j q := lateOld .none' (do let E ← S.term G f j; return E.map fun E => E.pivot q)
  edge f j q e x u v := do
    let E ← S.term G f j
    match E with
    | some E => E.edge q e x u v
    | none => return (0, 0)

/-- **Cold start** of the term `τ` in the group `f`. -/
def coldLowT (n : ℕ) (S : KitSt) (Cd : CalcData) (f : ℕ) (τ : TermView) : Steps KitSt := do
  let E ← coldTermT n (Cd.fst (f - 1)) Cd.i₁ (S.prof (f - 1)) τ
  let D ← Dic.putT E (3 * L S.n) (coldKey S.n f τ.box) S.low.cold
  return { S with low := { S.low with cold := D } }

/-- **The kit of low calculations.** -/
def lowKit : LowKit where
  St := KitSt
  τ := DeskVer
  sweep n Cd I μ dv G := do
    let S ← lowSweepT n Cd.t I μ dv G
    return ⟨n, Cd.t, S⟩
  cold n S Cd _ f _ τ := coldLowT n S Cd f τ
  desk := lowDesk
  read S := famReadT S.low.last
  rects S := S.low.rects

/-- **The state is right** at the date `u`: the numbers, the profiles, and the desks of the terms with `T f j`; `π` is the price of the profiles, `ω` that of the desks (a cold start pays for its reads of the profiles, so there are two). -/
structure KitInv (π ω : ℕ) (C : Calc) (W : Truth) (u : ℕ) (G : ℕ → GView) (T : ℕ → ℕ → Prop) (S : KitSt) : Prop where
  nums : S.n = W.n ∧ S.t = C.t ∧ C.t ≤ W.n
  calc' : C.Ok W u
  names : ∀ f ≤ C.t, C.i₁ - C.fst f ≤ W.n
  prof : ∀ f ≤ C.t, (S.prof f).Reads (C.shape C.I f) (C.F u f) π
  term : ∀ f, 1 ≤ f → f ≤ C.t → ∀ j τ, T f j → ((G f).term j).val = some τ → ∃ E, (S.find f τ.box).val = some E ∧ E.Good W (C.slab C.I f) u (C.fst (f - 1)) C.i₁ (C.F u (f - 1)) ω τ

theorem KitSt.find_cost (S : KitSt) (f : ℕ) (t : Term) : (S.find f t).cost ≤ 7 * L S.n + 3 := by
  have a := Dic.getT_cost (3 * L S.n) (coldKey S.n f t) S.low.cold
  unfold KitSt.find
  simp only [cost_bind]
  split
  · simp only [cost_pure]; omega
  · split
    · have := groupDesk_cost S.n ‹_› t; omega
    · simp only [cost_pure]; omega

/-- Different terms have different numbers, and `3 L` digits are enough. -/
theorem key_lt {n f : ℕ} {t : Term} (hf : f ≤ n) (h : corner n t < 2 ^ (2 * L n)) : coldKey n f t < 2 ^ (3 * L n) := by
  have p := Text.lt_L n
  have : (f + 1) * 2 ^ (2 * L n) ≤ 2 ^ L n * 2 ^ (2 * L n) := Nat.mul_le_mul_right _ (by omega)
  rw [← pow_add, show L n + 2 * L n = 3 * L n by ring] at this
  unfold coldKey; rw [Nat.add_mul] at this; omega

theorem key_inj {n f f' : ℕ} {t t' : Term} (h : corner n t < 2 ^ (2 * L n)) (h' : corner n t' < 2 ^ (2 * L n)) (e : coldKey n f t = coldKey n f' t') : f = f' ∧ corner n t = corner n t' := by
  unfold coldKey at e
  have p : 0 < 2 ^ (2 * L n) := by positivity
  have a : (f * 2 ^ (2 * L n) + corner n t) / 2 ^ (2 * L n) = f := by rw [mul_comm, Nat.mul_add_div p, Nat.div_eq_of_lt h, add_zero]
  have a' : (f' * 2 ^ (2 * L n) + corner n t') / 2 ^ (2 * L n) = f' := by rw [mul_comm, Nat.mul_add_div p, Nat.div_eq_of_lt h', add_zero]
  have : f = f' := by rw [← a, ← a', e]
  subst this
  exact ⟨rfl, by omega⟩

/-- A term that stays keeps its desk. -/
theorem TermDesk.Good.stays {E : TermDesk} {W : Truth} {J : Place} {u : ℕ} {i₀ i₁ : ℤ} {F : BelowHalf.Meet.Mat} {ω : ℕ} {τ τ' : TermView} (h : E.Good W J u i₀ i₁ F ω τ) (s : Stays τ τ') : E.Good W J u i₀ i₁ F ω τ' := by
  obtain ⟨b, -, -, -, m⟩ := s
  unfold TermDesk.Good at h ⊢
  rw [b]
  cases e : τ.body with
  | ord s => cases e' : τ'.body with
    | ord s' => simp only [e] at h; exact h
    | high ls' => simp only [e, e'] at m
  | high ls => cases e' : τ'.body with
    | ord s' => simp only [e, e'] at m
    | high ls' =>
      simp only [e, e'] at h m ⊢
      intro q l' hq h1
      have eq := congrArg (fun r => r[q]?) m
      simp only [List.getElem?_map, hq, Option.map_some] at eq
      obtain ⟨l, hl, p⟩ := Option.map_eq_some_iff.1 eq.symm
      have at' : l'.at_ W J u = l.at_ W J u := by unfold LayerView.at_ LayerView.mk' LayerView.W; rw [p]
      have w' : l'.W = l.W := by unfold LayerView.W; rw [p]
      rw [at', w']
      exact h q l hl (by rw [p]; exact h1)

end RangeLIS.Short
