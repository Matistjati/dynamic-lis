import RangeLIS.Short.ColdText

/-!
# Short proof: where a desk is kept

**Paper:** the desk (D2), (D3) of `sec:calculation`; `lem:cold-desk`, `lem:sweep`.

* `Dic β`: a dictionary for numbers `< 2^d`, as a binary tree over their digits.  An insertion gives a new version, the old one stays readable.
* `Old.embed`: one type of versions for all live maxima of a desk (`Desk τ` of the contract has one type `τ`).
* `Old.late`: live maxima that are first looked up in a dictionary.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Mat)
open OldRow (Old)

/-! ### The dictionary -/

inductive Dic (β : Type) where
  | nil
  | tip (b : β)
  | node (l r : Dic β)

namespace Dic
variable {β : Type}

def left : Dic β → Dic β
  | node l _ => l
  | _ => nil
def right : Dic β → Dic β
  | node _ r => r
  | _ => nil

theorem left_node (l r : Dic β) : (node l r).left = l := rfl
theorem right_node (l r : Dic β) : (node l r).right = r := rfl

/-- The value at the number `k < 2^d`. -/
def getT : ℕ → ℕ → Dic β → Steps (Option β)
  | 0, _, t => do
    tick
    match t with
    | tip b => return some b
    | _ => return none
  | d + 1, k, t => do
    tick
    if k % 2 = 0 then getT d (k / 2) t.left else getT d (k / 2) t.right

/-- The version with the value `b` at the number `k`. -/
def putT (b : β) : ℕ → ℕ → Dic β → Steps (Dic β)
  | 0, _, _ => do tick; return tip b
  | d + 1, k, t => do
    tick
    if k % 2 = 0 then do
      let l ← putT b d (k / 2) t.left
      return node l t.right
    else do
      let r ← putT b d (k / 2) t.right
      return node t.left r

theorem getT_cost : ∀ (d k : ℕ) (t : Dic β), (getT d k t).cost ≤ d + 1
  | 0, k, t => by cases t <;> simp [getT]
  | d + 1, k, t => by
    have a := getT_cost d (k / 2) t.left
    have b := getT_cost d (k / 2) t.right
    unfold getT; split_ifs <;> simp only [cost_bind, cost_tick] <;> omega

theorem putT_cost (b : β) : ∀ (d k : ℕ) (t : Dic β), (putT b d k t).cost ≤ d + 1
  | 0, k, t => by simp [putT]
  | d + 1, k, t => by
    have a := putT_cost b d (k / 2) t.left
    have b := putT_cost b d (k / 2) t.right
    unfold putT; split_ifs <;> simp only [cost_bind, cost_tick, cost_pure] <;> omega

theorem getT_nil : ∀ (d k : ℕ), (getT d k (nil : Dic β)).val = none
  | 0, k => rfl
  | d + 1, k => by
    unfold getT; split_ifs <;> simp only [val_bind] <;> exact getT_nil d _

theorem getT_putT (b : β) : ∀ (d k k' : ℕ) (t : Dic β), k < 2 ^ d → k' < 2 ^ d → (getT d k' (putT b d k t).val).val = if k' = k then some b else (getT d k' t).val
  | 0, k, k', t, h, h' => by
    have : k' = k := by simp at h h'; omega
    rw [if_pos this]; rfl
  | d + 1, k, k', t, h, h' => by
    rw [pow_succ] at h h'
    have l := getT_putT b d (k / 2) (k' / 2) t.left (by omega) (by omega)
    have r := getT_putT b d (k / 2) (k' / 2) t.right (by omega) (by omega)
    unfold getT putT
    by_cases e : k % 2 = 0 <;> by_cases e' : k' % 2 = 0 <;> simp only [e, e', if_true, if_false, val_bind, val_pure, left_node, right_node]
    · rw [l]; exact if_congr (by omega) rfl rfl
    · rw [if_neg (by omega)]
    · rw [if_neg (by omega)]
    · rw [r]; exact if_congr (by omega) rfl rfl

end Dic

/-! ### One type of versions -/

section
variable {τ υ : Type}

/-- A solver with versions in a larger type; a version of another kind is never asked. -/
def _root_.RangeLIS.Curve.Solver.embed (O : Solver τ) (e : τ → υ) (p : υ → Option τ) : Solver υ where
  ask s j := match p s with
    | some s => O.ask s j
    | none => return (0, 0, 0)
  shift s up v v' := match p s with
    | some s' => do
      let r ← O.shift s' up v v'
      return e r
    | none => return s

theorem solver_embed {O : Solver τ} {e : τ → υ} {p : υ → Option τ} (he : ∀ s, p (e s) = some s) {S : BelowHalf.Meet.Shape} {M : Mat} {κ : ℕ} {I : τ → (ℤ → ℤ) → Prop} (h : O.Good S M κ I) :
    (O.embed e p).Good S M κ fun s w => ∃ s', s = e s' ∧ I s' w where
  ask := by
    rintro _ w G ⟨s, rfl, hs⟩ hG j hj
    simp only [Solver.embed, he]
    exact h.ask s w G hs hG j hj
  shift := by
    rintro _ w ⟨s, rfl, hs⟩ up v v'
    simp only [Solver.embed, he, val_bind, val_pure, cost_bind, cost_pure, add_zero]
    exact ⟨⟨_, rfl, (h.shift s w hs up v v').1⟩, (h.shift s w hs up v v').2⟩

def _root_.RangeLIS.Short.OldRow.Old.embed (E : Old τ) (e : τ → υ) (p : υ → Option τ) : Old υ where
  live i := (E.live i).embed e p
  start i := do
    let s ← E.start i
    return e s
  F := E.F
  S := E.S

theorem old_embed {E : Old τ} {e : τ → υ} {p : υ → Option τ} (he : ∀ s, p (e s) = some s) {r0 r1 c0 c1 i0 i1 : ℤ} {F S : Mat} {I : ℤ → τ → (ℤ → ℤ) → Prop} {κ : ℕ} (h : E.Good r0 r1 c0 c1 i0 i1 F S I κ) :
    (E.embed e p).Good r0 r1 c0 c1 i0 i1 F S (fun i s w => ∃ s', s = e s' ∧ I i s' w) κ where
  live i h1 h2 := solver_embed he (h.live i h1 h2)
  start i h1 h2 := by
    simp only [OldRow.Old.embed, val_bind, val_pure, cost_bind, cost_pure, add_zero]
    exact ⟨⟨_, rfl, (h.start i h1 h2).1⟩, (h.start i h1 h2).2⟩
  F := h.F
  S := h.S

/-! ### Live maxima that are looked up first -/

/-- `m` finds the live maxima; `s₀` is never seen. -/
def lateOld (s₀ : τ) (m : Steps (Option (Old τ))) : Old τ where
  live i := ⟨fun s j => do let E ← m; ((E.getD (blankOld s₀)).live i).ask s j, fun s up v v' => do let E ← m; ((E.getD (blankOld s₀)).live i).shift s up v v'⟩
  start i := do let E ← m; (E.getD (blankOld s₀)).start i
  F i s := do let E ← m; (E.getD (blankOld s₀)).F i s
  S s z := do let E ← m; (E.getD (blankOld s₀)).S s z

theorem late_good {s₀ : τ} {m : Steps (Option (Old τ))} {E : Old τ} {c : ℕ} (hv : m.val = some E) (hc : m.cost ≤ c) {r0 r1 c0 c1 i0 i1 : ℤ} {F S : Mat} {I : ℤ → τ → (ℤ → ℤ) → Prop} {κ : ℕ} (h : E.Good r0 r1 c0 c1 i0 i1 F S I κ) :
    (lateOld s₀ m).Good r0 r1 c0 c1 i0 i1 F S I (c + κ) where
  live i h1 h2 :=
    { ask := fun s w G a b j hj => by
        have := (h.live i h1 h2).ask s w G a b j hj
        simp only [lateOld, val_bind, cost_bind, hv, Option.getD_some]
        exact ⟨this.1, this.2.1, this.2.2.1, Nat.add_le_add hc this.2.2.2⟩
      shift := fun s w a up v v' => by
        have := (h.live i h1 h2).shift s w a up v v'
        simp only [lateOld, val_bind, cost_bind, hv, Option.getD_some]
        exact ⟨this.1, Nat.add_le_add hc this.2⟩ }
  start i h1 h2 := by
    have := h.start i h1 h2
    simp only [lateOld, val_bind, cost_bind, hv, Option.getD_some]
    exact ⟨this.1, Nat.add_le_add hc this.2⟩
  F i s h1 h2 h3 h4 := by
    have := h.F i s h1 h2 h3 h4
    simp only [lateOld, val_bind, cost_bind, hv, Option.getD_some]
    exact ⟨this.1, Nat.add_le_add hc this.2⟩
  S s z h1 h2 h3 h4 := by
    have := h.S s z h1 h2 h3 h4
    simp only [lateOld, val_bind, cost_bind, hv, Option.getD_some]
    exact ⟨this.1, Nat.add_le_add hc this.2⟩

end

/-! ### Adding a number to all weights -/

section
variable {σ : Type}

/-- "we add `ω_i(x')` to every result": a version together with a number that is added to all weights. -/
def _root_.RangeLIS.Curve.Solver.lift (O : Solver σ) : Solver (σ × ℤ) where
  ask s j := do
    let r ← O.ask s.1 j
    return (r.1 + s.2, r.2)
  shift s up v v' := do
    let r ← O.shift s.1 up v v'
    return (r, s.2)

theorem solver_lift {O : Solver σ} {S : BelowHalf.Meet.Shape} {M : Mat} {κ : ℕ} {I : σ → (ℤ → ℤ) → Prop} (h : O.Good S M κ I) : O.lift.Good S M κ fun s w => ∃ w₀, I s.1 w₀ ∧ ∀ p, w p = w₀ p + s.2 where
  ask := by
    rintro ⟨s, c⟩ w G ⟨w₀, h1, h2⟩ hG j hj
    have hw : ∀ p j, BelowHalf.Meet.Wins S w₀ M (fun j => G j - c) p j ↔ BelowHalf.Meet.Wins S w M G p j := fun p j =>
      and_congr_right fun _ => by have := h2 p; dsimp only at this ⊢; constructor <;> intro <;> omega
    have := h.ask s w₀ (fun j => G j - c) h1 ⟨fun p j f => by have := hG.le p j f; have := h2 p; dsimp only at *; omega, fun j hj => by
      obtain ⟨p, a, b⟩ := hG.hit j hj; exact ⟨p, a, by have := h2 p; dsimp only at *; omega⟩⟩ j hj
    simp only [Solver.lift, val_bind, val_pure, cost_bind, cost_pure, add_zero]
    simp only [hw] at this
    exact ⟨by have := this.1; omega, this.2⟩
  shift := by
    rintro ⟨s, c⟩ w ⟨w₀, h1, h2⟩ up v v'
    have := h.shift s w₀ h1 up v v'
    simp only [Solver.lift, val_bind, val_pure, cost_bind, cost_pure, add_zero]
    exact ⟨⟨_, this.1, fun p => by have := h2 p; dsimp only at this ⊢; split_ifs <;> omega⟩, this.2⟩

end

end RangeLIS.Short
