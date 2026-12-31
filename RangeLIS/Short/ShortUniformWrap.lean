import RangeLIS.Short.ShortSharp

/-!
# Short proof, numbers that the program computes, part 2: a program that chooses its structure

**`withNums P F`**: preprocessing reads the length `n` of the array, computes the numbers `κ = P n` with counted steps and builds the structure `F κ`; the state keeps `κ`.  Assignments and queries are those of `F κ`.

`with_play`, `with_reach`: after preprocessing it does what `F κ` does, with the same steps.
**`with_bounds`**: the bounds of `F κ` pass over; preprocessing pays `n + 2` and the steps of `P n`, and the memory `9` words for the numbers.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.BelowHalf (Service reach_some)
open RangeLIS.PaperText.Below.Trade (Stored)
open RangeLIS.PaperText.E (Adversary arr)
open RangeLIS.Curve
open RangeLIS.Curve.Top

variable {κ : Type}

/-- **The numbers first, then the structure.** -/
def withNums (P : ℕ → Steps κ) (F : κ → Service (List Bool)) : Service (List Bool) where
  State := (k : κ) × (F k).State
  start w L := do
    tick
    let n ← lenL L
    let k ← P n
    let s ← (F k).start w L
    return ⟨k, s⟩
  assign σ p v := do
    let s ← (F σ.1).assign σ.2 p v
    return ⟨σ.1, s⟩
  ask σ l r := (F σ.1).ask σ.2 l r

/-- What it has in memory: that of the structure and at most `9` numbers (the eight of `Setup`; `padU` keeps the number of bits, too). -/
def withStores (P : ℕ → Steps κ) (G : κ → Stored) : Stored := fun w L π t M => ∃ M', M' + 9 ≤ M ∧ G (P L.length).val w L π t M'

variable {P : ℕ → Steps κ} {F : κ → Service (List Bool)}

theorem with_start (w : List Bool) (L : List ℤ) : ((withNums P F).start w L).val = ⟨(P L.length).val, ((F (P L.length).val).start w L).val⟩ ∧
    ((withNums P F).start w L).cost = L.length + 2 + (P L.length).cost + ((F (P L.length).val).start w L).cost := by
  refine ⟨rfl, ?_⟩
  have e : ((withNums P F).start w L).cost = 1 + ((L.length + 1) + ((P L.length).cost + (((F (P L.length).val).start w L).cost + 0))) := rfl
  rw [e]; omega

/-- After preprocessing it is the chosen structure. -/
theorem with_play (k : κ) (adv : Adversary) : ∀ (t : ℕ) (s : (F k).State) (a : ℕ → ℤ) (seen : List (Option ℕ)),
    PaperText.E.play (withNums P F) adv t ⟨k, s⟩ a seen = PaperText.E.play (F k) adv t s a seen
  | 0, _, _, _ => rfl
  | t + 1, s, a, seen => by
    simp only [PaperText.E.play]
    cases adv seen with
    | assign h y => exact congrArg₂ List.cons rfl (with_play k adv t _ _ _)
    | report l r => exact congrArg₂ List.cons rfl (with_play k adv t _ _ _)

/-- The states are those of the chosen structure; so all that is known of its numbers passes over. -/
theorem with_reach (k : κ) (π : BelowHalf.Policy) : ∀ (t : ℕ) (s : (F k).State) (seen : List BelowHalf.Reply),
    (withNums P F).reach π t ⟨k, s⟩ seen = (⟨k, ((F k).reach π t s seen).1⟩, ((F k).reach π t s seen).2)
  | 0, _, _ => rfl
  | t + 1, s, seen => by
    cases h : π seen with
    | none =>
      have e : ∀ (S : Service (List Bool)) (τ : S.State), S.reach π (t + 1) τ seen = (τ, []) := fun S τ => by simp only [Service.reach, h]
      rw [e (F k) s]; exact e (withNums P F) ⟨k, s⟩
    | some q =>
      rw [reach_some (F k) h t s]
      refine (reach_some (withNums P F) h t ⟨k, s⟩).trans ?_
      cases q with
      | assign p v => exact congrArg (fun r : (withNums P F).State × List (ℕ × ℤ) => (r.1, _ ++ r.2)) (with_reach k π t _ _)
      | ask l r => exact congrArg (fun r : (withNums P F).State × List (ℕ × ℤ) => (r.1, _ ++ r.2)) (with_reach k π t _ _)

theorem with_run {n : ℕ} (w : List Bool) (A : ℕ → ℤ) : ((withNums P F).start w (arr n A)).val = ⟨(P n).val, ((F (P n).val).start w (arr n A)).val⟩ ∧
    ((withNums P F).start w (arr n A)).cost = n + 2 + (P n).cost + ((F (P n).val).start w (arr n A)).cost ∧
    ∀ (adv : Adversary) (t : ℕ), PaperText.E.play (withNums P F) adv t ((withNums P F).start w (arr n A)).val A [] = PaperText.E.play (F (P n).val) adv t ((F (P n).val).start w (arr n A)).val A [] := by
  have hl : (arr n A).length = n := by simp [arr]
  have h := with_start (P := P) (F := F) w (arr n A)
  rw [hl] at h
  exact ⟨h.1, h.2, fun adv t => by rw [h.1]; exact with_play _ adv t _ A []⟩

/-- `CurveBounds` passes over. -/
theorem with_curve {G : κ → Stored} {B D E : ℝ} {nb n : ℕ} {X U V : ℝ} (h : CurveBounds (F (P n).val) (G (P n).val) B D nb n X U V)
    (hX : 0 ≤ X) (hU : 0 ≤ U) (hV : 0 ≤ V) (hE : ((n + 10 + (P n).cost : ℕ) : ℝ) ≤ E * X) (E0 : 0 ≤ E) :
    CurveBounds (withNums P F) (withStores P G) B (D + E) nb n X U V := fun A adv valid => by
  have hl : (arr n A).length = n := by simp [arr]
  have DE : D ≤ D + E := le_add_of_nonneg_right E0
  push_cast at hE
  obtain ⟨h1, h2⟩ := h A adv valid
  refine ⟨fun t ht => ?_, fun w hw => ?_⟩
  · simp only [fun w => (with_run (P := P) (F := F) (n := n) w A).2.2]; exact h1 t ht
  · obtain ⟨-, s2, run⟩ := with_run (P := P) (F := F) (n := n) w A
    obtain ⟨c1, c2⟩ := h2 w hw
    have p0 : (0 : ℝ) ≤ (P n).cost := Nat.cast_nonneg _
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    refine ⟨?_, fun t => ?_⟩
    · rw [s2]; push_cast; rw [add_mul]; linarith
    · simp only [run]
      obtain ⟨⟨M, m1, m2⟩, q, as⟩ := c2 t
      refine ⟨⟨M + 9, by push_cast; rw [add_mul]; linarith, M, le_rfl, by rw [hl]; exact m2⟩, fun y hy l r e => (q y hy l r e).trans (mul_le_mul_of_nonneg_right DE hV), fun m => (as m).trans (mul_le_mul_of_nonneg_right DE (by positivity))⟩

/-- **The bounds pass over.** -/
theorem with_bounds {G : κ → Stored} {B D E : ℝ} {nb n : ℕ} {X U V : ℝ} (h : SharpBounds (F (P n).val) (G (P n).val) B D nb n X U V)
    (hX : 0 ≤ X) (hU : 0 ≤ U) (hV : 0 ≤ V) (hE : ((n + 10 + (P n).cost : ℕ) : ℝ) ≤ E * X) (E0 : 0 ≤ E) :
    SharpBounds (withNums P F) (withStores P G) B (D + E) nb n X U V := by
  refine ⟨with_curve h.1 hX hU hV hE E0, fun A adv valid w hw t m => ?_⟩
  rw [(with_run (P := P) (F := F) (n := n) w A).2.2]
  exact (h.2 A adv valid w hw t m).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right E0) (by positivity))

end RangeLIS.Short
