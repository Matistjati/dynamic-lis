module

public import DynLIS.Cube.DirectRank

/-!
# Counting complete sample tapes

A part of a larger file of the development: only what the theorems and tests of this project use, `event`, `mem_event`,
`dominated`, `union_bound`, `Tape`, `Sampling`, `repetitions`, `amplification`, `scaled_bound`.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectLIS

variable {α β κ : Type}

noncomputable def event (Ω : Finset α) (test : α → Prop) : Finset α := by
  classical
  exact Ω.filter test

@[simp] theorem mem_event {Ω : Finset α} {A : α → Prop} {x : α} :
    x ∈ event Ω A ↔ x ∈ Ω ∧ A x := by
  classical
  exact Finset.mem_filter

theorem dominated (Ω : Finset α) {A B : α → Prop}
    (h : ∀ x ∈ Ω, A x → B x) : (event Ω A).card ≤ (event Ω B).card := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨m, t⟩ := mem_event.mp hx
  exact mem_event.mpr ⟨m, h x m t⟩

/-- Union bound with no independence requirement. -/
theorem union_bound (Ω : Finset α) {A : α → Prop}
    (s : Finset β) (B : β → α → Prop)
    (h : ∀ x ∈ Ω, A x → ∃ t ∈ s, B t x) {u v : ℕ}
    (small : ∀ t ∈ s, (event Ω (B t)).card * u ≤ v) :
    (event Ω A).card * u ≤ s.card * v := by
  classical
  have sub : event Ω A ⊆ s.biUnion (fun t => event Ω (B t)) := by
    intro x hx
    obtain ⟨m, a⟩ := mem_event.mp hx
    obtain ⟨t, mt, y⟩ := h x m a
    exact Finset.mem_biUnion.mpr ⟨t, mt, mem_event.mpr ⟨m,y⟩⟩
  calc
    _ ≤ (∑ t ∈ s, (event Ω (B t)).card) * u :=
      Nat.mul_le_mul_right u ((Finset.card_le_card sub).trans Finset.card_biUnion_le)
    _ = ∑ t ∈ s, (event Ω (B t)).card * u := Finset.sum_mul ..
    _ ≤ ∑ _t ∈ s, v := Finset.sum_le_sum small
    _ = _ := by simp

abbrev Tape (κ : Type) (R : ℕ) := κ → Fin R → ℕ

/-- A condition only on the marginal at an individual tag. -/
def Sampling (P : κ → ℕ) {R : ℕ} (Ω : Finset (Tape κ R)) : Prop :=
  ∀ t (A : Finset ℕ), A ⊆ Finset.Icc 1 (P t) → P t ≤ 32 * A.card →
    (event Ω (fun ω => ∀ r, ω t r ∉ A)).card * 32 ^ R ≤ Ω.card * 31 ^ R

variable [Fintype κ] [DecidableEq κ]

/-- A direct choice of repetition count for any integer failure exponent.
Each batch of 32 reduces the upper bound by at least a factor of two. -/
def repetitions (n exponent : ℕ) : ℕ := 32 * ((Nat.log 2 n + 1) * exponent)

theorem amplification (n k : ℕ) :
    31 ^ repetitions n k * n ^ k ≤ 32 ^ repetitions n k := by
  let m := (Nat.log 2 n + 1) * k
  have a : 31 ^ 32 * 2 ≤ (32 : ℕ) ^ 32 := by norm_num
  have b : n ^ k ≤ 2 ^ m := by
    unfold m
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le _
  calc
    _ ≤ 31 ^ (32*m) * 2 ^ m := Nat.mul_le_mul_left _ b
    _ = (31 ^ 32 * 2) ^ m := by rw [Nat.mul_pow, Nat.pow_mul]
    _ ≤ _ := by
      change _ ≤ 32 ^ (32*m)
      rw [Nat.pow_mul 32 32 m]
      exact Nat.pow_le_pow_left a m

theorem scaled_bound (n d c b q total : ℕ) (tested : q ≤ n ^ d)
    (h : b * 32 ^ repetitions n (d+c) ≤ q * total * 31 ^ repetitions n (d+c)) :
    b * n ^ c ≤ total := by
  let R := repetitions n (d+c)
  apply Nat.le_of_mul_le_mul_right (c := 32 ^ R) _ (by positivity)
  calc
    _ = b * 32 ^ R * n ^ c := by ring
    _ ≤ n ^ d * total * 31 ^ R * n ^ c :=
      Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ tested)))
    _ = total * (31 ^ R * n ^ (d+c)) := by rw [Nat.pow_add]; ring
    _ ≤ total * 32 ^ R := Nat.mul_le_mul_left _ (amplification n (d+c))

end DirectLIS
