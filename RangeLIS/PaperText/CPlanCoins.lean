import RangeLIS.PaperText.CTimeText

/-! # Drawing the random numbers, from single random bits, with steps

"In preprocessing we draw `Q` independent uniform numbers with `⌈log₂(1600M)⌉` bits each." The sample space here is `Q·bits M` single fair bits; the program reads each bit once. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

/-- `Q · bits M` independent fair bits. -/
abbrev Coins (M Q : ℕ) : Type := Fin Q → Fin (bits M) → Fin 2

/-- The bits as a function on the numbers. -/
def Coins.bit {M Q : ℕ} (ω : Coins M Q) (q i : ℕ) : ℕ := if h : q < Q ∧ i < bits M then (ω ⟨q, h.1⟩ ⟨i, h.2⟩ : ℕ) else 0

/-- One number from its bits, the highest one first. -/
def numS (f : ℕ → ℕ) : ℕ → ℕ → Steps ℕ
  | 0, x => do tick; return x
  | i+1, x => do tick; numS f i (2 * x + f i)

theorem numS_spec (f : ℕ → ℕ) : ∀ m x, (numS f m x).val = x * 2 ^ m + ∑ i ∈ range m, f i * 2 ^ i ∧ (numS f m x).cost = m + 1 := by
  intro m; induction m with
  | zero => intro x; simp [numS]
  | succ m ih =>
    intro x
    obtain ⟨h1, h2⟩ := ih (2 * x + f m)
    simp only [numS, val_bind, cost_bind, cost_tick, h1, h2, sum_range_succ]
    exact ⟨by ring, by omega⟩

/-- **The program that draws the `Q` numbers.** -/
def drawS {M Q : ℕ} (ω : Coins M Q) (b : ℕ) : Steps (Array ℕ) := do
  let l ← traverseL (fun q => numS (ω.bit q) b 0) (List.range Q)
  toArrayL l

/-- The numbers as functions of the bits: a bijection. -/
def coinsEquiv (M Q : ℕ) : Coins M Q ≃ Rnd M Q := Equiv.arrowCongr (Equiv.refl _) finFunctionFinEquiv

theorem drawS_spec {M Q : ℕ} (ω : Coins M Q) : (∀ q : Fin Q, (drawS ω (bits M)).val[(q : ℕ)]! = (coinsEquiv M Q ω q : ℕ)) ∧ (drawS ω (bits M)).cost ≤ Q * (bits M + 3) + 2 := by
  constructor
  · intro q
    have e : (drawS ω (bits M)).val[(q : ℕ)]! = (numS (ω.bit q) (bits M) 0).val := by simp [drawS]
    rw [e, (numS_spec _ _ _).1, zero_mul, zero_add]
    change _ = ((finFunctionFinEquiv (ω q) : Fin (2 ^ bits M)) : ℕ)
    rw [finFunctionFinEquiv_apply, ← Fin.sum_univ_eq_sum_range (fun i => ω.bit q i * 2 ^ i)]
    refine sum_congr rfl fun i _ => ?_
    have : ω.bit q i = (ω q i : ℕ) := dif_pos ⟨q.2, i.2⟩
    rw [this]
  · have h := cost_traverseL_le (fun q => numS (ω.bit q) (bits M) 0) (List.range Q) (bits M + 1) fun q _ => ((numS_spec _ _ _).2).le
    simp only [drawS, cost_bind, cost_toArrayL, val_traverseL, List.length_map, List.length_range] at h ⊢
    have : (bits M + 1 + 1) * Q + 1 + (Q + 1) = Q * (bits M + 3) + 2 := by ring
    omega

/-- A bijection does not change a probability. -/
theorem Pr_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) : Pr (fun ω => E (e ω)) = Pr E := by
  classical
  unfold Pr
  rw [Fintype.card_congr e]
  congr 2
  exact card_bij (fun ω _ => e ω) (fun ω h => by simpa using h) (fun a _ b _ h => e.injective h) fun b hb => ⟨e.symm b, by simpa using hb, by simp⟩

end RangeLIS.PaperText.Cube
