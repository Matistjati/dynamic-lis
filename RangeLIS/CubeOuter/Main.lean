module

public import RangeLIS.CubeOuter.MainRate

/-!
# `MainStmt` from the contract of the chain of blocks

`good_tape`: on a tape that supports the history of the whole run, the answers are right, preprocessing is cheap, and for **every** `s' ≤ s` the
first `s'` assignments together are cheap: the history of `s'` assignments is a part of that of `s`, so the tape supports it too, and `ChainGood`
can be applied to `s'`. `main_fraction`: by `DirectLIS.Fixed.historical` at most a fraction `n^(−e)` of the tapes does not support the history.
In `main_fraction` the price is explicit; its power of the logarithm depends on the chain only.

**Hypothesis:** `ChainGood` for `M = T²`, all `T ≥ 5` and all `R`, with one price `P` and one `c ≥ 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open DirectLIS

namespace O8

/-- The arrays met in fewer assignments are among those met in more. -/
theorem history_mono (adv : Adversary) {s t : ℕ} (st : s ≤ t) : ∀ (a : Arr) (h : List ℕ),
    Fixed.history adv a h s ⊆ Fixed.history adv a h t := by
  induction s generalizing t with
  | zero => intro a h; simpa [Fixed.history] using Fixed.head_history adv a h t
  | succ s ih =>
    intro a h
    obtain ⟨t, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (ih (by omega) _ _))

theorem supports_mono {T M c R n : ℕ} {A A' : Finset Arr} {ω : Tape (Shared.Scale M) R} (h : A' ⊆ A)
    (ok : Fixed.Supports T c n A ω) : Fixed.Supports T c n A' ω :=
  fun a ha b hb => ok a (h ha) b (h hb)

variable {γ : ℕ → ℕ → ℕ → Type} {O : ∀ T M R, ChainOps (γ T M R) M R} {P : Price} {c : ℕ}

def Bad {γ : Type} {M R : ℕ} (E : ChainOps γ M R) (Q : Price) (adv : Adversary) (a₀ : Arr) (s B n t : ℕ)
    (ω : Tape (Shared.Scale M) R) : Prop :=
  (play E adv ω s (E.start B ω a₀).val []).1 ≠ truth adv a₀ [] s ∨
    Q.unit (n + B) 0 * n < (E.start B ω a₀).cost ∨
    ∃ s' ≤ s, Q.unit (n + B) 0 * (s' * t) < (play E adv ω s' (E.start B ω a₀).val []).2

theorem good_tape (hc : 1 ≤ c) (good : ∀ T R, 5 ≤ T → ChainGood (O T (T ^ 2) R) P T c) {q : ℕ} (hq : 1 ≤ q)
    {adv : Adversary} {a₀ : Arr} {s B : ℕ} (hB : Within B adv a₀) :
    let n := a₀.length + 3; let t := side n; let R := repetitions n q
    ∀ ω, Fixed.Supports t c a₀.length (Fixed.history adv a₀ [] s) ω →
      ¬ Bad (O t (t ^ 2) R) (mainPrice P c q) adv a₀ s B n t ω := by
  intro n t R ω ok
  have five : 5 ≤ t := side_five n
  have three : 3 ≤ n := Nat.le_add_left _ _
  have len : a₀.length ≤ n := Nat.le_add_right _ _
  have size : a₀.length + t ^ 2 + B + 3 = n + t ^ 2 + B := by unfold n; omega
  have run (s' : ℕ) (h : s' ≤ s) := good t R five adv a₀ s' B ω five (Nat.le_self_pow (by decide) t) hc hB
    (supports_mono (history_mono adv h a₀ []) ok)
  simp only [size] at run
  rintro (wrong | dear | ⟨s', h, dear⟩)
  · exact wrong (run s le_rfl).2.1
  · exact absurd ((run s le_rfl).1.trans (prep_le P c three len hq)) (not_le.mpr dear)
  · exact absurd ((run s' h).2.2.trans (steps_le P c three len hq s')) (not_le.mpr dear)

/-- At most a fraction `n^(−e)` of the tapes is bad. -/
theorem main_fraction (hc : 1 ≤ c) (good : ∀ T R, 5 ≤ T → ChainGood (O T (T ^ 2) R) P T c) (a e : ℕ)
    (adv : Adversary) (a₀ : Arr) (s B : ℕ) (hs : s ≤ (a₀.length + 3) ^ a) (hB : Within B adv a₀) :
    let n := a₀.length + 3; let t := side n; let R := repetitions n (2 * a + 8 + e)
    let Ω := tapes (Shared.P t (t ^ 2)) (2 ^ Shared.width t (t ^ 2)) R
    (event Ω (Bad (O t (t ^ 2) R) (mainPrice P c (2 * a + 8 + e)) adv a₀ s B n t)).card * n ^ e ≤ Ω.card := by
  intro n t R Ω
  have five : 5 ≤ t := side_five n
  refine le_trans (Nat.mul_le_mul_right _ (dominated Ω fun ω _ bad ok => ?_))
    (Fixed.historical adv a₀ (by omega) (Nat.le_self_pow (by decide) t) hc hs e)
  exact good_tape hc good (by omega) hB ω ok bad

end O8

end DynLIS.CubeOuter
