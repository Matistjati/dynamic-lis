import RangeLIS.Curve.LTextCost

/-!
# The recurrence of flags and prices: **lem:recurrence**, and the arithmetic of **lem:prices**

**Paper (short proof):** `lem:recurrence`, `lem:prices`; the hypotheses are the conclusions of `thm:calc`.

| Text | Lean |
|---|---|
| a helper: `k` events, `C` flags, price `ρ`, and its time for a list of length `ℓ` | `Help` |
| "`C ≤ Λ g k` and `P ≤ Λ g² k`", "at most `Λ (1+ℓ+P)` time" | `Help.Fits Λ g` |
| what thm:calc gives: eq:calc with the factor `K` for `≲`; "every event concerns `≲ 1` of the parts"; "asks each helper `≲ 1` times, with lists whose lengths have the sum `≲ ℓ+P`" | `Step K g hs c` |
| "`h` such steps, which begin with helpers of price `≲ k_c`" | `Built`, `lem_recurrence_steps` |
| lem:prices: "at most `h+1` levels, two steps on each", with suspended units (lem:fixed) as first helpers | `prices` |

All bounds are uniform in `g`, `t`, `k` and in the number of helpers.  `K` is any number; `K = L^a` in the forms for the text.

**What the text does not say** (needed for the time, both hold for thm:calc):
(1) a helper with `k_c = 0` is not asked ("If `k_c = 0`, nothing has changed").  Otherwise the constant part `1` of the times is not paid: with `N` helpers without events the time is at least `N`.
(2) the new price is at least `k` and at least `∑ P_c` (`Step.pay`).  A price is only an upper bound, so it may be raised to the right side of eq:calc.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Recur

open RangeLIS.Curve.Text (L six_le pow_mono)

/-- The numbers of a helper: events, flags, price, and the time for a list of length `ℓ`. -/
structure Help where
  k : ℕ
  C : ℕ
  P : ℕ
  T : ℕ → ℕ

/-- "`C ≤ Λ g k`, `P ≤ Λ g² k`", and the time `Λ (1 + ℓ + P)`. -/
structure Help.Fits (c : Help) (Λ g : ℕ) : Prop where
  flags : c.C ≤ Λ * (g * c.k)
  price : c.P ≤ Λ * (g ^ 2 * c.k)
  time : ∀ ℓ, c.T ℓ ≤ Λ * (1 + ℓ + c.P)

/-- One use of a helper on a list of length `len`. -/
structure Call where
  c : Help
  len : ℕ

/-- **What thm:calc says** of the new helper `c` and the helpers `hs` of its parts, for `t` groups. -/
structure Step (K g : ℕ) (hs : List Help) (c : Help) : Prop where
  /-- "every event concerns `≲ 1` of the parts" -/
  parts : (hs.map Help.k).sum ≤ K * c.k
  /-- eq:calc, with `t ≤ 2 g` groups -/
  sums : ∃ t ≤ 2 * g, c.C ≤ K * (t * c.k + (hs.map Help.C).sum) ∧ c.P ≤ K * (t * (c.k + c.C) + (hs.map Help.P).sum)
  /-- the price is not chosen smaller than the events and the prices of the parts -/
  pay : c.k ≤ c.P ∧ (hs.map Help.P).sum ≤ c.P
  /-- its own work, and the calls: `≲ 1` for each helper that has an event, with the sum `≲ ℓ + P` of the lengths -/
  time : ∀ ℓ, ∃ (own : ℕ) (rounds : List (List Call)), c.T ℓ ≤ own + (rounds.map fun r => (r.map fun q => q.c.T q.len).sum).sum ∧ own ≤ K * (1 + ℓ + c.P) ∧ rounds.length ≤ K ∧
    (∀ r ∈ rounds, (r.map Call.c).Sublist hs ∧ ∀ q ∈ r, 1 ≤ q.c.k) ∧ (rounds.map fun r => (r.map Call.len).sum).sum ≤ K * (ℓ + c.P)

theorem sum_scale {α : Type} (l : List α) (f u : α → ℕ) (B : ℕ) (h : ∀ x ∈ l, f x ≤ B * u x) : (l.map f).sum ≤ B * (l.map u).sum := by
  rw [← List.sum_map_mul_left]
  exact List.sum_le_sum h

theorem sublist_sum {l l' : List Help} (h : l.Sublist l') (f : Help → ℕ) : (l.map f).sum ≤ (l'.map f).sum :=
  (h.map f).sum_le_sum fun _ _ => Nat.zero_le _

/-- Every event that concerns at most `K` parts: `∑ k_c ≤ K k`. -/
theorem parts_of_events {ε ι : Type} [DecidableEq ε] [DecidableEq ι] (E : Finset ε) (I : Finset ι) (R : ε → ι → Prop) [∀ e c, Decidable (R e c)] (K : ℕ) (h : ∀ e ∈ E, (I.filter (R e)).card ≤ K) :
    ∑ c ∈ I, (E.filter fun e => R e c).card ≤ K * E.card := by
  have e : ∑ c ∈ I, (E.filter fun e => R e c).card = ∑ e ∈ E, (I.filter (R e)).card := (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R).symm
  rw [e, mul_comm]
  exact Finset.sum_le_card_nsmul _ _ _ h

/-- **lem:recurrence, one step**, with explicit constants. -/
theorem recurrence_step {K g Λ : ℕ} {hs : List Help} {c : Help} (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) (s : Step K g hs c) (h : ∀ x ∈ hs, x.Fits Λ g) : c.Fits (9 * K ^ 3 * Λ) g := by
  obtain ⟨t, t1, t2, t3⟩ := s.sums
  have F := (sum_scale hs Help.C Help.k (Λ * g) fun x hx => by have := (h x hx).flags; rwa [← mul_assoc] at this).trans (Nat.mul_le_mul_left _ s.parts)
  have G := (sum_scale hs Help.P Help.k (Λ * g ^ 2) fun x hx => by have := (h x hx).price; rwa [← mul_assoc] at this).trans (Nat.mul_le_mul_left _ s.parts)
  have K2 : K ≤ K ^ 2 := Nat.le_self_pow two_ne_zero K
  have K3 : K ^ 2 ≤ K ^ 3 := Nat.pow_le_pow_right hK (by norm_num)
  have kl : 1 ≤ K * Λ := Nat.mul_pos hK hΛ
  -- the flags
  have flags : c.C ≤ 3 * (K ^ 2 * Λ * (g * c.k)) := by
    calc c.C ≤ K * (2 * g * c.k + Λ * g * (K * c.k)) := t2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ t1) F))
      _ = 2 * (K * 1 * (g * c.k)) + K ^ 2 * Λ * (g * c.k) := by ring
      _ ≤ 2 * (K ^ 2 * Λ * (g * c.k)) + K ^ 2 * Λ * (g * c.k) := by gcongr
      _ = _ := by ring
  refine ⟨flags.trans ?_, ?_, fun ℓ => ?_⟩
  · calc 3 * (K ^ 2 * Λ * (g * c.k)) ≤ 9 * (K ^ 3 * Λ * (g * c.k)) := by gcongr; norm_num
      _ = _ := by ring
  · have gg : g ≤ g ^ 2 := Nat.le_self_pow two_ne_zero g
    calc c.P ≤ K * (2 * g * (c.k + 3 * (K ^ 2 * Λ * (g * c.k))) + Λ * g ^ 2 * (K * c.k)) :=
          t3.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul t1 (Nat.add_le_add_left flags _)) G))
      _ = 2 * (K * 1 * (g * c.k)) + 6 * (K ^ 3 * Λ * (g ^ 2 * c.k)) + K ^ 2 * Λ * (g ^ 2 * c.k) := by ring
      _ ≤ 2 * (K ^ 3 * Λ * (g ^ 2 * c.k)) + 6 * (K ^ 3 * Λ * (g ^ 2 * c.k)) + K ^ 3 * Λ * (g ^ 2 * c.k) := by gcongr; exact K2.trans K3
      _ = _ := by ring
  · obtain ⟨own, rounds, u1, u2, u3, u4, u5⟩ := s.time ℓ
    -- one round: `1` is paid by an event of the part, the price by the sum of the prices
    have one : ∀ r ∈ rounds, (r.map fun q => q.c.T q.len).sum ≤ Λ * (K * c.k + (r.map Call.len).sum + c.P) := fun r hr => by
      obtain ⟨v1, v2⟩ := u4 r hr
      have w1 := sum_scale r (fun q => q.c.T q.len) (fun q => q.c.k + q.len + q.c.P) Λ fun q hq =>
        ((h q.c (v1.subset (List.mem_map_of_mem hq))).time q.len).trans (Nat.mul_le_mul_left _ (by have := v2 q hq; omega))
      have w2 : (r.map fun q => q.c.k + q.len + q.c.P).sum = ((r.map Call.c).map Help.k).sum + (r.map Call.len).sum + ((r.map Call.c).map Help.P).sum := by
        rw [List.map_map, List.map_map, ← List.sum_map_add, ← List.sum_map_add]; rfl
      have w3 := sublist_sum v1 Help.k
      have w4 := sublist_sum v1 Help.P
      have := s.parts; have := s.pay.2
      exact w1.trans (Nat.mul_le_mul_left _ (by omega))
    have all := sum_scale rounds _ (fun r => K * c.k + (r.map Call.len).sum + c.P) Λ one
    have e : (rounds.map fun r => K * c.k + (r.map Call.len).sum + c.P).sum = rounds.length * (K * c.k + c.P) + (rounds.map fun r => (r.map Call.len).sum).sum := by
      clear all one u5 u4 u3 u1
      induction rounds with
      | nil => simp
      | cons r l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
    rw [e] at all
    have x1 : rounds.length * (K * c.k + c.P) ≤ K * (K * c.P + c.P) := Nat.mul_le_mul u3 (Nat.add_le_add_right (Nat.mul_le_mul_left _ s.pay.1) _)
    have x2 : c.T ℓ ≤ K * (1 + ℓ + c.P) + Λ * (K * (K * c.P + c.P) + K * (ℓ + c.P)) := (u1.trans (Nat.add_le_add u2 all)).trans (by gcongr)
    calc c.T ℓ ≤ K * (1 + ℓ + c.P) + Λ * (K * (K * c.P + c.P) + K * (ℓ + c.P)) := x2
      _ ≤ K * 1 * (1 + ℓ + c.P) + Λ * (K * (K * (1 + ℓ + c.P) + (1 + ℓ + c.P)) + K * (1 + ℓ + c.P)) := by gcongr <;> omega
      _ = (K * 1 + K ^ 2 * Λ + 2 * (K * Λ)) * (1 + ℓ + c.P) := by ring
      _ ≤ (K ^ 3 * Λ + K ^ 3 * Λ + 2 * (K ^ 3 * Λ)) * (1 + ℓ + c.P) := by gcongr <;> first | exact K2.trans K3 | exact hΛ
      _ ≤ _ := by
        refine Nat.mul_le_mul_right _ ?_
        have : K ^ 3 * Λ + K ^ 3 * Λ + 2 * (K ^ 3 * Λ) = 4 * (K ^ 3 * Λ) := by ring
        rw [this, mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)

theorem Help.Fits.mono {c : Help} {Λ Λ' g : ℕ} (h : c.Fits Λ g) (l : Λ ≤ Λ') : c.Fits Λ' g :=
  ⟨h.flags.trans (Nat.mul_le_mul_right _ l), h.price.trans (Nat.mul_le_mul_right _ l), fun ℓ => (h.time ℓ).trans (Nat.mul_le_mul_right _ l)⟩

/-- **Helpers made in at most `d` steps** from first helpers with the factor `Λ₀`; the parts of one step may have different depths. -/
inductive Built (K g Λ₀ : ℕ) : ℕ → Help → Prop
  | base {d : ℕ} {c : Help} (h : c.Fits Λ₀ g) : Built K g Λ₀ d c
  | step {d : ℕ} {hs : List Help} {c : Help} (s : Step K g hs c) (h : ∀ x ∈ hs, Built K g Λ₀ d x) : Built K g Λ₀ (d + 1) c

theorem built_fits {K g Λ₀ d : ℕ} {c : Help} (hK : 1 ≤ K) (hΛ : 1 ≤ Λ₀) (h : Built K g Λ₀ d c) : c.Fits ((9 * K ^ 3) ^ d * Λ₀) g := by
  have one : ∀ d, 1 ≤ (9 * K ^ 3) ^ d := fun d => Nat.one_le_pow _ _ (Nat.mul_pos (by norm_num) (Nat.pow_pos hK))
  induction h with
  | base h => exact h.mono (Nat.le_mul_of_pos_left _ (one _))
  | step s _ ih => exact (recurrence_step hK (Nat.mul_pos (one _) hΛ) s ih).mono (le_of_eq (by ring))

/-- "helpers of price `≲ k_c`" and with `≲ k_c` flags are first helpers. -/
theorem fits_small {c : Help} {K g : ℕ} (hg : 1 ≤ g) (h1 : c.C ≤ K * c.k) (h2 : c.P ≤ K * c.k) (h3 : ∀ ℓ, c.T ℓ ≤ K * (1 + ℓ + c.P)) : c.Fits K g :=
  ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hg)), h2.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos hg))), h3⟩

theorem nine_le (n a : ℕ) : 9 * (L n ^ a) ^ 3 ≤ L n ^ (3 * a + 2) := by
  have := six_le n
  have e : L n ^ (3 * a + 2) = L n ^ 2 * (L n ^ a) ^ 3 := by rw [← pow_mul]; ring
  rw [e]
  exact Nat.mul_le_mul_right _ (by nlinarith)

/-- **lem:recurrence.**  "Let `g ≥ 2` and `t ≤ 2g`.  Suppose that `C_c ≤ Λ g k_c` and `P_c ≤ Λ g² k_c` for all helpers `c` of thm:calc, with a number `Λ ≥ 1`, and that every event concerns `≲ 1` of the parts.  Then `C ≤ L^κ Λ g k`, `P ≤ L^κ Λ g² k` with a constant `κ`.  In addition, if the helpers `c` take at most `Λ (1+ℓ+P_c)` time for a list of length `ℓ`, the new one takes at most `L^κ Λ (1+ℓ+P)`."  `κ = 3a+2` if `≲` is `L^a` in thm:calc; `g ≥ 2` is not needed. -/
theorem lem_recurrence (a : ℕ) : ∃ κ, ∀ (n g Λ : ℕ) (hs : List Help) (c : Help), 1 ≤ Λ → Step (L n ^ a) g hs c → (∀ x ∈ hs, x.Fits Λ g) → c.Fits (L n ^ κ * Λ) g :=
  ⟨3 * a + 2, fun n _ _ _ _ hΛ s h => (recurrence_step (Nat.pow_pos (by have := six_le n; omega)) hΛ s h).mono (Nat.mul_le_mul_right _ (nine_le n a))⟩

/-- **lem:recurrence, the last sentence.**  "So after `h` such steps, which begin with helpers of price `≲ k_c`, we have `C ≤ L^{κ(h+1)} g k` and `P ≤ L^{κ(h+1)} g² k`."  Here the first helpers may already have the factor `L^b`, and `g k`, `g² k` instead of `k`; `κ` is the same for all `h`. -/
theorem lem_recurrence_steps (a b : ℕ) : ∃ κ, ∀ (n g h : ℕ) (c : Help), Built (L n ^ a) g (L n ^ b) h c → c.Fits (L n ^ (κ * (h + 1))) g := by
  refine ⟨3 * a + 2 + b, fun n g h c H => ?_⟩
  have L1 : 1 ≤ L n := by have := six_le n; omega
  refine (built_fits (Nat.pow_pos L1) (Nat.pow_pos L1) H).mono ?_
  calc (9 * (L n ^ a) ^ 3) ^ h * L n ^ b ≤ (L n ^ (3 * a + 2)) ^ h * L n ^ b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (nine_le n a) h)
    _ = L n ^ ((3 * a + 2) * h + b) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := pow_mono n (by nlinarith)

/-- **lem:prices, the arithmetic.**  "at most `K g k` flags and a price of at most `K g² k`" with `K = L^{O(h)}`: "there are at most `h+1` levels, two steps on each".  The first helpers have a factor `L^{b(h+1)}`: `≲ k` for leaves and bottom units, `L^{O(h)}` for suspended units (lem:fixed). -/
theorem prices (a b : ℕ) : ∃ κ, ∀ (n g h : ℕ) (c : Help), Built (L n ^ a) g (L n ^ (b * (h + 1))) (2 * (h + 1)) c → c.Fits (L n ^ (κ * (h + 1))) g := by
  refine ⟨2 * (3 * a + 2) + b, fun n g h c H => ?_⟩
  have L1 : 1 ≤ L n := by have := six_le n; omega
  refine (built_fits (Nat.pow_pos L1) (Nat.pow_pos L1) H).mono ?_
  calc (9 * (L n ^ a) ^ 3) ^ (2 * (h + 1)) * L n ^ (b * (h + 1)) ≤ (L n ^ (3 * a + 2)) ^ (2 * (h + 1)) * L n ^ (b * (h + 1)) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (nine_le n a) _)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring

/-- **The form of the contracts** (`ViewClaims`, `SideClaims`: `K` for each element of a list, `K g k` flags, the price `K² g² k`): the price is put into the time. -/
theorem Help.Fits.side {c : Help} {Λ g : ℕ} (h : c.Fits Λ g) : c.C ≤ Λ * g * c.k ∧ ∀ ℓ, c.T ℓ ≤ Λ * (ℓ + 1) + Λ * Λ * g ^ 2 * c.k := by
  refine ⟨by rw [mul_assoc]; exact h.flags, fun ℓ => (h.time ℓ).trans ?_⟩
  calc Λ * (1 + ℓ + c.P) ≤ Λ * (1 + ℓ + Λ * (g ^ 2 * c.k)) := Nat.mul_le_mul_left _ (Nat.add_le_add_left h.price _)
    _ = _ := by ring

/-- The other direction: a helper of this form, with the number `Λ g² k` called its price. -/
theorem fits_of_side {k C Λ g : ℕ} {T : ℕ → ℕ} (h1 : C ≤ Λ * g * k) (h2 : ∀ ℓ, T ℓ ≤ Λ * (ℓ + 1) + Λ * Λ * g ^ 2 * k) : (⟨k, C, Λ * (g ^ 2 * k), T⟩ : Help).Fits Λ g :=
  ⟨h1.trans (le_of_eq (mul_assoc _ _ _)), le_rfl, fun ℓ => (h2 ℓ).trans (le_of_eq (by ring))⟩

end RangeLIS.Short.Recur
