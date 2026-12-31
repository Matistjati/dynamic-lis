module

public import RangeLIS.BelowHalf.AccountBounds

/-!
# Range LIS with both operations below `√n`: the theorem, from `Parts`

**Here `Parts a c` is a hypothesis** (`FrameSpec.lean`): three kinds of terms of the outer partition with their contracts. `FinalParts.lean` supplies them, and `Final.lean` has the theorem without a hypothesis. It is the theorem, with the exponents of the proof on paper, for the cost model of `COST_MODEL.md`:

* **`resources`**, on **every** tape, for every array with `n ≥ 1` cells, against every policy and in every prefix of every run: with `Λ = C (lg n) ^ p`, preprocessing `Λ n` steps,
  assignments `Λ T` on average, each query `Λ T`, memory `Λ n` between two requests and at every moment of one (`During`). `T` is `Θ(n ^ (4 / 9))` (`Scale.T_real`). The policy sees all earlier replies, also wrong ones.
* **`below_half`**: assignments and queries `C n ^ (17 / 36)`, and all answers right with probability at least `1 - n ^ (-c)`, for at most `n ^ a` operations.

`Exact` and `Within` are about the same run of the same program. The tape has `numBits a c n` fair bits, `polylog n`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open scoped Scale
open Steps
open PivotAlg (lg)
open Scale (side)
open Account (bigC)
open Odds (tapes numBits)
open RangeLIS.Headline (prob)

variable {a c : ℕ}

/-- The constant of the limits; the number is `2 ^ 28`. -/
def Parts.lim (P : Parts a c) : ℕ := (P.K + 1) * 268435456

def Parts.epoch (P : Parts a c) : EpochOps := epochOps (joinT P.leaf P.low P.high)

/-- **The service**: the file, and the index made of the parts. -/
def Parts.service (P : Parts a c) : Service (List Bool) := BelowHalf.service (index P.epoch P.lim (P.e + 3) a c)

/-- The constant and the power of the logarithm of all bounds. -/
def Parts.C (P : Parts a c) : ℕ := bigC P.lim (P.e + 3) a c

def Parts.p (P : Parts a c) : ℕ := P.e + 3 + 2

theorem Parts.lim_eq (P : Parts a c) : (P.K + 1) * 2 ^ 28 = P.lim := by unfold Parts.lim; norm_num

theorem Parts.lim_le (P : Parts a c) : 2 ^ 28 ≤ P.lim := by unfold Parts.lim; omega

/-- For any structure for epochs, also a wrong one, and any limits. -/
theorem resources_any (O : EpochOps) {K : ℕ} (hK : 2 ^ 28 ≤ K) (e a c : ℕ) (A : List ℤ) (hA : 0 < A.length) (bits : List Bool) :
    let S := service (index O K e a c)
    let Λ := bigC K e a c * lg A.length ^ (e + 2)
    (S.start bits A).cost ≤ Λ * A.length ∧
    ∀ π : Policy, π.Valid A.length → ∀ s : ℕ,
      Within (Λ * T⟮side A.length⟯) (Λ * T⟮side A.length⟯) (S.play bits A π s) ∧
      let r := S.reach π s (S.start bits A).val []
      ∃ g, Remembers O K e a c bits A r.1 r.2 (buildS A).val (startF O K e a c bits A.length (buildS A).val.own) g (Λ * A.length) := by
  intro S Λ
  have inv := (buildS_spec A).1
  have m : (buildS A).val.own.size ≤ 12 * A.length := by
    have := inv.length_slots
    rw [← Array.length_toList]
    exact this.trans_le (Gap.slotN_le' hA)
  have st := Account.start_bound hA m (start_le O K e a c bits A.length (buildS A).val.own)
  refine ⟨?_, fun π hπ s => ⟨?_, ?_⟩⟩
  · have e : (S.start bits A).cost = (buildS A).cost + (startF O K e a c bits A.length (buildS A).val.own).cost := by
      simp only [S, service, cost_bind, val_bind, cost_pure, size_keys, Nat.add_zero]; rfl
    rw [e]
    exact Account.setup_bound hA (buildS_spec A).2.2 st
  · have w := service_within _ bits A (index_cheap O K e a c bits A.length) π hπ s
    refine ⟨fun i => (w.1 i).trans (Nat.mul_le_mul_left _ (Account.phase_bound hK)), fun x hx => (w.2 x hx).trans (Account.query_bound hK)⟩
  · obtain ⟨g, h⟩ := remembers_ok O K e a c bits A hA hπ s
    have b := Account.space_bound hA hK st
    exact ⟨g, { h with size := h.size.trans b, during := h.during.mono b }⟩

/-- **Every tape**: preprocessing, the two accounts and the memory. -/
theorem resources (P : Parts a c) (A : List ℤ) (hA : 0 < A.length) (bits : List Bool) : let Λ := P.C * lg A.length ^ P.p
    (P.service.start bits A).cost ≤ Λ * A.length ∧
    ∀ π : Policy, π.Valid A.length → ∀ s : ℕ,
      Within (Λ * T⟮side A.length⟯) (Λ * T⟮side A.length⟯) (P.service.play bits A π s) ∧
      let r := P.service.reach π s (P.service.start bits A).val []
      ∃ g, Remembers P.epoch P.lim (P.e + 3) a c bits A r.1 r.2 (buildS A).val (startF P.epoch P.lim (P.e + 3) a c bits A.length (buildS A).val.own) g (Λ * A.length) :=
  resources_any P.epoch P.lim_le (P.e + 3) a c A hA bits

/-- **The answers.** -/
theorem right (P : Parts a c) (A : List ℤ) (hA : 0 < A.length) : Odds.RightIfGood P.service A a c :=
  index_right (epoch_good (join_good P)) A hA (P.lim_eq ▸ Account.limits_enough P.K P.e hA)

/-- **The theorem**: `n ^ (17 / 36)` for both operations, against policies that see all replies. `C` depends on `P` only, so on `a` and `c`. -/
theorem below_half (P : Parts a c) : ∃ C : ℝ, ∀ (A : List ℤ) (π : Policy) (s : ℕ), 0 < A.length → π.Valid A.length → let n : ℝ := A.length
    (∀ bits : List Bool, let L := P.service.play bits A π s
      (∀ i, (updSteps (L.take i) : ℝ) ≤ numUpd (L.take i) * (C * n ^ (17 / 36 : ℝ))) ∧ ∀ x ∈ askSteps L, (x : ℝ) ≤ C * n ^ (17 / 36 : ℝ)) ∧
    (s ≤ A.length ^ a → 1 - 1 / n ^ c ≤ prob (tapes (numBits a c A.length)) fun bits => Exact A π s (P.service.play bits A π s)) := by
  refine ⟨16 * P.C * (4 + 72 * P.p) ^ P.p, fun A π s hA hπ => ⟨fun bits => ?_, Odds.exact_policy _ A (right P A hA) hA hπ⟩⟩
  have w := ((resources P A hA bits).2 π hπ s).1
  have r := Scale.rate (n := A.length) hA P.C P.p
  have r' : ((P.C * lg A.length ^ P.p * T⟮side A.length⟯ : ℕ) : ℝ) ≤ 16 * P.C * (4 + 72 * P.p) ^ P.p * (A.length : ℝ) ^ (17 / 36 : ℝ) := by
    push_cast at r ⊢; exact r
  refine ⟨fun i => ?_, fun x hx => (Nat.cast_le.2 (w.2 x hx)).trans r'⟩
  refine (Nat.cast_le.2 (w.1 i)).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left r' (Nat.cast_nonneg _)

end RangeLIS.BelowHalf.Frame
