module

public import RangeLIS.BelowHalf.FileService
public import RangeLIS.BelowHalf.OddsCert

/-!
# Range LIS with both operations below `√n`: from fixed requests to policies that see the answers

A service reads a tape of `numBits a c n` fair bits once. **Hypothesis** (`right` below, parts 7 to 10): if the words are `Good` for all phases that the file
makes for fixed requests, the service answers these requests right. No bound for range LIS is claimed here.

* `file_ok`: the phases of the file satisfy what the union bound needs.
* **`few_wrong_tapes`**: for at most `n ^ a` operations, any policy that sees the answers only, and any finite set of coins of its own: the share of pairs
  (coins, tape) with a wrong answer is at most `n ^ (-c)`. The first array and the coins do not depend on the tape.
* `exact_index`: for `service I`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Odds

open Steps Gap
open RangeLIS.Headline (prob)

/-! ### The phases of the file -/

theorem valid_updates {n : ℕ} {qs : List Req} (h : ∀ q ∈ qs, q.Valid n) : ∀ a ∈ updates qs, a.1 < n := by
  intro a ha
  obtain ⟨q, hq, e⟩ := List.mem_filterMap.1 ha
  cases q with
  | assign p v => obtain rfl := Option.some.inj e; exact h _ hq
  | ask l r => cases e

/-- **What the union bound and `Good.cert` need**, for the first slots and all phases of a run of assignments. -/
theorem file_ok (A : List ℤ) (as : List (ℕ × ℤ)) (has : ∀ a ∈ as, a.1 < A.length) : let F := (buildS A).val
    Proper A.length F.slots ∧ Legal A.length F.slots (filePhases F as) ∧ wide F.slots < gridN A.length ∧
      (filePhases F as).length ≤ as.length * (4 * A.length) := by
  intro F
  have h := (buildS_spec A).1
  refine ⟨h.holds.proper, (file_run A as has).2.1, ?_, file_phases_abs A as has⟩
  have h1 : F.slots.length = slotN A.length := h.length_slots
  have h2 := slotN_succ_le A.length
  unfold wide gridN
  push_cast
  omega

/-! ### Policies -/

variable (S : Service (List Bool)) {a c : ℕ} (A : List ℤ)

/-- **The hypothesis about the service**: right on fixed requests whenever the words are good for their phases. -/
def RightIfGood (a c : ℕ) : Prop := ∀ bits ∈ tapes (numBits a c A.length), ∀ qs : List Req, qs.length ≤ A.length ^ a → (∀ q ∈ qs, q.Valid A.length) →
  Good 256 A.length (buildS A).val.slots (filePhases (buildS A).val (updates qs)) (drawS a c A.length bits).val → RightOn S bits A qs

open Classical in
/-- **Few tapes give a wrong answer**, also to a policy that sees the answers and has coins of its own. -/
theorem few_wrong_tapes (right : RightIfGood S A a c) {Γ : Type} (coins : Finset Γ) (π : Γ → Policy) (hπ : ∀ g ∈ coins, (π g).Valid A.length) {s : ℕ}
    (hs : s ≤ A.length ^ a) : ((coins ×ˢ tapes (numBits a c A.length)).filter fun z => ¬ Exact A (π z.1) s (S.play z.2 A (π z.1) s)).card * A.length ^ c ≤
      (coins ×ˢ tapes (numBits a c A.length)).card := by
  refine few_wrong S (tapes (numBits a c A.length)) A s (A.length ^ c) (fun qs hl hv => ?_) coins π hπ
  obtain ⟨h1, h2, -, h4⟩ := file_ok A (updates qs) (valid_updates hv)
  have len : (filePhases (buildS A).val (updates qs)).length ≤ A.length ^ a * (4 * A.length) :=
    h4.trans (Nat.mul_le_mul_right _ ((List.length_filterMap_le _ _).trans (hl.trans hs)))
  refine (Nat.mul_le_mul_right _ (Finset.card_le_card fun bits hb => ?_)).trans (few_bad_draws (a := a) (c := c) h1 h2 len)
  obtain ⟨m, wrong⟩ := Finset.mem_filter.1 hb
  exact Finset.mem_filter.2 ⟨m, fun g => wrong (right bits m qs (hl.trans hs) hv g)⟩

/-- From a count to a probability. -/
theorem prob_of_few {Ω : Type} {space : Finset Ω} {p : Ω → Prop} {m : ℕ} (hm : 0 < m) (ne : space.Nonempty)
    (few : (@Finset.filter Ω (fun ω => ¬ p ω) (fun _ => Classical.propDecidable _) space).card * m ≤ space.card) : 1 - 1 / (m : ℝ) ≤ prob space p := by
  classical
  have c0 : (0 : ℝ) < space.card := by exact_mod_cast ne.card_pos
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have few' : ((space.filter fun ω => ¬ p ω).card : ℝ) * m ≤ space.card := by
    have : (space.filter fun ω => ¬ p ω).card * m ≤ space.card := by convert few
    exact_mod_cast this
  have all : ((space.filter p).card : ℝ) + (space.filter fun ω => ¬ p ω).card = space.card := by exact_mod_cast Finset.card_filter_add_card_filter_not p
  have e : prob space p = ((space.filter p).card : ℝ) / space.card := by unfold prob; congr!
  have few'' : ((space.filter fun ω => ¬ p ω).card : ℝ) ≤ space.card / m := (le_div_iff₀ m0).2 few'
  rw [e, le_div_iff₀ c0, sub_mul, one_mul, one_div, inv_mul_eq_div]
  linarith

theorem tapes_nonempty (k : ℕ) : (tapes k).Nonempty := Finset.card_pos.1 (by rw [card_tapes]; positivity)

/-- **One policy**: so the bound holds for every outcome of its coins, whatever their distribution. -/
theorem exact_policy (right : RightIfGood S A a c) (hA : 0 < A.length) {π : Policy} (hπ : π.Valid A.length) {s : ℕ} (hs : s ≤ A.length ^ a) :
    1 - 1 / (A.length : ℝ) ^ c ≤ prob (tapes (numBits a c A.length)) fun bits => Exact A π s (S.play bits A π s) := by
  classical
  have few := few_wrong_tapes S A right ({()} : Finset Unit) (fun _ => π) (fun _ _ => hπ) hs
  rw [Finset.card_product, Finset.card_singleton, Nat.one_mul] at few
  have few' : ((tapes (numBits a c A.length)).filter fun bits => ¬ Exact A π s (S.play bits A π s)).card * A.length ^ c ≤ (tapes (numBits a c A.length)).card := by
    refine (Nat.mul_le_mul_right _ (Finset.card_le_card_of_injOn (fun bits => ((), bits)) (fun bits hb => ?_) fun x _ y _ e => (Prod.mk.inj e).2)).trans few
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_singleton_self _, h1⟩, h2⟩)
  have := prob_of_few (space := tapes (numBits a c A.length)) (p := fun bits => Exact A π s (S.play bits A π s)) (pow_pos hA c) (tapes_nonempty _)
    (by convert few')
  rwa [Nat.cast_pow] at this

/-- For a service made of the file and an index: the index has to be right between the assignments, on good words. -/
theorem right_index (I : Index (List Bool)) (h : ∀ bits ∈ tapes (numBits a c A.length), ∀ as : List (ℕ × ℤ), as.length ≤ A.length ^ a →
      (∀ x ∈ as, x.1 < A.length) → Good 256 A.length (buildS A).val.slots (filePhases (buildS A).val as) (drawS a c A.length bits).val → I.RightAt bits A as) :
    RightIfGood (service I) A a c := fun bits hb qs hl hv g =>
  service_right I bits A qs hv (h bits hb _ ((List.length_filterMap_le _ _).trans hl) (valid_updates hv) g)

end RangeLIS.BelowHalf.Odds
