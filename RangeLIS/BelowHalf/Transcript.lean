module

public import RangeLIS.BelowHalf.Service
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Range LIS with both operations below `√n`, part 1: facts about runs

For every service (`BelowHalf/Service.lean`) and every policy:
* `run_take`: a shorter run is the beginning of a longer one, with the same steps. So "for every prefix" and "for every number of
  requests" are the same.
* `run_eq_runOn`: **the coupling.** If the service answers right on the requests of the *ideal* run, taken as a fixed list, then the run
  against the policy is this one. `exact_of_fixed` is the same for whole runs, `few_wrong` for a finite set of tapes:
  a bound for the tapes that fail on a fixed list of requests holds for every policy, also with coins of its own.
  This is the last step; that few tapes fail on a fixed list is not claimed here.
* `within_of_potential`: how the two accounts are bounded, on every tape, also where replies are wrong.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open Steps

variable {τ : Type} (S : Service τ)

/-! ### Prefixes and stops -/

theorem run_take (π : Policy) {s' s : ℕ} (h : s' ≤ s) (σ : S.State) (seen : List Reply) :
    S.run π s' σ seen = (S.run π s σ seen).take s' := by
  induction s' generalizing s σ seen with
  | zero => simp [Service.run]
  | succ s' ih =>
    obtain ⟨s, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
    simp only [Service.run]
    cases π seen with
    | none => rfl
    | some q => exact congrArg (List.cons _) (ih (by omega) _ _)

theorem ideal_take (π : Policy) {s' s : ℕ} (h : s' ≤ s) (A : List ℤ) (seen : List Reply) :
    ideal π s' A seen = (ideal π s A seen).take s' := by
  induction s' generalizing s A seen with
  | zero => simp [ideal]
  | succ s' ih =>
    obtain ⟨s, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
    simp only [ideal]
    cases π seen with
    | none => rfl
    | some q => exact congrArg (List.cons _) (ih (by omega) _ _)

theorem length_run_le (π : Policy) (s : ℕ) (σ : S.State) (seen : List Reply) : (S.run π s σ seen).length ≤ s := by
  rw [run_take S π le_rfl]; exact List.length_take_le _ _

theorem length_ideal_le (π : Policy) (s : ℕ) (A : List ℤ) (seen : List Reply) : (ideal π s A seen).length ≤ s := by
  rw [ideal_take π le_rfl]; exact List.length_take_le _ _

/-- The requests of a policy that stays in range are in range. -/
theorem valid_ideal {n : ℕ} {π : Policy} (h : π.Valid n) (s : ℕ) (A : List ℤ) (seen : List Reply) :
    ∀ q ∈ (ideal π s A seen).map Prod.fst, q.Valid n := by
  induction s generalizing A seen with
  | zero => simp [ideal]
  | succ s ih =>
    simp only [ideal]
    cases hq : π seen with
    | none => simp
    | some q =>
      intro q' hq'
      rcases List.mem_cons.1 hq' with e | h'
      · exact h seen q' (by rw [hq, e]; exact Option.mem_some_self q)
      · exact ih _ _ q' h'

/-! ### From fixed requests to a policy that sees the replies -/

theorem idealOn_ideal (π : Policy) (s : ℕ) (A : List ℤ) (seen : List Reply) :
    idealOn A ((ideal π s A seen).map Prod.fst) = ideal π s A seen := by
  induction s generalizing A seen with
  | zero => rfl
  | succ s ih =>
    simp only [ideal]
    cases π seen with
    | none => rfl
    | some q => simp only [List.map_cons, idealOn, ih]

/-- **The coupling.** -/
theorem run_eq_runOn (π : Policy) (s : ℕ) (A : List ℤ) (σ : S.State) (seen : List Reply)
    (h : (S.runOn σ ((ideal π s A seen).map Prod.fst)).map Event.said = ideal π s A seen) :
    S.run π s σ seen = S.runOn σ ((ideal π s A seen).map Prod.fst) := by
  induction s generalizing A σ seen with
  | zero => rfl
  | succ s ih =>
    simp only [ideal, Service.run] at h ⊢
    cases hq : π seen with
    | none => rfl
    | some q =>
      simp only [hq, List.map_cons, Service.runOn, List.cons.injEq, Event.said, Prod.mk.injEq, true_and] at h ⊢
      rw [h.1]
      exact ih _ _ _ h.2

/-- The service, started with `A` on the tape `ω`, answers right on the fixed requests `qs`. -/
def RightOn (ω : τ) (A : List ℤ) (qs : List Req) : Prop :=
  (S.runOn (S.start ω A).val qs).map Event.said = idealOn A qs

theorem exact_of_fixed (ω : τ) (A : List ℤ) (π : Policy) (s : ℕ) (h : RightOn S ω A ((ideal π s A []).map Prod.fst)) :
    Exact A π s (S.play ω A π s) := by
  have h' : (S.runOn (S.start ω A).val ((ideal π s A []).map Prod.fst)).map Event.said = ideal π s A [] := h.trans (idealOn_ideal π s A [])
  rw [Exact, Service.play, run_eq_runOn S π s A _ [] h', h']

open Classical in
/-- **A bound for every fixed list of requests is a bound for every policy**, and on average over the coins of a policy. -/
theorem few_wrong (tapes : Finset τ) (A : List ℤ) (s m : ℕ)
    (few : ∀ qs : List Req, qs.length ≤ s → (∀ q ∈ qs, q.Valid A.length) →
      (tapes.filter fun ω => ¬ RightOn S ω A qs).card * m ≤ tapes.card)
    {Γ : Type} (coins : Finset Γ) (π : Γ → Policy) (hπ : ∀ g ∈ coins, (π g).Valid A.length) :
    ((coins ×ˢ tapes).filter fun z => ¬ Exact A (π z.1) s (S.play z.2 A (π z.1) s)).card * m ≤ (coins ×ˢ tapes).card := by
  have each : ∀ g ∈ coins, (tapes.filter fun ω => ¬ Exact A (π g) s (S.play ω A (π g) s)).card * m ≤ tapes.card := fun g hg => by
    refine (Nat.mul_le_mul_right m (Finset.card_le_card fun ω hω => ?_)).trans
      (few ((ideal (π g) s A []).map Prod.fst) (by rw [List.length_map]; exact length_ideal_le _ _ _ _) (valid_ideal (hπ g hg) s A []))
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hω
    exact Finset.mem_filter.2 ⟨h1, fun h => h2 (exact_of_fixed S ω A (π g) s h)⟩
  rw [Finset.card_filter, Finset.sum_product, Finset.card_product, Finset.sum_mul]
  calc _ ≤ ∑ _g ∈ coins, tapes.card := Finset.sum_le_sum fun g hg => by
        have := each g hg
        rwa [Finset.card_filter] at this
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

/-! ### Accounts -/

/-- **A potential**: if each assignment pays for its steps and for the growth of `Φ`, and `Φ` is `0` at the start, then the assignments
of every prefix cost at most `U` on average. `Inv A σ` is kept by all requests in range. -/
theorem within_of_potential {n U Q : ℕ} (Inv : List ℤ → S.State → Prop) (Φ : S.State → ℕ)
    (upd : ∀ A σ p v, Inv A σ → p < n → Inv (A.set p v) (S.assign σ p v).val ∧ (S.assign σ p v).cost + Φ (S.assign σ p v).val ≤ Φ σ + U)
    (ask : ∀ A σ l r, Inv A σ → l ≤ n → r < n → (S.ask σ l r).cost ≤ Q)
    {π : Policy} (hπ : π.Valid n) {A : List ℤ} {σ : S.State} (h : Inv A σ) (h0 : Φ σ = 0) (s : ℕ) (seen : List Reply) :
    Within U Q (S.run π s σ seen) := by
  have key : ∀ (s : ℕ) (A : List ℤ) (σ : S.State) (seen : List Reply), Inv A σ →
      updSteps (S.run π s σ seen) ≤ Φ σ + numUpd (S.run π s σ seen) * U ∧ ∀ c ∈ askSteps (S.run π s σ seen), c ≤ Q := by
    intro s
    induction s with
    | zero => intro A σ seen _; simp [Service.run, updSteps, askSteps]
    | succ s ih =>
      intro A σ seen h
      simp only [Service.run]
      cases hq : π seen with
      | none => simp [updSteps, askSteps]
      | some q =>
        have hv := hπ seen q (by simp [hq])
        cases q with
        | assign p v =>
          obtain ⟨a1, a2⟩ := upd A σ p v h hv
          obtain ⟨b1, b2⟩ := ih _ (S.assign σ p v).val (.ack :: seen) a1
          have e : S.serve σ (.assign p v) = ⟨((S.assign σ p v).val, .ack), (S.assign σ p v).cost⟩ := rfl
          dsimp only
          rw [e]
          generalize S.run π s (S.assign σ p v).val (.ack :: seen) = L at *
          have e1 : updSteps (⟨.assign p v, .ack, (S.assign σ p v).cost⟩ :: L) = (S.assign σ p v).cost + updSteps L := rfl
          have e2 : numUpd (⟨.assign p v, .ack, (S.assign σ p v).cost⟩ :: L) = numUpd L + 1 := rfl
          refine ⟨?_, b2⟩
          rw [e1, e2, Nat.add_mul, Nat.one_mul]
          omega
        | ask l r =>
          have a := ask A σ l r h hv.1 hv.2
          obtain ⟨b1, b2⟩ := ih A σ (.len (S.ask σ l r).val :: seen) h
          have e : S.serve σ (.ask l r) = ⟨(σ, .len (S.ask σ l r).val), (S.ask σ l r).cost⟩ := rfl
          dsimp only
          rw [e]
          refine ⟨b1, fun c hc => ?_⟩
          rcases List.mem_cons.1 (show c ∈ (S.ask σ l r).cost :: askSteps _ from hc) with rfl | hc
          · exact a
          · exact b2 c hc
  refine ⟨fun s' => ?_, (key s A σ seen h).2⟩
  rcases Nat.le_total s' s with hs | hs
  · rw [← run_take S π hs]
    have := (key s' A σ seen h).1
    omega
  · rw [List.take_of_length_le ((length_run_le S π s σ seen).trans hs)]
    have := (key s A σ seen h).1
    omega

end RangeLIS.BelowHalf
