import RangeLIS.PaperText.FWholeParts

/-!
# The paragraphs *Epoch*, *Events* and *Queries* of a section of an earlier version of the text, for the program of the text

The epoch is `epochW`: the outer partition with a small piece for each leaf (`leafTerms`), the layers and their routes for each high rectangle (`highW`), and the division, the routes and `Save` for each low rectangle (`lowW`).  `epoch_paragraphs` has the three
sums over the outer terms, when the random numbers are good (`Ctx.good`; the other outcomes are in `thm_below_program`, by the stopping rule).
-/

namespace RangeLIS.PaperText.Below
open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.Steps
open scoped RangeLIS.BelowHalf.Scale
open RangeLIS.PivotAlg (lg)
open RangeLIS.BelowHalf.Scale (side)

/-- The events `zs`, one after the other. -/
def eventsS (O : EpochOps) (env : Env) : O.State → List Phase → Steps O.State
  | x, [] => do tick; return x
  | x, z :: zs => do
    tick
    let y ← O.push env x z.head z.fill
    eventsS O env y zs

variable {a c : ℕ}

theorem eventsS_ok {O : EpochOps} {Inv : Ctx a c → ℕ → ℕ → O.State → ℕ → Prop} {u g q : ℕ → ℕ} (G : EpochGood O Inv u g q) (C : Ctx a c) {s : ℕ} : ∀ (m t : ℕ) (x : O.State) (φ : ℕ), Inv C s t x φ → s ≤ t →
    t + m ≤ s + E⟮side C.n⟯ → t + m ≤ C.zs.length → let r := eventsS O C.env x ((C.zs.drop t).take m)
    ∃ φ', Inv C s (t + m) r.val φ' ∧ r.cost + φ' ≤ φ + m * (u C.n + 1) + 1
  | 0, t, x, φ, h, _, _, _ => by
    simp only [List.take_zero, eventsS, val_bind, val_pure, cost_bind, cost_tick, cost_pure, Nat.add_zero]
    exact ⟨φ, h, by omega⟩
  | m + 1, t, x, φ, h, hs, hE, ht => by
    have l : t < C.zs.length := by omega
    obtain ⟨φ₁, h1, c1⟩ := G.push C s t x φ h hs (by omega) l
    obtain ⟨φ₂, h2, c2⟩ := eventsS_ok G C m (t + 1) _ φ₁ h1 (by omega) (by omega) (by omega)
    rw [List.drop_eq_getElem_cons l, List.take_succ_cons]
    simp only [eventsS, val_bind, cost_bind, cost_tick]
    refine ⟨φ₂, by rw [show t + (m + 1) = t + 1 + m by omega]; exact h2, ?_⟩
    rw [Nat.succ_mul]; omega

/-- The three paragraphs for an epoch made of parts that keep their contracts. -/
theorem paragraphs_of (P : Parts a c) : ∃ K e : ℕ, ∀ (C : Ctx a c) (s m : ℕ), m ≤ E⟮side C.n⟯ → s + m ≤ C.zs.length →
    let u := unit K e C.n
    let x := P.epoch.opn C.env (C.pts s)
    let r := eventsS P.epoch C.env x.val ((C.zs.drop s).take m)
    x.cost ≤ u * N⟮side C.n⟯ ∧ r.cost ≤ m * (u * T⟮side C.n⟯) + 1 ∧
    ∀ i j : ℤ, 0 ≤ i → i ≤ j → j ≤ 2 * C.n → (P.epoch.ask C.env r.val i j).val = C.H (s + m) i j ∧ (P.epoch.ask C.env r.val i j).cost ≤ u * T⟮side C.n⟯ := by
  have G := epoch_good (join_good P)
  refine ⟨(P.K + 1) * 2 ^ 26, P.e + 3, fun C s m hm hl => ?_⟩
  obtain ⟨o1, o2⟩ := G.opn C s (by omega)
  obtain ⟨φ, h1, h2⟩ := eventsS_ok G C m s _ 0 o1 le_rfl (by omega) hl
  have T0 : 1 ≤ lg C.n ^ (P.e + 3) * T⟮side C.n⟯ := Nat.mul_pos (Nat.pow_pos (by have := Account.two_le_lg C.n; omega)) (Nat.pow_pos (by have := Scale.two_le_side C.n; omega))
  have le : (P.K + 1) * 2 ^ 23 * lg C.n ^ (P.e + 3) * T⟮side C.n⟯ + 1 ≤ (P.K + 1) * 2 ^ 26 * lg C.n ^ (P.e + 3) * T⟮side C.n⟯ := by
    have more : 1 ≤ (P.K + 1) * 2 ^ 23 * 7 * (lg C.n ^ (P.e + 3) * T⟮side C.n⟯) := Nat.mul_pos (by positivity) T0
    calc _ = (P.K + 1) * 2 ^ 23 * (lg C.n ^ (P.e + 3) * T⟮side C.n⟯) + 1 := by ring
      _ ≤ (P.K + 1) * 2 ^ 23 * (lg C.n ^ (P.e + 3) * T⟮side C.n⟯) + (P.K + 1) * 2 ^ 23 * 7 * (lg C.n ^ (P.e + 3) * T⟮side C.n⟯) := Nat.add_le_add_left more _
      _ = _ := by ring
  refine ⟨o2, ?_, fun i j h0 hij hj => ?_⟩
  · have := Nat.mul_le_mul_left m le
    unfold unit
    exact (Nat.le_add_right _ φ).trans (h2.trans (by omega))
  · obtain ⟨q1, q2⟩ := G.ask C s (s + m) _ φ h1 (by omega) hl i j h0 hij hj
    exact ⟨q1, q2.trans ((Nat.le_succ _).trans le)⟩

/-- **The time of an epoch** (a section of an earlier version of the text), with `R = side n`, `T = R⁴ = O(n^(4/9))`, `E = R⁵`, `N = R⁹ = O(n)`:
* *Epoch*: "So `Epoch` takes `Õ(n)` time": the outer partition, all small pieces, layers, routes and saved states together.  Since `N = E · T`, this is `Õ(S)` for each of the `E` events of the epoch before ("is paid by the `E` events of the last one");
* *Events*: "An event concerns `Õ(1)` outer terms. … it takes `Õ(S)` time in each of them on average": the first `m` events of the epoch take `m · Õ(R⁴)` together, for **every** `m ≤ E`; this is the sum over the outer terms whose span contains the event;
* *Queries*: "A leaf takes `Õ(S)` time, a high rectangle `Õ(R³)`, and a low one `Õ(RG) = Õ(S)`": every single query takes `Õ(R⁴)`, after any number of events, and its value is `LIS` of the pair (`C.H`).
The epoch may begin after any number `s` of events.  The numbers `K`, `e` do not depend on `n` or on the history.  `C` contains the hypothesis that the random numbers are good for this history.
Differences: slots and heights in steps of two; the `+ 1` is the end of the list of the events. -/
theorem epoch_paragraphs (a c : ℕ) : ∃ K e : ℕ, ∀ (C : Ctx a c) (s m : ℕ), m ≤ E⟮side C.n⟯ → s + m ≤ C.zs.length →
    let u := unit K e C.n
    let x := epochW.opn C.env (C.pts s)
    let r := eventsS epochW C.env x.val ((C.zs.drop s).take m)
    x.cost ≤ u * N⟮side C.n⟯ ∧ r.cost ≤ m * (u * T⟮side C.n⟯) + 1 ∧
    ∀ i j : ℤ, 0 ≤ i → i ≤ j → j ≤ 2 * C.n → (epochW.ask C.env r.val i j).val = C.H (s + m) i j ∧ (epochW.ask C.env r.val i j).cost ≤ u * T⟮side C.n⟯ := by
  obtain ⟨P, h, -⟩ := exists_text_parts a c
  rw [← h]
  exact paragraphs_of P

end RangeLIS.PaperText.Below
