import RangeLIS.PaperText.EGeneralTime

/-!
# The selector for one rectangle and one layer, contract

Text: `lem:pick`. The quotations are from an earlier draft of paper 2, where it is Lemma 2, "one layer". "Let `I=[x1,x2]`, `Z=[z1,z2]` be nonempty with `x2<μ≤z1`. Fix an antichain of `k` vertices `p` in the closed slab, with heights
`y_p∈[x1,z2]`, listed in increasing height. Suppose the length in `(x1,z2]` stays at most `H`. The two legs are `F(x,p)=d((a0,x),p)`, `B(p,z)=d(p,(a1,z))`. … For any positive integer
period `D` we can return `max_{p: x≤y_p≤z} (F(x,p)+B(p,z))` in worst case `O~(1+min(D,k))` time. The additional build time is `O~(1+k+H)` and the additional amortised cost per incident
event is `O~(1+k+H/D)` in every prefix. … They exclude maintaining the two legs."

* `d` is `ch P` (`EDefs.lean`), `P` the points of the span `(a0,a1] × (x1,z2]` at one date. Pivot `p (i+1)` has the number `i : ℕ`, `i < k`, as in `lem_general_b_text`.
* **The legs are an input**: `PickLegs σ` has the two counted readers for a state `s : σ` of the legs. A state of the selector contains states of the legs (the one of the last build and
  the current one), no reader. `PickReads`: the readers are right for `P`. `PickChanged`: the report of one event. `lem_general_b_text` gives both (`PLegs.lean`).
* **`LayerPick O inv R`**: `inv st s P j`: the selector state `st` with the current legs `s` is right for the points `P`, and it has `j` events in its log. The three operations, one price
  each; an event has the price of a build if and only if it is the `D`-th one since the last build.
* `pick_prefix`: from that the amortised bound for every prefix of a history.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.Steps RangeLIS.PaperText.E
open DynLIS.CubeOuter (Price Band Jump lg)

/-! ### The input -/

/-- The rectangle `[x1,x2] × [z1,z2]`, the period `D`, and a bound `n` for the heights. -/
structure PickBox where
  x1 : ℤ
  x2 : ℤ
  z1 : ℤ
  z2 : ℤ
  D : ℕ
  n : ℕ

/-- The readers of the two legs: `F s i x` is `d((a0,x), p_{i+1})`, `B s i z` is `d(p_{i+1}, (a1,z))`, in the state `s` of the legs. -/
structure PickLegs (σ : Type) where
  F : σ → ℕ → ℤ → Steps ℤ
  B : σ → ℕ → ℤ → Steps ℤ

/-- For each pivot the `x` and the `z` at which its two legs change, by one event (the type of `LegOps.event`). -/
abbrev PickReport := List (Option Band × Option Jump)

/-- The program. `σ` are the states of the legs, `τ` those of the selector. `event` gets the new state of the legs and the report. -/
structure PickOps (σ τ : Type) where
  build : PickBox → PickLegs σ → List E.Pt → σ → Steps τ
  event : PickBox → PickLegs σ → τ → σ → PickReport → Steps τ
  read : PickBox → PickLegs σ → τ → ℤ → ℤ → Steps (Option ℤ)

/-! ### Hypotheses -/

/-- "Let `I`, `Z` be nonempty with `x2 < μ ≤ z1`. Fix an antichain of `k` vertices in the closed slab, with heights `y_p ∈ [x1,z2]`, listed in increasing height." -/
structure PickLayer (q : PickBox) (a b : ℤ) (k : ℕ) (p : ℤ → E.Pt) : Prop where
  slab : a ≤ b
  order : q.x1 ≤ q.x2 ∧ q.x2 < q.z1 ∧ q.z1 ≤ q.z2
  keys : -(q.n : ℤ) ≤ q.x1 ∧ q.z2 ≤ q.n
  period : 1 ≤ q.D
  anti : Anti k p
  inside : ∀ i : ℤ, 1 ≤ i → i ≤ k → (a ≤ (p i).1 ∧ (p i).1 ≤ b) ∧ q.x1 ≤ (p i).2 ∧ (p i).2 ≤ q.z2

/-- The points of the span at one date. "Suppose the length in `(x1,z2]` stays at most `H`." "No two points share a slot or height." -/
structure PickPts (q : PickBox) (a b : ℤ) (H : ℕ) (P : Finset E.Pt) : Prop where
  rect : ∀ c ∈ P, (a < c.1 ∧ c.1 ≤ b) ∧ q.x1 < c.2 ∧ c.2 ≤ q.z2
  one : OnePer P
  len : len P ≤ H

/-- "A point event inserts or deletes a point." -/
def PickStep (P P' : Finset E.Pt) : Prop := ∃ c, (c ∉ P ∧ P' = insert c P) ∨ (c ∈ P ∧ P' = P.erase c)

/-- "They are available in `O~(1)` time at feasible pairs": at most `κ` steps, in the state `s`, for the points `P`. -/
def PickReads {σ : Type} (L : PickLegs σ) (κ : ℕ) (q : PickBox) (a b : ℤ) (k : ℕ) (p : ℤ → E.Pt) (s : σ) (P : Finset E.Pt) : Prop := ∀ i : ℕ, i < k →
  (∀ x, q.x1 ≤ x → x ≤ (p (i + 1)).2 → (L.F s i x).val = ch P (a, x) (p (i + 1)) ∧ (L.F s i x).cost ≤ κ) ∧
    ∀ z, (p (i + 1)).2 ≤ z → z ≤ q.z2 → (L.B s i z).val = ch P (p (i + 1)) (b, z) ∧ (L.B s i z).cost ≤ κ

/-- "An event in the span gives the interval of changed arguments of each leg at each pivot, empty allowed." -/
def PickChanged (q : PickBox) (a b : ℤ) (k : ℕ) (p : ℤ → E.Pt) (rep : PickReport) (P P' : Finset E.Pt) : Prop := ∀ i : ℕ, i < k → ∃ o, rep[i]? = some o ∧
  (∀ x, q.x1 ≤ x → x ≤ (p (i + 1)).2 → (ch P (a, x) (p (i + 1)) ≠ ch P' (a, x) (p (i + 1)) ↔ ∃ B ∈ o.1, B.Row x)) ∧
    ∀ z, (p (i + 1)).2 ≤ z → z ≤ q.z2 → (ch P (p (i + 1)) (b, z) ≠ ch P' (p (i + 1)) (b, z) ↔ ∃ I ∈ o.2, I.At z)

/-! ### The answer and the contract -/

/-- `max_{p: x≤y_p≤z} (F(x,p)+B(p,z))` for the points `P`; `none` is `-∞`. -/
def PickAnswer (a b : ℤ) (k : ℕ) (p : ℤ → E.Pt) (P : Finset E.Pt) (x z : ℤ) : Option ℤ → Prop
  | none => ∀ i : ℕ, i < k → ¬ (x ≤ (p (i + 1)).2 ∧ (p (i + 1)).2 ≤ z)
  | some v => IsGreatest {w : ℤ | ∃ i : ℕ, i < k ∧ (x ≤ (p (i + 1)).2 ∧ (p (i + 1)).2 ≤ z) ∧ w = ch P (a, x) (p (i + 1)) + ch P (p (i + 1)) (b, z)} v

/-- **`lem:pick`, contract.** `inv q L κ (a, b) k p H st s P j`. The price `R.unit n κ` is `c · lg n ^ e · (κ + 1)`, with `κ` for one read of a leg. -/
def LayerPick {σ τ : Type} (O : PickOps σ τ) (inv : PickBox → PickLegs σ → ℕ → ℤ × ℤ → (k : ℕ) → (ℤ → E.Pt) → ℕ → τ → σ → Finset E.Pt → ℕ → Prop) (R : Price) : Prop :=
  ∀ (q : PickBox) (L : PickLegs σ) (κ : ℕ) (a b : ℤ) (k H : ℕ) (p : ℤ → E.Pt), PickLayer q a b k p → let U := R.unit q.n κ; let ok := inv q L κ (a, b) k p H
  (∀ s P, PickPts q a b H P → PickReads L κ q a b k p s P → let r := O.build q L (pivList k p) s
    ok r.val s P 0 ∧ r.cost ≤ U * (1 + k + H)) ∧
  (∀ st s P j s' P' rep, ok st s P j → PickPts q a b H P' → PickStep P P' → PickReads L κ q a b k p s' P' → PickChanged q a b k p rep P P' → let r := O.event q L st s' rep
    (j + 1 < q.D ∧ ok r.val s' P' (j + 1) ∧ r.cost ≤ U * (1 + k)) ∨ (j + 1 = q.D ∧ ok r.val s' P' 0 ∧ r.cost ≤ U * (1 + k + H))) ∧
  ∀ st s P j x z, ok st s P j → q.x1 ≤ x → x ≤ q.x2 → q.z1 ≤ z → z ≤ q.z2 → let r := O.read q L st x z
    PickAnswer a b k p P x z r.val ∧ r.cost ≤ U * (1 + min q.D k)

/-! ### Every prefix -/

/-- The selector after `t` events. `s t` are the legs after `t` events, `rep t` is the report of the event from `t` to `t + 1`. -/
def pickAfter {σ τ : Type} (O : PickOps σ τ) (q : PickBox) (L : PickLegs σ) (s : ℕ → σ) (rep : ℕ → PickReport) (st : τ) : ℕ → Steps τ
  | 0 => pure st
  | t + 1 => do
    let st ← pickAfter O q L s rep st t
    O.event q L st (s (t + 1)) (rep t)

/-- "The additional amortised cost per incident event is `O~(1+k+H/D)` in every prefix", and the state is right after every event. -/
theorem pick_prefix {σ τ : Type} {O : PickOps σ τ} {inv : PickBox → PickLegs σ → ℕ → ℤ × ℤ → (k : ℕ) → (ℤ → E.Pt) → ℕ → τ → σ → Finset E.Pt → ℕ → Prop} {R : Price}
    (hO : LayerPick O inv R) {q : PickBox} {L : PickLegs σ} {κ : ℕ} {a b : ℤ} {k H T : ℕ} {p : ℤ → E.Pt} (hq : PickLayer q a b k p) {P : ℕ → Finset E.Pt} {s : ℕ → σ}
    {rep : ℕ → PickReport} (hP : ∀ t ≤ T, PickPts q a b H (P t)) (hs : ∀ t ≤ T, PickReads L κ q a b k p (s t) (P t)) (hstep : ∀ t < T, PickStep (P t) (P (t + 1)))
    (hrep : ∀ t < T, PickChanged q a b k p (rep t) (P t) (P (t + 1))) {st : τ} (h0 : inv q L κ (a, b) k p H st (s 0) (P 0) 0) :
    ∀ t ≤ T, let r := pickAfter O q L s rep st t
      (∃ j, inv q L κ (a, b) k p H r.val (s t) (P t) j) ∧ r.cost ≤ R.unit q.n κ * (3 * t * (1 + k + H / q.D)) := by
  obtain ⟨-, ev, -⟩ := hO q L κ a b k H p hq
  have hD := hq.period
  -- `c` rebuilds so far, `j` events since the last one
  have key : ∀ t ≤ T, let r := pickAfter O q L s rep st t
      ∃ j c, inv q L κ (a, b) k p H r.val (s t) (P t) j ∧ c * q.D + j = t ∧ r.cost ≤ R.unit q.n κ * (t * (1 + k) + c * (1 + k + H)) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨0, 0, h0, by simp, by simp [pickAfter]⟩
    | succ t ih =>
      intro ht
      obtain ⟨j, c, h1, h2, h3⟩ := ih (by omega)
      simp only [pickAfter, val_bind, cost_bind]
      rcases ev _ _ _ j _ _ (rep t) h1 (hP _ ht) (hstep t ht) (hs _ ht) (hrep t ht) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · refine ⟨j + 1, c, e2, by omega, (Nat.add_le_add h3 e3).trans ?_⟩
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by linarith)
      · refine ⟨0, c + 1, e2, by rw [← h2, ← e1]; ring, (Nat.add_le_add h3 e3).trans ?_⟩
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by linarith)
  intro t ht
  obtain ⟨j, c, h1, h2, h3⟩ := key t ht
  refine ⟨⟨j, h1⟩, h3.trans (Nat.mul_le_mul_left _ ?_)⟩
  have c1 : c ≤ t := by nlinarith
  have c2 : c * H ≤ t * (H / q.D + 1) := by
    have := (Nat.lt_div_mul_add (a := H) hD).le
    have h4 : H ≤ q.D * (H / q.D + 1) := by linarith
    calc c * H ≤ c * (q.D * (H / q.D + 1)) := Nat.mul_le_mul_left _ h4
      _ = c * q.D * (H / q.D + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have c3 : c * (1 + k) ≤ t * (1 + k) := Nat.mul_le_mul_right _ c1
  generalize H / q.D = h at *
  nlinarith

end RangeLIS.PaperText.Below
