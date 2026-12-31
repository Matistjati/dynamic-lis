import RangeLIS.Short.UnitCostSave

/-!
# Short proof, the costs of a group, part 3: the starting unit, and the bill of a job

**Paper:** `sec:sizes`, "starting unit"; `lem:suspend`.

The starting unit has no terms, so no names are written down.  `billJ X J`: the price of a job, as a parameter for `clock_run`: `birthX` for its birth, `runX` for its commands.  **`bill_part`**: it covers `money`, and `gone` for a unit that is replaced.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock.Pay

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

variable {b u t τ D D' ω K Λ X e₀ : ℕ} {W : Truth} {G : Given} {A : Makers} {P : Part} {fin : Prop} {v : Ev} {d e : ℤ} {T : Tree}

/-! ### The starting unit -/

theorem heavy_plain {B : SMaker} (s : B.State) : Heavy ((plainG B).view s) := fun _ => le_rfl

/-- It has no terms. -/
theorem heavy_start (h : P.kind = .leg ∨ P.kind = .bottom) : Heavy (upOf A P t).view := by
  intro j
  have key : ∀ {V : GView}, OrStill (upOf A P t).view V → Heavy V → 1 ≤ wt ((upOf A P t).view.term j).val := fun a c => by rw [still_wt a]; exact c j
  cases hs : P.sus with
  | none =>
    refine key (up_none hs) ?_
    rcases h with h | h <;> rw [h] <;> exact heavy_plain _
  | some f =>
    refine key (up_some hs) ?_
    rcases h with h | h <;> rw [h] <;> exact heavy_plain _

theorem _root_.RangeLIS.Short.Clock.StartOk.two (h : StartOk u W G τ D fin P) : P.kind = .leg ∨ P.kind = .bottom := h.kind.elim (fun q => Or.inr q.1) fun q => Or.inl q.1

theorem start_event_cost (hW : W.Ok b) (hΛ : Sorts W Λ) (hX : Rates ω K Λ X e₀) (h : StartOk u W G τ D False P) (h1 : D < D') (h2 : D' ≤ W.es.length) (hv : G.I.dated W D D' = [(D', v)]) (hc : Cheap A K (P.event (paper u) τ D' v)) :
    (UState.startActT (paper u) G τ D' (upOf A P τ) (.event v)).cost + money A X P + credit (2 * e₀) 2 (P.event (paper u) τ D' v) ≤ money A X (P.event (paper u) τ D' v) + credit (2 * e₀) 2 P := by
  have p := event_pay hW hΛ hX h.fit h1 h2 (by rw [h.dated]; exact hv) hc (heavy_start (by rw [(keep_event _ _).2]; exact h.two))
  have e : (UState.startActT (paper u) G τ D' (upOf A P τ) (.event v)).cost = ((upOf A P τ).eventT (paper u) τ D' v).cost + 0 := rfl
  rw [e]; omega

theorem start_finish_cost (hW : W.Ok b) (hΛ : Sorts W Λ) (hX : Rates ω K Λ X e₀) (h : StartOk u W G τ D False P) (hk : P.k ≠ 0) (hc : Cheap A K (P.finish (paper u) τ D)) :
    (UState.startActT (paper u) G τ D (upOf A P τ) .finish).cost + money A X P + credit (2 * e₀) 1 (P.finish (paper u) τ D) ≤ money A X (P.finish (paper u) τ D) + credit (2 * e₀) 2 P := by
  have sm := hX.small
  have p := finish_pay hW hΛ hX h.fit hk hc (heavy_start (by rw [(keep_finish _ _).2]; exact h.two))
  unfold UState.startActT; dsimp only
  rw [cost_bind, ite_eq_right (fun w => hk ((up_k P τ).symm.trans w))]
  simp only [cost_bind, cost_pure, cost_tick]; omega

/-- A new starting unit. -/
theorem startT_cost (hΛ : Sorts W Λ) (hX : Rates ω K Λ X e₀) {Z : List PaperText.Below.Pt} (hZ : Z.length ≤ W.n) (hc : Cheap A K (startOf G D Z)) :
    (UState.startT (A := A) G D Z).cost + 9 ≤ money A X (startOf G D Z) := by
  have few : 20 * (1 + Z.length) ≤ e₀ * (1 + Z.length) := Nat.mul_le_mul_right _ hX.small
  unfold startOf at hc ⊢
  unfold UState.startT
  rw [cost_bind, val_lenL, cost_lenL]
  have key : ∀ c m : ℕ, c + e₀ * (1 + Z.length) ≤ m → Z.length + 1 + c + 9 ≤ m := fun c m h => by omega
  split_ifs at hc ⊢ with q
  · have p := start_pay (κ := .bottom) (H := { G with I := { G.I with D₀ := D }, Z := Z, x := 1 }) hΛ hX hZ hc.1
    exact key _ _ p
  · have p := start_pay (κ := .leg) (H := { G with I := { G.I with D₀ := D }, Z := Z, x := sizeOf G.N.S Z.length }) hΛ hX hZ hc.1
    exact key _ _ p

theorem start_renew_cost (hW : W.Ok b) (hΛ : Sorts W Λ) (hX : Rates ω K Λ X e₀) (h : StartOk u W G τ D True P) (hk : P.k ≠ 0) (hc : Cheap A K (State.restart G D P)) :
    (UState.startActT (paper u) G τ D (upOf A P τ) .renew).cost + money A X P ≤ money A X (State.restart G D P) + credit (2 * e₀) 1 P + gone A X P := by
  have sm := hX.small
  unfold UState.startActT; dsimp only
  rw [cost_bind, ite_eq_right (fun w => hk ((up_k P τ).symm.trans w)), (upOf_same (A := A) (P := P) (τ := τ)).2.2.2.1]
  unfold State.restart at hc ⊢
  cases hs : P.sus with
  | none =>
    rw [hs] at hc
    have p := renew_pay (A := A) hX h.fit hs hk (heavy_start (by rw [(P.renew_keep (D := D)).2]; exact h.two))
    rw [ite_eq_right (by simp)]
    simp only [cost_bind, cost_pure, cost_tick]; omega
  | some f =>
    rw [hs] at hc
    have p := points_pay (A := A) hW hΛ hX h.fit hs
    have few : f.points.length ≤ W.n := by
      have o := (h.fit.old f hs).2
      have lab := h.fit.right.place.labels
      dsimp only at lab
      rw [o.points hW]
      have := pts_few (J := P.G.I) (D := D) hW lab.2.1
      omega
    have s := startT_cost hΛ hX few hc
    rw [ite_eq_left (by rfl)]
    simp only [cost_bind, cost_tick, points_val hW h.fit hs]
    omega

/-! ### The bill of a job -/

def birthX (X : ℕ) (a : Kind × Given) : ℕ := (if a.1 = .fixTrans ∨ a.1 = .fixLeg then 3 * X else X) * birthB a
def runX (A : Makers) (X : ℕ) (J : Job) : ℕ := 2 * A.run J + 2 * X * (evs J.life.cs).length
def billJ (A : Makers) (X : ℕ) (J : Job) : ℕ := birthX X J.key + runX A X J

theorem birthX_ge (X : ℕ) (a : Kind × Given) : X * birthB a ≤ birthX X a := Nat.mul_le_mul_right _ (by split_ifs <;> omega)
theorem birthX_le (X : ℕ) (a : Kind × Given) : birthX X a ≤ 3 * X * birthB a := Nat.mul_le_mul_right _ (by split_ifs <;> omega)
theorem birthX_fix (X : ℕ) (κ : Kind) (H : Given) : birthX X (UPart.fixOf κ, H) = 3 * X * birthB (UPart.fixOf κ, H) := by
  unfold birthX; rw [if_pos (by cases κ <;> simp [UPart.fixOf])]

/-- **What was paid for a unit is in the bill of its jobs.** -/
theorem bill_part (P : Part) (D : ℕ) : money A X P ≤ ((P.jobs D).map (billJ A X)).sum ∧ gone A X P ≤ if P.sus.isSome then ((P.jobs D).map (billJ A X)).sum else 0 := by
  have b0 := birthX_ge X (P.kind, P.G)
  unfold Part.jobs money gone
  cases hs : P.sus with
  | none =>
    dsimp only
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Option.isSome_none, Bool.false_eq_true, if_false, le_refl, and_true]
    show _ ≤ birthX X (P.kind, P.G) + (2 * A.run ⟨P.kind, ⟨P.G, P.cs, D⟩⟩ + 2 * X * (evs P.cs).length)
    rw [run_now, Nat.mul_assoc 2 X]; omega
  | some f =>
    have b1 := birthX_fix X P.kind f.G
    dsimp only
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Option.isSome_some, if_true]
    have e : billJ A X ⟨P.kind, ⟨P.G, P.cs, f.stop⟩⟩ + billJ A X ⟨P.fixKind, ⟨f.G, f.cs, D⟩⟩ =
        birthX X (P.kind, P.G) + (2 * runA A P.kind P.G P.cs + 2 * (X * (evs P.cs).length)) + (3 * (X * birthB (UPart.fixOf P.kind, f.G)) + (2 * runA A (UPart.fixOf P.kind) f.G f.cs + 2 * (X * (evs f.cs).length))) := by
      rw [fixKind_eq]
      unfold billJ runX
      dsimp only [Job.key]
      rw [run_now, run_now, b1]; ring
    rw [e]
    unfold money; rw [hs]; dsimp only
    rw [Nat.mul_assoc 2 X (birthB _)]
    constructor <;> omega

theorem bill_deads (D : ℕ) : ∀ Us : List Part, (Us.map (gone A X)).sum ≤ ((deads D Us).map (billJ A X)).sum
  | [] => Nat.zero_le _
  | P :: Us => by
    have h := (bill_part (A := A) (X := X) P D).2
    have ih := bill_deads D Us
    rw [deads_cons, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
    split_ifs at h ⊢ <;> (try simp only [List.map_nil, List.sum_nil]) <;> omega

end RangeLIS.Short.Clock.Pay
