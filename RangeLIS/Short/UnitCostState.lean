import RangeLIS.Short.UnitCostStart

/-!
# Short proof, the costs of a group, part 4: one command of the group, and its birth

**Paper:** `lem:units` (d), `lem:structure-time`.

`Val s`: everything that was paid up to the state `s`: the bills of the jobs that are gone, and the `money` of the present units.  `Cred m s`: what the events of the period have saved.  **`step_cost`**: price of a command `+ Val + Cred' ≤ Val' + Cred`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock.Pay

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

variable {b h k u t τ D D' ω K Λ X e₀ : ℕ} {W : Truth} {r : Life} {E : Env} {G : Given} {A : Makers} {P : Part} {fin : Prop} {v : Ev} {d e : ℤ} {T : Tree}

def Val (A : Makers) (X : ℕ) (s : State) : ℕ := (s.old.map (billJ A X)).sum + s.tree.sum (money A X) + (s.start.toList.map (money A X)).sum
def Cred (c m : ℕ) (s : State) : ℕ := s.tree.sum (credit c m) + (s.start.toList.map (credit c m)).sum

/-- The weights of the names of the group. -/
def wtG (A : Makers) (W : Truth) (s : State) (j : ℕ) : ℕ := wt ((upT A s.save s.tree).termT W.n j).val

/-- **Every present unit is known.** -/
theorem all_fair (R : Ready A W E ω K h r) (hk : k ≤ r.cs.length) :
    (∀ P ∈ (clk W r k).tree.parts, Fair A (2 * ω) K (wtG A W (clk W r k)) (r.saved k) P) ∧ ∀ P, (clk W r k).start = some P → Cheap A K P := by
  have ok := clk_ok R hk
  have w1 : 1 ≤ 2 * ω := by have := R.one.1; omega
  have w2 : 1 ≤ 2 * K := by have := R.one.2; omega
  have cheap : ∀ P ∈ (clk W r k).parts, Cheap A K P := fun P hP => by
    have J := fun J hJ => (job_price R.good.times R.ok R.cap hk J (List.mem_append_right _ (List.mem_flatMap.2 ⟨P, hP, hJ⟩))).1
    unfold Part.jobs at J
    cases hs : P.sus with
    | none => rw [hs] at J; exact ⟨J _ (List.mem_singleton_self _), fun f q => by rw [hs] at q; cases q⟩
    | some f =>
      rw [hs] at J
      refine ⟨J _ List.mem_cons_self, fun f' q => ?_⟩
      rw [hs] at q; cases q
      have := J _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      unfold Job.key at this; rw [fixKind_eq] at this; exact this
  refine ⟨fun P hP => ?_, fun P hP => cheap P (List.mem_append_right _ (by rw [hP]; exact List.mem_singleton_self _))⟩
  have V := unit_view R.ok.truth (ok.tree.good P hP).1 (R.fine hk P hP).served w1 w2
  refine ⟨cheap P (List.mem_append_left _ hP), fun j => ?_, V.all.2, fun i => ?_⟩
  · unfold wt
    split
    · rename_i σ q
      have g := ((V.term j).2.2 σ q).size.1
      have c : 1 ≤ σ.count := by unfold TermView.count; split <;> omega
      omega
    · exact le_rfl
  · unfold wtG; rw [ok.save, group_term (Real.of R.ok.right) ok.tree hP]

/-! ### One command -/

/-- The root hears every event of the group. -/
theorem root_hears (h : T.Ok u W G τ D fin G.I.d G.I.e) (hv : G.I.dated W D D' = [(D', v)]) : T.root.Hears v := by
  have key : ∀ P : Part, (P.G.I.d = G.I.d ∧ P.G.I.e = G.I.e) → Fit u W G τ D fin P → P.Hears v := fun P r f => by
    have e : P.G.I = { G.I with D₀ := P.G.I.D₀ } := by
      obtain ⟨g1, g2, g3⟩ := f.same.2.2
      cases hI : P.G.I; rw [hI] at r g1 g2 g3; dsimp only at r g1 g2 g3
      rw [g1, g2, g3, r.1, r.2]
    have q := f.dated D D'
    have q' : P.G.I.dated W D D' = G.I.dated W D D' := by rw [e]; rfl
    rw [q', hv] at q
    by_contra n
    simp [n] at q
  cases T with
  | leaf P => exact key P h.1 h.2.1
  | cross P lo hi => exact key P h.1 h.2.1

theorem root_k (h : T.Ok u W G τ D fin G.I.d G.I.e) : T.root.k = (G.I.own W τ D).length := by
  cases T with
  | leaf P => exact own_unit h.2.1 h.1
  | cross P lo hi => exact own_unit h.2.1 h.1

theorem start_k (h : StartOk u W G τ D fin P) : P.k = (G.I.own W τ D).length := by
  rw [h.fit.k]; obtain ⟨D₀, Z, x, e⟩ := h.given; rw [e]; rfl

/-- There is an event in a period that ends. -/
theorem hit_period (hr : r.Right W) (hk : k ≤ r.cs.length) (hf : r.fin k) : 0 < (r.G.I.own W (r.saved k) (r.date k)).length := by
  cases k with
  | zero => obtain ⟨D, hD⟩ := hf; simp at hD
  | succ k =>
    have hc : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
    obtain ⟨⟨D, c⟩, hc'⟩ : ∃ c, c = r.cs[k] := ⟨_, rfl⟩
    rw [← hc'] at hc
    have e : c = .finish := (fin_succ hc).1 hf
    subst e
    rw [saved_succ hc, date_succ hc]
    exact (hr.finish k D hc).1

theorem act_split (s : State) (c : ℕ × Cmd) (R : Given → Rule) (t : Steps (UTree A × List ℕ))
    (ht : t = match c.2 with | .event v => (upT A s.save s.tree).eventT (R G) s.save c.1 v [] | .finish => (upT A s.save s.tree).finishT (R G) s.save c.1 [] | .renew => (upT A s.save s.tree).renewT c.1 G []) :
    ((groupWith R A).act (groupUp A G s) c.1 c.2).cost = t.cost + (s.start.toList.map fun P => (UState.startActT (R G) G s.save c.1 (upOf A P s.save) c.2).cost).sum ∧
      ((groupWith R A).act (groupUp A G s) c.1 c.2).val.2 = t.val.2 := by
  obtain ⟨T, st, sv, old⟩ := s
  subst ht
  obtain ⟨D, c⟩ := c
  cases st with
  | none => cases c <;> exact ⟨rfl, rfl⟩
  | some P =>
    refine ⟨?_, by cases c <;> rfl⟩
    simp only [Option.toList_some, List.map_singleton, List.sum_singleton]
    cases c <;> rfl

open Classical in
/-- **One command of the group.** -/
theorem step_cost (R : Ready A W E ω K h r) (hΛ : Sorts W Λ) (hX : Rates (2 * ω) K Λ X e₀) (hk : k < r.cs.length) :
    r.gprice (groupWith ruleOf A) k + Val A X (clk W r k) + Cred (2 * e₀) (if r.fin (k + 1) then 1 else 2) (clk W r (k + 1)) ≤ Val A X (clk W r (k + 1)) + Cred (2 * e₀) (if r.fin k then 1 else 2) (clk W r k) := by
  have hc : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem hk
  obtain ⟨c, hc'⟩ : ∃ c, c = r.cs[k] := ⟨_, rfl⟩
  rw [← hc'] at hc
  have hW := R.ok.truth
  have hr := R.ok.right
  have ih := clk_ok R hk.le
  have ih' := clk_ok R (Nat.succ_le_of_lt hk)
  obtain ⟨fT, fS⟩ := all_fair R (Nat.succ_le_of_lt hk)
  have le := date_le hr hc le_rfl
  have le' : c.1 ≤ W.es.length := (hr.inside _ (List.mem_of_getElem? hc)).2.trans hr.span.2
  have nx := dated_next hr hc
  have fn := fin_next hr hc
  -- the price of the command
  have gp : r.gprice (groupWith ruleOf A) k = ((groupWith ruleOf A).act (groupUp A r.G (clk W r k)) c.1 c.2).cost + fsum (wtG A W (clk W r (k + 1))) ((groupWith ruleOf A).act (groupUp A r.G (clk W r k)) c.1 c.2).val.2 := by
    unfold Life.gprice
    rw [hc, group_play R k hk.le, group_play R (k + 1) hk]
    refine congrArg _ (congrArg _ (List.map_congr_left fun j _ => ?_))
    rw [weight_eq]
    show wt ((upT A _ _).termT r.G.sd.n j).val = _
    rw [hr.seed]; rfl
  rw [gp]
  have cs := clock_succ (R := paper (Clock.quota W.n r.G.N.S)) hc
  change clk W r (k + 1) = State.step _ r.G (clk W r k) c at cs
  change State.Ok _ W r (k + 1) (clk W r (k + 1)) at ih'
  change State.Ok _ W r k (clk W r k) at ih
  generalize clk W r k = s at *
  generalize wtG A W (clk W r (k + 1)) = F at *
  obtain ⟨T, st, sv, old⟩ := s
  have sv0 : sv = r.saved k := ih.save
  subst sv0
  obtain ⟨D', c⟩ := c
  obtain ⟨a1, a2⟩ := act_split (A := A) (G := r.G) ⟨T, st, r.saved k, old⟩ (D', c) ruleOf _ rfl
  rw [a1, a2, ruleOf_eq hr]
  cases c with
  | event v =>
    have f : r.fin k = False := prop_fin ⟨fun h => (by cases fn.1 h), fun h => h.elim⟩
    have f' : ¬ r.fin (k + 1) := fun h => by cases (fin_succ hc).1 h
    have tr := ih.tree; have s0 := ih.start
    rw [f] at tr; simp only [f] at s0
    rw [show r.saved (k + 1) = r.saved k from saved_succ hc, cs] at fT
    rw [cs] at fS ⊢
    rw [ite_eq_right f', ite_eq_right (by rw [f]; exact id)]
    have t := event_cost hW hΛ hX (le.2.2 rfl) le' nx [] tr fT
    rw [ite_eq_left (root_hears tr nx)] at t
    unfold Val Cred State.step
    cases st with
    | none =>
      change _ ≤ _ + 0 + 0 at t
      simp only [Option.map_none, Option.toList_none, List.map_nil, List.sum_nil]
      (try dsimp only at t ⊢); omega
    | some P =>
      have s := start_event_cost (A := A) hW hΛ hX (s0 P rfl) (le.2.2 rfl) le' nx (fS _ rfl)
      simp only [Option.map_some, Option.toList_some, List.map_singleton, List.sum_singleton]
      change _ ≤ _ + 0 + 0 at t
      dsimp only at s t ⊢
      omega
  | finish =>
    have f : r.fin k = False := prop_fin ⟨fun h => (by cases fn.1 h), fun h => h.elim⟩
    have f' : r.fin (k + 1) := (fin_succ hc).2 rfl
    have tr := ih.tree; have s0 := ih.start
    rw [f] at tr; simp only [f] at s0
    have tr := tr.wait le.2.1 le' le.1 nx
    have hit := (hr.finish k D' hc).1
    rw [show r.saved (k + 1) = r.saved k from saved_succ hc, cs] at fT
    rw [cs] at fS ⊢
    rw [ite_eq_left f', ite_eq_right (by rw [f]; exact id)]
    have t := finish_cost hW hΛ hX [] tr fT
    rw [ite_eq_right (fun q => hit.ne' ((root_k tr).symm.trans q))] at t
    unfold Val Cred State.step
    cases st with
    | none =>
      change _ ≤ _ + 0 + 0 at t
      simp only [Option.map_none, Option.toList_none, List.map_nil, List.sum_nil]
      (try dsimp only at t ⊢); omega
    | some P =>
      have so := (s0 P rfl).wait le.2.1 le' nx
      have s := start_finish_cost (A := A) hW hΛ hX so (fun q => hit.ne' ((start_k so).symm.trans q)) (fS _ rfl)
      simp only [Option.map_some, Option.toList_some, List.map_singleton, List.sum_singleton]
      change _ ≤ _ + 0 + 0 at t
      dsimp only at s t ⊢
      omega
  | renew =>
    obtain ⟨g1, g2⟩ := fn.2 rfl
    have f : r.fin k = True := prop_fin ⟨fun _ => trivial, fun _ => g1⟩
    have hit := hit_period hr hk.le g1
    have f' : ¬ r.fin (k + 1) := fun h => by cases (fin_succ hc).1 h
    have tr := ih.tree; have s0 := ih.start
    rw [f, show r.date k = D' from g2] at tr; simp only [f, show r.date k = D' from g2] at s0
    rw [show r.date k = D' from g2] at hit
    have e1 : r.saved (k + 1) = D' := saved_succ hc
    have e2 : r.date (k + 1) = D' := date_succ hc
    -- nothing is saved any more
    have z0 : Cred (2 * e₀) 2 (clk W r (k + 1)) = 0 := by
      have q : (r.G.I.own W D' D').length = 0 := by rw [Place.own_self]; rfl
      have tk := ih'.tree; have sk := ih'.start
      rw [e1, e2] at tk; simp only [e1, e2] at sk
      have c0 : ∀ P : Part, P.k = 0 → credit (2 * e₀) 2 P = 0 := fun P h => by unfold credit; rw [h, Nat.mul_zero]
      unfold Cred
      have t0 := root_calm tk (by rw [root_k tk, q])
      have : (clk W r (k + 1)).tree.sum (credit (2 * e₀) 2) = 0 := by
        unfold Tree.sum
        exact List.sum_eq_zero fun x hx => by obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hx; exact c0 P (t0 P hP)
      rw [this]
      cases hs : (clk W r (k + 1)).start with
      | none => rfl
      | some P => simp only [Option.toList_some, List.map_singleton, List.sum_singleton]; rw [c0 P (by rw [start_k (sk P hs), q])]
    rw [ite_eq_right f', z0]
    rw [e1, cs] at fT
    rw [cs] at fS ⊢
    rw [ite_eq_left g1]
    have t := renew_cost hW hΛ hX [] tr fT
    rw [ite_eq_right (fun q => hit.ne' ((root_k tr).symm.trans q))] at t
    have dd := bill_deads (A := A) (X := X) D' (State.parts ⟨T, st, r.saved k, old⟩)
    unfold State.parts at dd
    rw [List.map_append, List.sum_append] at dd
    change T.sum (gone A X) + _ ≤ _ at dd
    unfold Val Cred State.step
    dsimp only
    rw [List.map_append, List.sum_append]
    unfold State.parts
    cases st with
    | none =>
      change _ ≤ _ + 0 + 0 at t
      simp only [Option.map_none, Option.toList_none, List.map_nil, List.sum_nil] at dd ⊢
      (try dsimp only at t dd ⊢); omega
    | some P =>
      have s := start_renew_cost (A := A) hW hΛ hX (s0 P rfl) (fun q => hit.ne' ((start_k (s0 P rfl)).symm.trans q)) (fS _ rfl)
      simp only [Option.map_some, Option.toList_some, List.map_singleton, List.sum_singleton] at dd ⊢
      change _ ≤ _ + 0 + 0 at t
      dsimp only at s t dd ⊢
      omega

end RangeLIS.Short.Clock.Pay
