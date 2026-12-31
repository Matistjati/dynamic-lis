import RangeLIS.Short.TimeSave

/-!
# Short proof, the bill: all moments

**Paper:** `lem:suspend`: "All suspensions and replacements together cost `≤ KS` for each event", for each prefix of the events.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

variable {b ℓ k : ℕ} {W : Truth} {r : Life}

/-- What one event of the group pays: `S + c + ρ` for each unit that it concerns. -/
def fee (ℓ n S : ℕ) : ℕ := (ℓ + 2) * (S + coinC (4 * (ℓ + 1)) n S + 4 * (ℓ + 1))

theorem events_succ {c : ℕ × Cmd} (h : r.cs[k]? = some c) : r.events (k + 1) = r.events k + if c.2.event?.isSome then 1 else 0 := by
  unfold Life.events; rw [List.take_add_one, h, List.countP_append]; simp [List.countP_cons]

theorem finishes_succ {c : ℕ × Cmd} (h : r.cs[k]? = some c) : r.finishes (k + 1) = r.finishes k + if c.2.isFinish then 1 else 0 := by
  unfold Life.finishes; rw [List.take_add_one, h, List.countP_append]; simp [List.countP_cons]

theorem renews_succ {c : ℕ × Cmd} (h : r.cs[k]? = some c) : r.renews (k + 1) = r.renews k + if c.2.isRenew then 1 else 0 := by
  unfold Life.renews; rw [List.take_add_one, h, List.countP_append]; simp [List.countP_cons]

/-- **The coins at each moment.** -/
theorem coins_all (hW : W.Ok b) (hn : Nice W.n r.G.N.S) (hr : r.Right W) (hl : r.G.I.e - r.G.I.d < 2 ^ ℓ) : ∀ {k : ℕ}, k ≤ r.cs.length →
    (clock (paper (quota W.n r.G.N.S)) r k).coins (4 * (ℓ + 1)) (coinC (4 * (ℓ + 1)) W.n r.G.N.S) ≤ (State.birth r.G).coins (4 * (ℓ + 1)) (coinC (4 * (ℓ + 1)) W.n r.G.N.S) + r.events k * fee ℓ W.n r.G.N.S
  | 0, _ => Nat.le_add_right _ _
  | k + 1, hk => by
    have hc : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
    obtain ⟨⟨D', c⟩, hc'⟩ : ∃ c, c = r.cs[k] := ⟨_, rfl⟩
    rw [← hc'] at hc
    have ih := coins_all hW hn hr hl (Nat.le_of_succ_le hk)
    have ok := clock_ok hW hn.quota.1 hr (Nat.le_of_succ_le hk)
    have le := date_le hr hc le_rfl
    have le' : D' ≤ W.es.length := (hr.inside _ (List.mem_of_getElem? hc)).2.trans hr.span.2
    have nx := dated_next hr hc
    have fn := fin_next hr hc
    rw [clock_succ hc, events_succ hc]
    obtain ⟨s, hs⟩ : ∃ s, s = clock (paper (quota W.n r.G.N.S)) r k := ⟨_, rfl⟩
    rw [← hs] at ih ok ⊢
    obtain ⟨C, hC⟩ : ∃ C, C = coinC (4 * (ℓ + 1)) W.n r.G.N.S := ⟨_, rfl⟩
    unfold State.coins at ih ⊢
    have t := ok.tree; have st := ok.start
    cases c with
    | event v =>
      have f : r.fin k = False := prop_fin ⟨fun h => (by cases fn.1 h), fun h => h.elim⟩
      rw [f] at t; simp only [f] at st
      have a := tree_event (ρ := 4 * (ℓ + 1)) (D' := D') (v := v) hW hn ℓ t hl
      have b : ((s.start.map fun U => U.event (paper (quota W.n r.G.N.S)) s.save D' v).toList.map (Part.coin (4 * (ℓ + 1)) (coinC (4 * (ℓ + 1)) W.n r.G.N.S))).sum ≤
          (s.start.toList.map (Part.coin (4 * (ℓ + 1)) (coinC (4 * (ℓ + 1)) W.n r.G.N.S))).sum + (r.G.N.S + coinC (4 * (ℓ + 1)) W.n r.G.N.S + 4 * (ℓ + 1)) := by
        cases hU : s.start with
        | none => exact Nat.zero_le _
        | some U =>
          have F := st U hU
          have := coin_event (ρ := 4 * (ℓ + 1)) (τ := s.save) (D := D') (v := v) (F.fit.fine hW hn F.good) fun hs => (F.fit.young hs).1
          simp only [Option.map_some, Option.toList_some, List.map_singleton, List.sum_singleton]
          unfold coinC; rwa [F.fit.same.1] at this
      rw [← ok.save] at a
      show spent s.old + (s.tree.event _ s.save D' v).sum _ + _ ≤ _ + (r.events k + 1) * _
      have e : (r.events k + 1) * fee ℓ W.n r.G.N.S = r.events k * fee ℓ W.n r.G.N.S + ((ℓ + 1) * (r.G.N.S + coinC (4 * (ℓ + 1)) W.n r.G.N.S + 4 * (ℓ + 1)) + (r.G.N.S + coinC (4 * (ℓ + 1)) W.n r.G.N.S + 4 * (ℓ + 1))) := by unfold fee; ring
      rw [e]
      exact (Nat.add_le_add (Nat.add_le_add_left a _) b).trans (by omega)
    | finish =>
      have f : r.fin k = False := prop_fin ⟨fun h => (by cases fn.1 h), fun h => h.elim⟩
      rw [f] at t; simp only [f] at st
      have a := (t.wait le.2.1 le' le.1 nx).finish_sum (ρ := 4 * (ℓ + 1)) hW hn
      have b : ((s.start.map fun U => U.finish (paper (quota W.n r.G.N.S)) s.save D').toList.map (Part.coin (4 * (ℓ + 1)) (coinC (4 * (ℓ + 1)) W.n r.G.N.S))).sum ≤
          (s.start.toList.map (Part.coin (4 * (ℓ + 1)) (coinC (4 * (ℓ + 1)) W.n r.G.N.S))).sum := by
        cases hU : s.start with
        | none => exact Nat.zero_le _
        | some U =>
          have F := st U hU
          have := coin_finish (ρ := 4 * (ℓ + 1)) (τ := s.save) (D := D') (F.fit.fine hW hn F.good)
          simp only [Option.map_some, Option.toList_some, List.map_singleton, List.sum_singleton]
          unfold coinC; rwa [F.fit.same.1] at this
      rw [← ok.save] at a
      show spent s.old + (s.tree.finish _ s.save D').sum _ + _ ≤ _ + (r.events k + 0) * _
      exact (Nat.add_le_add (Nat.add_le_add_left a _) b).trans ih
    | renew =>
      obtain ⟨g1, g2⟩ := fn.2 rfl
      have g2 : r.date k = D' := g2
      have f : r.fin k = True := prop_fin ⟨fun _ => trivial, fun _ => g1⟩
      rw [f, g2] at t; simp only [f, g2] at st
      have a := tree_renew (c := coinC (4 * (ℓ + 1)) W.n r.G.N.S) t hl
      have b : spent (deads D' s.start.toList) + ((s.start.map (State.restart r.G D')).toList.map (Part.coin (4 * (ℓ + 1)) (coinC (4 * (ℓ + 1)) W.n r.G.N.S))).sum ≤
          (s.start.toList.map (Part.coin (4 * (ℓ + 1)) (coinC (4 * (ℓ + 1)) W.n r.G.N.S))).sum := by
        cases hU : s.start with
        | none => exact le_rfl
        | some U =>
          have F := st U hU
          have sp := spent_le (ρ := 4 * (ℓ + 1)) (c := coinC (4 * (ℓ + 1)) W.n r.G.N.S) F.fit F.good
          simp only [Option.map_some, Option.toList_some, List.map_singleton, List.sum_singleton]
          rw [deads_cons, show deads D' [] = [] from rfl, List.append_nil]
          unfold State.restart
          cases hq : U.sus with
          | none => dsimp only; rw [coin_renew]; simp [spent]
          | some q =>
            rw [hq] at sp
            have P := points_len q
            have o := (F.fit.old q hq).2
            obtain ⟨D₀, Z, x, eG⟩ := F.given
            have e1 : q.G.N = r.G.N := by rw [o.made]; exact F.fit.same.1
            have e2 : q.G.src = r.G.src := by rw [o.made]; show U.G.src = _; rw [eG]
            have e : q.save (4 * (ℓ + 1)) = 4 * (ℓ + 1) + 4 * (ℓ + 1) * (q.G.Z.length + (evs q.cs).length) + r.G.N.g * r.G.src.length + q.G.N.S ^ 2 := by unfold Fix.save; rw [e1, e2]; ring
            have P' : 1 * (q.G.Z.length + (evs q.cs).length) ≤ 4 * (ℓ + 1) * (q.G.Z.length + (evs q.cs).length) := Nat.mul_le_mul_right _ (by omega)
            simp only [Option.isSome_some, if_true]
            dsimp only at sp ⊢
            rw [coin_start]
            omega
      show spent (s.old ++ deads D' (s.tree.parts ++ s.start.toList)) + (s.tree.renew D' r.G).sum _ + ((s.start.map (State.restart r.G D')).toList.map (Part.coin (4 * (ℓ + 1)) (coinC (4 * (ℓ + 1)) W.n r.G.N.S))).sum ≤ _ + r.events k * _
      rw [spent_append, deads_append, spent_append]
      omega

/-- **lem:suspend, for all prefixes**, with the coins of the birth: births, suspensions, finishings and replacements, and `S` for each event in each unit. -/
theorem money_all (hW : W.Ok b) (hn : Nice W.n r.G.N.S) (hr : r.Right W) (hl : r.G.I.e - r.G.I.d < 2 ^ ℓ) (hk : k ≤ r.cs.length) :
    spent ((clock (paper (quota W.n r.G.N.S)) r k).jobs (r.date k)) ≤ (State.birth r.G).coins (4 * (ℓ + 1)) (coinC (4 * (ℓ + 1)) W.n r.G.N.S) + r.events k * fee ℓ W.n r.G.N.S := by
  refine le_trans ?_ (coins_all hW hn hr hl hk)
  have ok := clock_ok hW hn.quota.1 hr hk
  have g := ok.good
  unfold State.jobs State.coins
  rw [spent_append, Nat.add_assoc]
  refine Nat.add_le_add_left ?_ _
  have key : ∀ Us : List Part, (∀ U ∈ Us, Fit (quota W.n r.G.N.S) W r.G (r.saved k) (r.date k) (r.fin k) U ∧ U.Good r.G.N) →
      spent (Us.flatMap fun U => U.jobs (r.date k)) ≤ (Us.map (Part.coin (4 * (ℓ + 1)) (coinC (4 * (ℓ + 1)) W.n r.G.N.S))).sum := by
    intro Us
    induction Us with
    | nil => intro _; exact le_rfl
    | cons U Us ih =>
      intro h
      rw [List.flatMap_cons, spent_append, List.map_cons, List.sum_cons]
      obtain ⟨a, b⟩ := h U List.mem_cons_self
      exact Nat.add_le_add ((Nat.le_add_right _ _).trans (spent_le a b)) (ih fun V hV => h V (List.mem_cons_of_mem _ hV))
  refine (key _ g).trans (le_of_eq ?_)
  unfold State.parts Tree.sum; rw [List.map_append, List.sum_append]

end RangeLIS.Short.Clock
