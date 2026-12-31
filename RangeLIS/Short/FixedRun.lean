import RangeLIS.Short.FixedScreen

/-!
# lem:fixed, part 18: many points, the price of the events

**Paper:** `lem:fixed`, "Many points": "An event goes to its group only, for the time of the structure of this group."

**`many_run`**: until the comparison is asked, the body `many` takes `≤ (2 K + 8) k S` steps for `k` events.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.PaperText.Below (Ev)

variable {leg l : Bool} {W : Truth} {E : Env} {h : ℕ} {r : Life} {C : CalcData} {Zs : List (List PaperText.Below.Pt)} {k f ω K : ℕ} {T G A : SMaker}

theorem once_count (o : Once r) : ∀ k ≤ r.cs.length, k = r.events k + r.finishes k
  | 0, _ => by simp [Life.events, Life.finishes]
  | k + 1, hk => by
    have ih := once_count o k (by omega)
    have e : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
    have x := o r.cs[k] (List.getElem_mem _)
    generalize r.cs[k] = c at e x
    obtain ⟨D, c⟩ := c
    have a := Life.events_succ e
    have b := finishes_succ e
    cases c with
    | event v => simp only [Cmd.isFinish, Cmd.event?, Option.isSome, if_true, if_false, Bool.false_eq_true, reduceIte] at a b; omega
    | finish => simp only [Cmd.isFinish, Cmd.event?, Option.isSome, if_true, if_false, Bool.false_eq_true, reduceIte] at a b; omega
    | renew => exact absurd rfl x

/-- **The bill of one part**, before the comparison is asked. -/
theorem part_run (H : Setup leg W E h r C Zs) (hk : k ≤ r.cs.length) (nf : ¬ r.fin k) (hA : FC E ω K l A (Lv h l)) (hl : l = true → leg = true) (hf : f < C.t) :
    ∑ i ∈ Finset.range k, chairPrice A W r (partG W r C l f) i ≤ k + K * (((C.slab r.G.I (f + 1)).own W r.G.I.D₀ (r.date k)).length * r.G.N.S) := by
  have S := grp_sits H hl hf
  have F := grp_fits H hl hf
  have ok := S.life k
  have lv := S.cond k hk
  have R := ok.right
  have nf' : ¬ (partLife W r (partG W r C l f) k).fin (partCs W r (partG W r C l f) k).length := fun q => by
    obtain ⟨D, e⟩ := q
    refine nf ((child_dates H.ok.right F k hk).2.2.2.1 ⟨D, ?_⟩).1
    have e : ((partCs W r (partG W r C l f) k).take (partCs W r (partG W r C l f) k).length).getLast? = some (D, .finish) := e
    rwa [List.take_length] at e
  have q := hA.run W _ ok lv (partCs W r (partG W r C l f) k).length le_rfl
  have z := (finishes_le R lv.1 _ le_rfl).2 nf'
  have e := part_events H hl hf hk
  have s : (partLife W r (partG W r C l f) k).G.N.S = r.G.N.S := by show (partG W r C l f).N.S = _; rw [partG_eq]
  have z : (partLife W r (partG W r C l f) k).finishes (partCs W r (partG W r C l f) k).length = 0 := z
  unfold runB at q
  rw [z, s] at q
  simp only [Nat.zero_mul, Nat.add_zero] at q
  rw [chair_bill k hk]
  exact Nat.add_le_add_left (q.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ e))) _

/-- The price of one event. -/
theorem many_price (V : Solvers) (H : Setup leg W E h r C Zs) (hc : (cutT r.G.N.g r.G.I r.G.Z leg r.G.src (r₀Of leg r.G) (r₁Of leg r.G)).val = (C, Zs)) (hk : k < r.cs.length) :
    bprice leg (many V leg T G) W r k ≤ ∑ f ∈ Finset.range C.t, (chairPrice T W r (partG W r C false f) k + if leg then chairPrice G W r (partG W r C true f) k else 1) + (C.t + 2) := by
  have R := H.ok.right
  have e : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem hk
  generalize r.cs[k] = c at e
  obtain ⟨D, c⟩ := c
  have nf := fin_last R H.lv.1 e
  have st := many_state (V := V) (T := T) (G := G) H hc k hk.le nf
  cases c with
  | event v =>
    rw [bprice_event R e, st]
    have sd : r.G.sd = W.seed := R.seed
    simp only [many, cost_bind, val_bind, cost_pure, val_toArrayL, cost_toArrayL, List.toList_toArray, steps_cost, steps_val, List.length_map, List.length_range, List.map_map, Nat.add_zero]
    have p : ((List.range C.t).map ((fun x => (Grp.step (baseOf leg W r.G) D (.event v) x).cost) ∘ grpAt T G leg W r C k)).sum = ∑ f ∈ Finset.range C.t, (chairPrice T W r (partG W r C false f) k + if leg then chairPrice G W r (partG W r C true f) k else 1) := by
      rw [show ∀ (t : ℕ) (F : ℕ → ℕ), ((List.range t).map F).sum = ∑ f ∈ Finset.range t, F f from fun t F => by
        induction t with
        | zero => rfl
        | succ t ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp]
      exact Finset.sum_congr rfl fun f _ => (grp_step sd e f).2
    rw [p]; omega
  | finish => unfold bprice; rw [e]; exact Nat.zero_le _
  | renew => unfold bprice; rw [e]; exact Nat.zero_le _

theorem many_run (V : Solvers) (H : Setup leg W E h r C Zs) (hc : (cutT r.G.N.g r.G.I r.G.Z leg r.G.src (r₀Of leg r.G) (r₁Of leg r.G)).val = (C, Zs))
    (hT : FC E ω K false T (Lv h false)) (hG : FC E ω K true G (Lv h true)) (hg : r.G.N.g ≤ r.G.N.S) :
    ∀ k ≤ r.cs.length, ∑ i ∈ Finset.range k, bprice leg (many V leg T G) W r i ≤ (2 * K + 8) * (r.events k * r.G.N.S) := by
  have R := H.ok.right
  have main : ∀ k ≤ r.cs.length, ¬ r.fin k → ∑ i ∈ Finset.range k, bprice leg (many V leg T G) W r i ≤ (2 * K + 8) * (r.events k * r.G.N.S) := fun k hk nf => by
    obtain ⟨S, hS⟩ : ∃ S, S = r.G.N.S := ⟨_, rfl⟩
    have tS : C.t ≤ S := by rw [hS]; exact H.cut.few.trans hg
    have g16 := H.g16
    have ke : k = r.events k := by have := once_count H.lv.1 k hk; have := (finishes_le R H.lv.1 k hk).2 nf; omega
    have a : ∑ i ∈ Finset.range k, bprice leg (many V leg T G) W r i ≤ ∑ i ∈ Finset.range k, (∑ f ∈ Finset.range C.t, (chairPrice T W r (partG W r C false f) i + if leg then chairPrice G W r (partG W r C true f) i else 1) + (C.t + 2)) :=
      Finset.sum_le_sum fun i hi => many_price V H hc (by have := Finset.mem_range.1 hi; omega)
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_range, smul_eq_mul] at a
    have b : ∀ f ∈ Finset.range C.t, ∑ i ∈ Finset.range k, (chairPrice T W r (partG W r C false f) i + if leg then chairPrice G W r (partG W r C true f) i else 1) ≤ 2 * k + 2 * K * S * ((C.slab r.G.I (f + 1)).own W r.G.I.D₀ (r.date k)).length := fun f hf => by
      have hf := Finset.mem_range.1 hf
      have x := part_run H hk nf hT (fun q => by cases q) hf
      rw [Finset.sum_add_distrib]
      have y : ∑ i ∈ Finset.range k, (if leg then chairPrice G W r (partG W r C true f) i else 1) ≤ k + K * (((C.slab r.G.I (f + 1)).own W r.G.I.D₀ (r.date k)).length * r.G.N.S) := by
        cases leg with
        | true => exact part_run H hk nf hG (fun _ => rfl) hf
        | false => simp
      calc _ ≤ _ := Nat.add_le_add x y
        _ = _ := by rw [hS]; ring
    have c := a.trans (Nat.add_le_add_right (Finset.sum_le_sum b) _)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum] at c
    have d := Nat.mul_le_mul_left (2 * K * S) (events_le H hk)
    rw [← ke] at d ⊢
    rw [← hS]
    have S1 : 1 ≤ S := by omega
    calc _ ≤ C.t * (2 * k) + 2 * K * S * k + k * (C.t + 2) := c.trans (by omega)
      _ ≤ S * (2 * k) + 2 * K * S * k + k * (3 * S) := by
          have x1 := Nat.mul_le_mul_right (2 * k) tS
          have x2 := Nat.mul_le_mul_left k (show C.t + 2 ≤ 3 * S by omega)
          omega
      _ ≤ _ := by nlinarith [Nat.zero_le (k * S)]
  intro k hk
  by_cases nf : r.fin k
  · obtain ⟨j, D, q⟩ := fin_cmd nf
    obtain ⟨rfl, e⟩ := q hk
    rw [Finset.sum_range_succ]
    have z : bprice leg (many V leg T G) W r j = 0 := by unfold bprice; rw [e]
    have m := main j (by omega) (fin_last R H.lv.1 e)
    rw [z, Life.events_succ e]
    exact m.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  · exact main k hk nf

end RangeLIS.Short.Fixed
