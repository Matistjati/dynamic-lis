import RangeLIS.Short.UnitClaims
import RangeLIS.Short.CellsCost

/-!
# Short proof, units, part 21: prices of the programs of one unit

`stepC A κ G cs c`: the price of the command `c` after the commands `cs`, with the weights of the new terms.  **`run_snoc`**: `Makers.run`, the price that `group_times` adds up, is the sum of these.  **`suspend_cost`**: *Suspend* costs the birth of the structure, the events it is told, and `≲ 1 + m_τ₀ + age` steps.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock.Pay

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)
open RangeLIS.Curve (revT revT_spec)
open Fixed (nowT now_spec)
open DynLIS.CubeOuter (lg)

variable {b u t τ D ω K Λ : ℕ} {W : Truth} {G : Given} {A : Makers} {P : Part} {fin : Prop} {κ : Kind} {cs : List (ℕ × Cmd)} {c : ℕ × Cmd}

/-- One for a name without a term. -/
def wt (o : Option TermView) : ℕ := match o with
  | some σ => σ.size + σ.points
  | none => 1

theorem weight_eq (V : GView) (j : ℕ) : Life.weight V j = wt (V.term j).val := by unfold Life.weight wt; cases (V.term j).val <;> rfl

theorem still_wt {V V₀ : GView} (h : OrStill V V₀) (i : ℕ) : wt (V.term i).val = wt (V₀.term i).val := by
  rcases h with rfl | rfl
  · rfl
  · show wt ((V₀.term i).val.map TermView.still) = _
    cases (V₀.term i).val <;> rfl

/-- The price of one command. -/
def stepC (A : Makers) (κ : Kind) (G : Given) (cs : List (ℕ × Cmd)) (c : ℕ × Cmd) : ℕ :=
  ((A.maker κ).act (run (A.maker κ) G cs) c.1 c.2).cost + (((A.maker κ).act (run (A.maker κ) G cs) c.1 c.2).val.2.map fun j => wt (((A.maker κ).view (run (A.maker κ) G (cs ++ [c]))).term j).val).sum

def runA (A : Makers) (κ : Kind) (G : Given) (cs : List (ℕ × Cmd)) : ℕ := A.run ⟨κ, ⟨G, cs, 0⟩⟩

theorem gprice_now (M : GMaker) (G : Given) (cs : List (ℕ × Cmd)) (now now' i : ℕ) (hi : i < cs.length) : (⟨G, cs, now⟩ : Life).gprice M i = (⟨G, cs, now'⟩ : Life).gprice M i := by
  have := gprice_append (A := M) G now' now cs [] hi
  rwa [List.append_nil] at this

theorem last_price (M : GMaker) (G : Given) (cs : List (ℕ × Cmd)) (c : ℕ × Cmd) (now : ℕ) : (⟨G, cs ++ [c], now⟩ : Life).gprice M cs.length =
    (M.act (run M G cs) c.1 c.2).cost + ((M.act (run M G cs) c.1 c.2).val.2.map fun j => wt ((M.view (run M G (cs ++ [c]))).term j).val).sum := by
  have xs : (⟨G, cs ++ [c], now⟩ : Life).gplay M cs.length = run M G cs := by rw [← run_play M G now cs]; exact gplay_append M G now now cs [c] _ le_rfl
  have ys : (⟨G, cs ++ [c], now⟩ : Life).gplay M (cs.length + 1) = run M G (cs ++ [c]) := by rw [← run_play M G now (cs ++ [c]), List.length_append]; rfl
  unfold Life.gprice
  rw [xs, ys]
  show (match (cs ++ [c])[cs.length]? with | some c => _ | none => _) = _
  simp only [List.getElem?_concat_length]
  congr 2

theorem plain_price (B : SMaker) (r : Life) (i : ℕ) : r.gprice (plainG B) i = r.sprice B i := by
  unfold Life.gprice Life.sprice
  rw [plain_play]
  cases r.cs[i]? with
  | none => rfl
  | some c => show (B.act (r.splay B i) c.1 c.2).cost + 0 + 0 = _; rfl

theorem sole_price (B : SMaker) (r : Life) (i : ℕ) (hi : i < r.cs.length) : r.gprice (soleG B) i = r.sprice B i := by
  unfold Life.gprice Life.sprice
  rw [sole_play B r i hi.le]
  cases r.cs[i]? with
  | none => rfl
  | some c => show (B.act (r.splay B i) c.1 c.2).cost + 0 + 0 = _; rfl

/-- `Makers.run` in the words of the makers. -/
theorem run_maker (J : Job) : A.run J = ∑ i ∈ Finset.range J.len, J.life.gprice (A.maker J.kind) i := by
  unfold Makers.run
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  obtain ⟨κ, l⟩ := J
  cases κ with
  | leaf => rfl
  | cross => rfl
  | leg => exact (plain_price A.leg l i).symm
  | bottom => exact (plain_price A.bottom l i).symm
  | fixLeg => exact (plain_price A.fixLeg l i).symm
  | fixTrans => exact (sole_price A.fixTrans l i hi).symm

theorem run_now (κ : Kind) (G : Given) (cs : List (ℕ × Cmd)) (now : ℕ) : A.run ⟨κ, ⟨G, cs, now⟩⟩ = runA A κ G cs := by
  unfold runA; rw [run_maker, run_maker]
  exact Finset.sum_congr rfl fun i hi => gprice_now _ G cs now 0 i (Finset.mem_range.1 hi)

theorem run_nil : runA A κ G [] = 0 := by unfold runA; rw [run_maker]; rfl

/-- **One command more.** -/
theorem run_snoc : runA A κ G (cs ++ [c]) = runA A κ G cs + stepC A κ G cs c := by
  unfold runA; rw [run_maker, run_maker]
  show ∑ i ∈ Finset.range (cs ++ [c]).length, _ = ∑ i ∈ Finset.range cs.length, _ + _
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ, last_price]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i hi => gprice_append G 0 0 cs [c] (Finset.mem_range.1 hi))

/-- A structure is told events. -/
theorem tell_cost (κ : Kind) : ∀ (l : List (ℕ × Ev)) (cs : List (ℕ × Cmd)), (UPart.tellT (A.maker κ) (run (A.maker κ) G cs) l).cost + runA A κ G cs ≤ l.length + 1 + runA A κ G (cs ++ told l)
  | [], cs => by
    show 1 + 0 + _ ≤ 0 + 1 + runA A κ G (cs ++ []); rw [List.append_nil]
  | v :: l, cs => by
    have ih := tell_cost κ l (cs ++ [(v.1, .event v.2)])
    have e : cs ++ [(v.1, Cmd.event v.2)] ++ told l = cs ++ told (v :: l) := by rw [List.append_assoc]; rfl
    rw [e, run_snoc, run_push] at ih
    unfold UPart.tellT
    rw [cost_bind, cost_bind, List.length_cons]
    unfold stepC at ih
    show 1 + (((A.maker κ).act (run (A.maker κ) G cs) v.1 (.event v.2)).cost + (UPart.tellT (A.maker κ) ((A.maker κ).act (run (A.maker κ) G cs) v.1 (.event v.2)).val.1 l).cost) + _ ≤ _
    dsimp only at ih
    omega

/-! ### Births -/

/-- `Λ`: the price of sorting, for each element. -/
def Sorts (W : Truth) (Λ : ℕ) : Prop := ∀ N ≤ W.n + W.es.length, 12 * lg N + 30 ≤ Λ

/-- The birth of the programs of a unit. -/
theorem maker_birth (hΛ : Sorts W Λ) (hZ : G.Z.length ≤ W.n) (hB : A.birth (κ, G) ≤ K * birthB (κ, G)) : ((A.maker κ).birth G).cost ≤ (K + Λ) * birthB (κ, G) := by
  have le : K * birthB (κ, G) ≤ (K + Λ) * birthB (κ, G) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  cases κ with
  | leaf => exact (Nat.le_add_right _ _).trans (hB.trans le)
  | cross => exact (Nat.le_add_right _ _).trans (hB.trans le)
  | leg => exact hB.trans le
  | bottom => exact hB.trans le
  | fixLeg => exact hB.trans le
  | fixTrans =>
    have c := rowsT_cost (soleBox G).X₁ (ps := G.Z) (N := G.Z.length) le_rfl
    have l := hΛ G.Z.length (by omega)
    have e : ((A.maker .fixTrans).birth G).cost = (A.fixTrans.birth G).cost + ((rowsT (soleBox G).X₁ G.Z).cost + (G.Z.length + 1 + 0)) := rfl
    have hB' : (A.fixTrans.birth G).cost ≤ K * (1 + G.Z.length) := hB
    show _ ≤ (K + Λ) * (1 + G.Z.length)
    rw [e, Nat.add_mul]
    generalize lg G.Z.length = a at c l
    have m1 : (12 * a + 30) * (1 + G.Z.length) ≤ Λ * (1 + G.Z.length) := Nat.mul_le_mul_right _ l
    have m2 : (12 * a + 30) * (1 + G.Z.length) = 3 * (4 * a * G.Z.length) + 30 * G.Z.length + (12 * a + 30) := by ring
    omega

/-- Points go away one by one. -/
theorem pop_back (hW : W.Ok b) (J : Place) {u v : ℕ} (h : u ≤ v) : (J.pop W u).card ≤ (J.pop W v).card + (J.own W u v).length := by
  induction v, h using Nat.le_induction with
  | base => omega
  | succ v h ih =>
    rw [Place.own_split h (Nat.le_succ v), List.length_append]
    rcases Curve.Ind.Tall.pop_step hW J v with ⟨s, q⟩ | ⟨x, s, q⟩
    · rw [q]; omega
    · rw [s, List.length_singleton]
      split_ifs at q
      · rw [q.2, Finset.card_insert_of_notMem q.1]; omega
      · rw [q.2]
        have := Finset.pred_card_le_card_erase (s := J.pop W v) (a := x.c); omega

theorem birthB_one (a : Kind × Given) : 1 + a.2.Z.length ≤ birthB a := by
  obtain ⟨κ, G⟩ := a; cases κ <;> unfold birthB <;> dsimp only <;> omega

/-- The present points from a list and its events. -/
theorem now_cost (hΛ : Sorts W Λ) {Z : List PaperText.Below.Pt} {log : List Ev} (h1 : Z.length ≤ W.n) (h2 : log.length ≤ W.es.length) : (nowT Z log).cost ≤ Λ * (log.length + Z.length + 1) := by
  obtain ⟨-, -, -, c⟩ := now_spec Z log
  refine (c _ le_rfl).trans (Nat.mul_le_mul_right _ ?_)
  have := hΛ (log.length + Z.length) (by omega); omega

theorem own_es (J : Place) (u D : ℕ) : (J.own W u D).length ≤ W.es.length := by
  unfold Place.own
  refine (List.length_filter_le _ _).trans ?_
  unfold PaperText.Below.evsAt
  split_ifs <;> simp only [List.length_map, List.length_drop, List.length_take] <;> omega

/-- **Suspend.** -/
theorem suspend_cost (hW : W.Ok b) (hΛ : Sorts W Λ) (hs : P.sus = none) (h : (⟨P.G, P.cs, D⟩ : Life).Right W) (h1 : P.G.I.D₀ ≤ τ) (h2 : τ ≤ D) (hB : ∀ f, (P.suspend τ D).sus = some f → A.birth (UPart.fixOf P.kind, f.G) ≤ K * birthB (UPart.fixOf P.kind, f.G)) :
    ∀ f, (P.suspend τ D).sus = some f → ((upOf A P τ).suspendT τ).cost ≤ runA A (UPart.fixOf P.kind) f.G f.cs + (3 * Λ + K + 6) * birthB (UPart.fixOf P.kind, f.G) + (2 * Λ + 2) * (evs P.cs).length := by
  intro f hf
  have hB := hB f hf
  obtain ⟨c1, c2⟩ := cut_events (P := P) h h1 h2
  have ev : (evs P.cs).length = (P.G.I.own W P.G.I.D₀ τ).length + (P.G.I.own W τ D).length := by
    rw [Right.evs h]; show (P.G.I.dated W P.G.I.D₀ D).length = _
    rw [Place.dated_len (h1.trans h2), Place.own_split h1 h2, List.length_append]
  obtain ⟨Z', hZ'⟩ : ∃ Z', Z' = after P.G.Z ((evs P.cs).filter fun v => decide (v.1 ≤ τ)) := ⟨_, rfl⟩
  have hZ : (nowT P.G.Z (((evs P.cs).filter fun v => decide (v.1 ≤ τ)).reverse.map Prod.snd)).val = Z' := by
    rw [hZ', c1, List.map_reverse, dated_snd _ h1, h.list, Fixed.now_own hW h1, after_dated hW h1]
  have hp : Z' = ptsOf W P.G.I τ := by rw [hZ', c1, h.list, after_dated hW h1]
  have ef : f = ⟨D, { P.G with I := { P.G.I with D₀ := τ }, Z := Z' }, told ((evs P.cs).filter fun v => decide (τ < v.1))⟩ := by rw [hZ']; exact (Option.some.inj hf).symm
  have few : ∀ t, (ptsOf W P.G.I t).length ≤ W.n := fun t => by have := pts_few (J := P.G.I) (D := t) hW h.place.labels.2.1; have lab := h.place.labels; dsimp only at lab; omega
  have back : P.G.Z.length ≤ Z'.length + (P.G.I.own W P.G.I.D₀ τ).length := by rw [show P.G.Z = _ from h.list, hp, pts_len, pts_len]; exact pop_back hW _ h1
  have lo : ((evs P.cs).filter fun v => decide (v.1 ≤ τ)).length = (P.G.I.own W P.G.I.D₀ τ).length := by rw [c1, Place.dated_len h1]
  have ln : ((evs P.cs).filter fun v => decide (τ < v.1)).length = (P.G.I.own W τ D).length := by rw [c2, Place.dated_len h2]
  have cn := now_cost (Z := P.G.Z) (log := ((evs P.cs).filter fun v => decide (v.1 ≤ τ)).reverse.map Prod.snd) hΛ (by rw [show P.G.Z = _ from h.list]; exact few _) (by rw [List.length_map, List.length_reverse, lo]; exact own_es _ _ _)
  rw [List.length_map, List.length_reverse, lo] at cn
  have G' : f.G = { P.G with I := { P.G.I with D₀ := τ }, Z := Z' } := by rw [ef]
  have cb := maker_birth (A := A) (κ := UPart.fixOf P.kind) (G := f.G) hΛ (by rw [G']; show Z'.length ≤ _; rw [hp]; exact few _) hB
  have ct := tell_cost (A := A) (G := f.G) (UPart.fixOf P.kind) ((evs P.cs).filter fun v => decide (τ < v.1)) []
  rw [run_nil, List.nil_append, ln] at ct
  have b1 := birthB_one (UPart.fixOf P.kind, f.G)
  have zf : f.G.Z.length = Z'.length := by rw [G']
  dsimp only at b1
  rw [zf] at b1
  have fc : f.cs = told ((evs P.cs).filter fun v => decide (τ < v.1)) := by rw [ef]
  rw [← fc] at ct
  have ec : ((upOf A P τ).suspendT τ).cost = ((P.G.I.own W P.G.I.D₀ τ).length + 1) + ((nowT P.G.Z (((evs P.cs).filter fun v => decide (v.1 ≤ τ)).reverse.map Prod.snd)).cost +
      (((A.maker (UPart.fixOf P.kind)).birth f.G).cost + (((P.G.I.own W τ D).length + 1) + ((UPart.tellT (A.maker (UPart.fixOf P.kind)) (run (A.maker (UPart.fixOf P.kind)) f.G []) ((evs P.cs).filter fun v => decide (τ < v.1))).cost + 0)))) := by
    rw [upOf_none hs]
    unfold UPart.suspendT
    simp only [cost_bind, cost_mapL, cost_pure, val_mapL, hZ, (revT_spec _ _).1, (revT_spec _ _).2, List.length_reverse, lo, ln, List.reverse_reverse, List.append_nil, G']
    rfl
  rw [ec, ev]
  generalize (P.G.I.own W P.G.I.D₀ τ).length = o at *
  generalize (P.G.I.own W τ D).length = w at *
  generalize birthB (UPart.fixOf P.kind, f.G) = B at *
  generalize P.G.Z.length = z at *
  have m1 : Λ * (o + z + 1) ≤ Λ * (2 * o + B) := Nat.mul_le_mul_left _ (by omega)
  have m2 : (3 * Λ + K + 6) * B + (2 * Λ + 2) * (o + w) = Λ * (2 * o + B) + (K + Λ) * B + Λ * B + 6 * B + 2 * Λ * w + 2 * o + 2 * w := by ring
  rw [Nat.add_assoc (runA _ _ _ _), m2]
  have : 0 ≤ Λ * B := Nat.zero_le _
  have : 0 ≤ 2 * Λ * w := Nat.zero_le _
  omega

end RangeLIS.Short.Clock.Pay
