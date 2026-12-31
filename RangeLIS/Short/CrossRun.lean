import RangeLIS.Short.CrossView

/-!
# Short proof: the time of the commands of a crossing unit

**Paper:** lem:units (d): "together with its events and saves it costs `≲ N S + q g² S x`".

| words | here |
|---|---|
| "`finish` and `renew` come only after an event" | `cmds_few`: at most `5 N` commands |
| a part has at most the events and saves of the unit | `part_run` |
| one command | `act_cost`; all commands: `cross_run` |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Truth Place)
open Pass (Term)

variable {W : Truth} {r : Life} {E : Env} {B Lw : SMaker} {cells : Given → Steps (List Cell)} {h k ω₁ ω₂ K ω ωc K' : ℕ} {c : Cell} {G : Given}

/-! ### Few commands -/

theorem cross_renews_succ {c : ℕ × Cmd} (hc : r.cs[k]? = some c) : r.renews (k + 1) = r.renews k + if c.2.isRenew then 1 else 0 := by
  unfold Life.renews; rw [take_one hc, List.countP_append, List.countP_singleton]
theorem cross_finishes_succ {c : ℕ × Cmd} (hc : r.cs[k]? = some c) : r.finishes (k + 1) = r.finishes k + if c.2.isFinish then 1 else 0 := by
  unfold Life.finishes; rw [take_one hc, List.countP_append, List.countP_singleton]

theorem cross_kinds : ∀ {k : ℕ}, k ≤ r.cs.length → k = r.events k + r.finishes k + r.renews k
  | 0, _ => by simp [Life.events, Life.finishes, Life.renews]
  | k + 1, hk => by
    obtain ⟨⟨D, c⟩, hc⟩ : ∃ c, r.cs[k]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have ih := cross_kinds (k := k) (by omega)
    rw [Life.events_succ hc, cross_renews_succ hc, cross_finishes_succ hc]
    cases c <;> simp only [Cmd.event?, Cmd.isFinish, Cmd.isRenew, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, if_true, if_false] <;> omega

open Classical in
theorem cross_renews (R : r.Right W) : ∀ {k : ℕ}, k ≤ r.cs.length → r.renews k + (if r.fin k then 1 else 0) ≤ r.finishes k
  | 0, _ => by rw [if_neg Life.fin_zero]; simp [Life.renews]
  | k + 1, hk => by
    obtain ⟨⟨D, c⟩, hc⟩ : ∃ c, r.cs[k]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have ih := cross_renews R (k := k) (by omega)
    have fs := Life.fin_succ hc
    rw [cross_renews_succ hc, cross_finishes_succ hc]
    cases c with
    | event v =>
      have n : ¬ r.fin (k + 1) := fun q => by cases fs.1 q
      simp only [n, Cmd.isRenew, Cmd.isFinish, Bool.false_eq_true, if_false]; omega
    | finish =>
      have n : r.fin (k + 1) := fs.2 rfl
      simp only [n, Cmd.isRenew, Cmd.isFinish, Bool.false_eq_true, if_false, if_true]; omega
    | renew =>
      have n : ¬ r.fin (k + 1) := fun q => by cases fs.1 q
      obtain ⟨k1, e⟩ := R.renew k D hc
      have f : r.fin k := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        exact (Life.fin_succ (by simpa using e)).2 rfl
      simp only [f, if_true] at ih
      simp only [n, Cmd.isRenew, Cmd.isFinish, Bool.false_eq_true, if_false, if_true]; omega

theorem cross_finishes (R : r.Right W) {k : ℕ} (hk : k ≤ r.cs.length) : r.finishes k ≤ 2 * r.events k := by
  have key := paid R (f := fun k => match r.cs[k]? with | some (_, .finish) => 1 | _ => 0) (C := 1) (fun k D v e => by simp only [e]; omega) (fun k D e => by simp only [e])
    (fun k D e => by simp only [e]; have := (R.finish k D e).1; omega) k hk
  have e : ∀ {k : ℕ}, k ≤ r.cs.length → r.finishes k = ∑ i ∈ Finset.range k, (match r.cs[i]? with | some (_, .finish) => 1 | _ => 0) := by
    intro k
    induction k with
    | zero => intro _; simp [Life.finishes]
    | succ k ih =>
      intro hk
      obtain ⟨⟨D, c⟩, hc⟩ : ∃ c, r.cs[k]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have fi := cross_finishes_succ hc
      rw [Finset.sum_range_succ, ← ih (by omega), fi, hc]
      cases c <;> rfl
  rw [e hk]
  exact (Nat.le_add_right _ _).trans key

/-- **The commands are paid by the events.** -/
theorem cmds_few (R : r.Right W) {k : ℕ} (hk : k ≤ r.cs.length) : k ≤ 5 * r.events k := by
  classical
  have h1 := cross_kinds hk
  have h2 := cross_renews R hk
  have h3 := cross_finishes R hk
  split_ifs at h2 <;> omega

/-! ### One part -/

theorem cross_thin_ev (F : Ev → Option Ev) (l : List (ℕ × Cmd)) (b : Bool) : (thin F b l).countP (fun c => c.2.event?.isSome) ≤ l.countP fun c => c.2.event?.isSome := by
  have h := (thin_marks (F := F) l b).countP_le (p := fun x => x.2)
  rw [List.countP_map, List.countP_map] at h
  exact h

theorem cross_thin_fin (F : Ev → Option Ev) : ∀ (l : List (ℕ × Cmd)) (b : Bool), (thin F b l).countP (fun c => c.2.isFinish) ≤ l.countP fun c => c.2.isFinish
  | [], _ => le_rfl
  | (D, .event v) :: l, b => by
    have a := cross_thin_fin F l true; have a' := cross_thin_fin F l b
    have e : ∀ v, (Cmd.event v).isFinish = false := fun _ => rfl
    unfold thin
    cases F v <;> simp only [List.countP_cons, e] <;> simpa
  | (D, .finish) :: l, b => by
    have a := cross_thin_fin F l b
    have e : Cmd.finish.isFinish = true := rfl
    unfold thin
    cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, List.countP_cons, e] <;> omega
  | (D, .renew) :: l, b => by
    have a := cross_thin_fin F l false; have a' := cross_thin_fin F l b
    have e : Cmd.renew.isFinish = false := rfl
    unfold thin
    cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, List.countP_cons, e] <;> simpa

/-- **The time of a part**: its events and saves are among those of the unit, and its size is at most `2x`. -/
theorem part_run {A : SMaker} {P : Truth → Life → Prop} {Bd : Life → ℕ} {y : Life → ℕ → ℕ} {Sh : Given → Shape} {M : Truth → Given → ℕ → Mat} {cF cR : Life → ℕ} (hA : SideClaims E ω K A P Bd y (fun _ => 0) Sh M cF cR)
    (S : Sits W E P r G) (hk : k ≤ r.cs.length) {X : ℕ} (hy : y (partLife W r G k) (partCs W r G k).length ≤ X) :
    ∑ i ∈ Finset.range k, chairPrice A W r G i ≤ k + K * runB r k X := by
  rw [chair_bill k hk]
  refine Nat.add_le_add_left ((hA.run W _ (S.life k) (S.cond k hk) _ le_rfl).trans (Nat.mul_le_mul_left _ ?_)) _
  rw [Nat.mul_zero, Nat.add_zero]
  unfold runB
  have eN : (partLife W r G k).G.N = r.G.N := S.fits.nums
  rw [eN]
  have t : (partLife W r G k).cs.take (partLife W r G k).cs.length = partCs W r G k := List.take_length
  have e1 : (partLife W r G k).events (partLife W r G k).cs.length ≤ r.events k := by unfold Life.events; rw [t]; exact cross_thin_ev _ _ _
  have e2 : (partLife W r G k).finishes (partLife W r G k).cs.length ≤ r.finishes k := by unfold Life.finishes; rw [t]; exact cross_thin_fin _ _ _
  exact Nat.add_le_add (Nat.mul_le_mul_right _ e1) (Nat.mul_le_mul e2 (Nat.mul_le_mul_left _ hy))

/-- The size of a leg calculation in the unit. -/
theorem cross_mass (H : Station' W E h ω₁ ω₂ K B Lw r) (hZ : G.Z.length ≤ r.G.Z.length) (hN : G.N = r.G.N) (hk : k ≤ r.cs.length) : mass (partLife W r G k) (partCs W r G k).length ≤ 2 * r.G.x := by
  have U := unit_of H.ok H.size H.unit.1
  have S2 : 0 < r.G.N.S ^ 2 := Nat.pow_pos U.S1
  have ev : (partLife W r G k).events (partCs W r G k).length ≤ r.events k := by
    unfold Life.events
    show (List.take _ (partCs W r G k)).countP _ ≤ _
    rw [List.take_length]; exact cross_thin_ev _ _ _
  have e2 : r.events k ≤ r.G.N.S * r.G.x := by
    rw [H.ok.right.count k]
    obtain ⟨d1, d2, d3⟩ := H.ok.right.dates' hk
    refine (own_mono W _ (d1.trans d2) d3).trans (le_trans ?_ U.few)
    exact Nat.le_mul_of_pos_left _ (Curve.Sample.bins_pos _)
  have e3 : r.G.N.S * r.G.x ≤ r.G.N.S ^ 2 * r.G.x := Nat.mul_le_mul_right _ (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ U.S1)
  unfold mass
  show (G.Z.length + _) / G.N.S ^ 2 ≤ _
  rw [hN]
  refine Nat.div_le_of_le_mul ?_
  have := U.mass
  calc _ ≤ r.G.N.S ^ 2 * r.G.x + r.G.N.S ^ 2 * r.G.x := by omega
    _ = _ := by ring

/-! ### One command of the unit -/

/-- The time that a rectangle needs for the command `i`. -/
def cellPrice (B Lw : SMaker) (W : Truth) (r : Life) (i : ℕ) (c : Cell) : ℕ := match c.layers with
  | none => 1 + chairPrice Lw W r (lowG r.G c.box) i
  | some ls => 2 + (ls.map fun ps => chairPrice B W r (fstG r.G c.box ps) i + chairPrice B W r (sndG r.G c.box ps) i).sum

theorem cell_cost (R : r.Right W) {q : ℕ × Cmd} (hc : r.cs[k]? = some q) (c : Cell) : ((cellAt B Lw W r k c).step r.G.sd r.G.I.g q.1 q.2).cost = cellPrice B Lw W r k c := by
  have e : ∀ (A : SMaker) (G : Given), chairPrice A W r G k = ((chairAt A W r G k).step W.seed r.G.I.g q.1 q.2).cost := fun A G => by unfold chairPrice; rw [hc]
  unfold CellSt.step cellAt cellPrice
  rw [R.seed]
  cases c.layers with
  | none => simp only [cost_bind, cost_tick, cost_pure, e]; omega
  | some ls =>
    simp only [cost_bind, cost_tick, cost_pure, mapS_cost, List.map_map, e]
    have : ((fun x => (LayerSt.step W.seed r.G.I.g q.1 q.2 x).cost) ∘ layerAt' B W r c.box k) = fun ps => ((chairAt B W r (fstG r.G c.box ps) k).step W.seed r.G.I.g q.1 q.2).cost + ((chairAt B W r (sndG r.G c.box ps) k).step W.seed r.G.I.g q.1 q.2).cost :=
      funext fun ps => by simp only [Function.comp, LayerSt.step, layerAt', cost_bind, cost_pure, Nat.add_zero]
    rw [this]; omega

theorem cross_price (R : r.Right W) (hk : k < r.cs.length) : r.gprice (crossOf cells B Lw) k = ((cells r.G).val.map (cellPrice B Lw W r k)).sum + (cells r.G).val.length + 2 := by
  obtain ⟨q, hc⟩ : ∃ q, r.cs[k]? = some q := ⟨_, List.getElem?_eq_getElem hk⟩
  unfold Life.gprice
  rw [hc]
  dsimp only
  have nw : ((crossOf cells B Lw).act (r.gplay (crossOf cells B Lw) k) q.1 q.2).val.2 = [] := rfl
  rw [nw, List.map_nil, List.sum_nil, cross_play R]
  simp only [crossOf, cost_bind, cost_pure, val_bind, mapS_cost, mapS_val, cost_toArrayL, List.length_map, List.map_map]
  have : ((fun x => (CellSt.step r.G.sd r.G.I.g q.1 q.2 x).cost) ∘ cellAt B Lw W r k) = cellPrice B Lw W r k := funext fun c => cell_cost R hc c
  rw [this]; omega

theorem cross_swap {α : Type} (f : ℕ → α → ℕ) (k : ℕ) : ∀ l : List α, ∑ i ∈ Finset.range k, (l.map (f i)).sum = (l.map fun a => ∑ i ∈ Finset.range k, f i a).sum
  | [] => by simp
  | a :: l => by simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, cross_swap f k l]

/-- All commands of a rectangle. -/
theorem cell_run (H : Station' W E h ω₁ ω₂ K B Lw r) (hc : c.Ok W r ωc) (hk : k ≤ r.cs.length) : ∑ i ∈ Finset.range k, cellPrice B Lw W r i c ≤ (2 * k + 4 * K * runB r k r.G.x) * (ωc + 1) := by
  have hb := hc.inBox
  have ho := H.one
  have two : runB r k (2 * r.G.x) ≤ 2 * runB r k r.G.x := by
    unfold runB
    have : r.finishes k * (r.G.N.g ^ 2 * r.G.N.S * (2 * r.G.x)) = 2 * (r.finishes k * (r.G.N.g ^ 2 * r.G.N.S * r.G.x)) := by ring
    omega
  cases l : c.layers with
  | none =>
    have g := part_run H.lows (sits_low H hb (hc.low l).2) hk (X := r.G.x) le_rfl
    have e : ∑ i ∈ Finset.range k, cellPrice B Lw W r i c = k + ∑ i ∈ Finset.range k, chairPrice Lw W r (lowG r.G c.box) i := by
      unfold cellPrice; simp only [l]; rw [Finset.sum_add_distrib]; simp
    rw [e]
    have g' : ∑ i ∈ Finset.range k, chairPrice Lw W r (lowG r.G c.box) i ≤ k + K * runB r k r.G.x := g
    have : K * runB r k r.G.x ≤ 4 * K * runB r k r.G.x := by rw [Nat.mul_assoc]; omega
    calc _ ≤ 2 * k + 4 * K * runB r k r.G.x := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  | some ls =>
    have e : ∑ i ∈ Finset.range k, cellPrice B Lw W r i c = 2 * k + (ls.map fun ps => ∑ i ∈ Finset.range k, (chairPrice B W r (fstG r.G c.box ps) i + chairPrice B W r (sndG r.G c.box ps) i)).sum := by
      unfold cellPrice; simp only [l]; rw [Finset.sum_add_distrib, cross_swap (fun i ps => chairPrice B W r (fstG r.G c.box ps) i + chairPrice B W r (sndG r.G c.box ps) i)]
      simp [mul_comm]
    rw [e]
    have one : ∀ x ∈ ls.map fun ps => ∑ i ∈ Finset.range k, (chairPrice B W r (fstG r.G c.box ps) i + chairPrice B W r (sndG r.G c.box ps) i), x ≤ 2 * k + 4 * K * runB r k r.G.x := fun x hx => by
      obtain ⟨ps, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨p1, p2, p3, p4⟩ := hc.pivots ls l ps hp
      have z1 : (fstG r.G c.box ps).Z.length ≤ r.G.Z.length := by
        show ((lowG r.G c.box).Z.map _).reverse.length ≤ _
        rw [List.length_reverse, List.length_map]; exact low_len H hb
      have g1 := part_run H.legs (sits_fst H hb p1 p2 p3 p4) hk (X := 2 * r.G.x) (cross_mass H z1 rfl hk)
      have g2 := part_run H.legs (sits_snd H hb p1 p2 p3 p4) hk (X := 2 * r.G.x) (cross_mass H (low_len H hb) rfl hk)
      have t := Nat.mul_le_mul_left K two
      have t2 : K * (2 * runB r k r.G.x) = 2 * (K * runB r k r.G.x) := by ring
      have t3 : 4 * K * runB r k r.G.x = 4 * (K * runB r k r.G.x) := by ring
      rw [Finset.sum_add_distrib]
      omega
    have s := List.sum_le_card_nsmul _ _ one
    rw [List.length_map, smul_eq_mul] at s
    have s2 := s.trans (Nat.mul_le_mul_right _ (hc.many ls l).2)
    calc _ ≤ (2 * k + 4 * K * runB r k r.G.x) + ωc * (2 * k + 4 * K * runB r k r.G.x) := Nat.add_le_add (Nat.le_add_right _ _) s2
      _ = _ := by ring

/-- **All commands of a crossing unit.** -/
theorem cross_run (H : Station' W E h ω₁ ω₂ K B Lw r) (F : CrossFound cells W r ωc) (hk : k ≤ r.cs.length) : ∑ i ∈ Finset.range k, r.gprice (crossOf cells B Lw) i ≤ 30 * K * (ωc + 1) ^ 2 * runB r k r.G.x := by
  have R := H.ok.right
  have K1 := H.one.2.2
  have e : ∑ i ∈ Finset.range k, r.gprice (crossOf cells B Lw) i = ((cells r.G).val.map fun c => ∑ i ∈ Finset.range k, cellPrice B Lw W r i c).sum + k * ((cells r.G).val.length + 2) := by
    rw [← cross_swap, ← smul_eq_mul, ← Finset.card_range k, ← Finset.sum_const, Finset.card_range, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [cross_price R (by have := Finset.mem_range.1 hi; omega)]; rfl
  rw [e]
  have s := List.sum_le_card_nsmul ((cells r.G).val.map fun c => ∑ i ∈ Finset.range k, cellPrice B Lw W r i c) ((2 * k + 4 * K * runB r k r.G.x) * (ωc + 1)) fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    exact cell_run H (F.ok c hc) hk
  rw [List.length_map, smul_eq_mul] at s
  have kb : k ≤ 5 * (K * runB r k r.G.x) := by
    refine (cmds_few R hk).trans (Nat.mul_le_mul_left _ ?_)
    unfold runB
    have S1 := (unit_of H.ok H.size H.unit.1).S1
    calc r.events k = 1 * (r.events k * 1) := by ring
      _ ≤ K * (r.events k * r.G.N.S) := Nat.mul_le_mul K1 (Nat.mul_le_mul_left _ S1)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  set Y := K * runB r k r.G.x with hY
  have e4 : 4 * K * runB r k r.G.x = 4 * Y := by rw [hY]; ring
  rw [e4] at s
  calc _ ≤ ωc * ((2 * k + 4 * Y) * (ωc + 1)) + k * (ωc + 2) := Nat.add_le_add (s.trans (Nat.mul_le_mul_right _ F.len)) (Nat.mul_le_mul_left _ (by have := F.len; omega))
    _ ≤ (ωc + 1) * ((14 * Y) * (ωc + 1)) + (5 * Y) * (2 * (ωc + 1) * (ωc + 1)) := by
        gcongr
        · omega
        · omega
        · nlinarith
    _ = 24 * (Y * (ωc + 1) ^ 2) := by ring
    _ ≤ 30 * (Y * (ωc + 1) ^ 2) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [hY]; ring

end RangeLIS.Short
