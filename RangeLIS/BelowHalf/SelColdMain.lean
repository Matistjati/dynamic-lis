module

public import RangeLIS.BelowHalf.SelCold
public import RangeLIS.BelowHalf.StoreFind

/-!
# Part 4, the shared cold selector: the initial functions of one name, II: `coldGood`

* `gap_of`, `gap_low`: for one row `least` gives `h(z) - b(z)`; for an interval of rows the least of these, by `cold_exchange` of `MeetCold.lean`.
* `wit_does`: `wit` gives the first minimizer of a row; these never decrease (`wit_up`).
* **`coldGood`**: the contract, with all readers of the four stores.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Sel

open Steps Ord
open DynLIS.CubeOuter (lg)
open DynLIS.CubeBlock.K3 (first last first_iff last_iff first_range last_range first_cost_le last_cost_le Cheap)

variable {B : Frame} {S : Src} {T : Tree} {F M : PMat} {lo ad : ℤ → ℤ} {n κ κ' : ℕ} {i c x : ℤ} {s : Seed}

namespace Seed.Setting

variable (H : s.Setting B S T F M lo ad n κ κ' i c)
include H

/-- The maximum over one row is its only offer. -/
theorem best_one {z : ℤ} (h1 : s.lo ≤ z) (h2 : z ≤ s.hi) (h3 : ad z ≤ x) (h4 : x ≤ B.x1) : (T.best S B i x z z).val.getD 0 - c = wt F i c z + M.val z x := by
  obtain ⟨-, w, hw, e⟩ := H.best_does' h1 le_rfl h2 h3 h4
  obtain ⟨-, w1, w2⟩ := (H.within_ok h4).1 hw.1
  obtain rfl : w = z := le_antisymm w2 w1
  rw [← e]; simp only [within, PMat.only, offer, wt]; omega

/-- **One row**: `least z z` is `G - M(z, ·) - b(z)` at every minimizer, and its place is one of them. -/
theorem gap_of {z : ℤ} (h1 : s.lo ≤ z) (h2 : z ≤ s.hi) : Meet.Sits (s.shape B ad) M.val (fun x => (s.ext S B T x).val.1) z (s.least S B T z z).val.2 ∧
    ∀ x, Meet.Sits (s.shape B ad) M.val (fun x => (s.ext S B T x).val.1) z x → (s.least S B T z z).val.1 = (s.ext S B T x).val.1 - M.val z x - wt F i c z := by
  obtain ⟨-, ⟨p1, p2⟩, e, low⟩ := H.least_does h1 le_rfl h2
  rw [H.best_one h1 h2 p1 p2] at e
  have st : Meet.Sits (s.shape B ad) M.val (fun x => (s.ext S B T x).val.1) z (s.least S B T z z).val.2 := by
    refine ⟨H.col h1 h2 p1 p2, fun y hy => ?_⟩
    have y2 : y ≤ B.x1 := Int.lt_add_one_iff.1 hy.2.2
    have := low y hy.2.1 y2
    rw [H.best_one h1 h2 hy.2.1 y2] at this
    beta_reduce; omega
  refine ⟨st, fun x hx => ?_⟩
  have a := st.2 x hx.1
  have b := hx.2 _ st.1
  beta_reduce at a b; omega

/-- **An interval of rows.** -/
theorem gap_low {l h : ℤ} (hl : s.lo ≤ l) (hlh : l ≤ h) (hh : h ≤ s.hi) :
    Store.IsLow (fun z => (s.least S B T z z).val.1) l h (s.least S B T l h).val.1 := by
  obtain ⟨-, ⟨p1, p2⟩, e, low⟩ := H.least_does hl hlh hh
  have hV : Meet.Top ((s.shape B ad).cut l (h + 1)) (wt F i c) M.val fun x => (T.best S B i x l h).val.getD 0 - c :=
    H.top_cut hl hh fun x x1 x2 => by rw [sub_add_cancel]; exact (H.best_does' hl hlh hh x1 x2).2
  obtain ⟨⟨z, x, z1, z2, hx, hm⟩, hlow⟩ := (Meet.cold_exchange H.good (show (s.shape B ad).lo ≤ l from hl) (show h + 1 ≤ s.hi + 1 by omega) hV
    (G := fun x => (s.ext S B T x).val.1) (s.least S B T l h).val.1).2
      ⟨⟨_, ⟨p1, Int.lt_add_one_iff.2 p2⟩, e⟩, by rintro m ⟨y, y1, rfl⟩; exact low y y1.1 (Int.lt_add_one_iff.1 y1.2)⟩
  refine ⟨⟨z, z1, by omega, ?_⟩, fun w w1 w2 => ?_⟩
  · rw [hm]; exact (H.gap_of (hl.trans z1) (by omega)).2 x hx
  · obtain ⟨st, eq⟩ := H.gap_of (hl.trans w1) (w2.trans hh)
    exact hlow ⟨w, _, w1, by omega, st, eq _ st⟩

/-- The steps of `wit`. -/
def _root_.RangeLIS.BelowHalf.Sel.Seed.witCost (n κ κ' : ℕ) : ℕ := leastCost n κ κ' + 2 * κ + (lg n * (κ' + κ + 1) + 1)

theorem wit_does {z : ℤ} (h1 : s.lo ≤ z) (h2 : z ≤ s.hi) : IsLeast {x | Meet.Sits (s.shape B ad) M.val (fun x => (s.ext S B T x).val.1) z x} (s.wit S B T z).val ∧
    (s.wit S B T z).cost ≤ witCost n κ κ' := by
  obtain ⟨c1, ⟨p1, p2⟩, -⟩ := H.least_does h1 le_rfl h2
  obtain ⟨st, eq⟩ := H.gap_of h1 h2
  have rr := H.rows_in h1 h2
  have r0 := H.rows_in le_rfl H.seed.some
  have adl : ad s.lo ≤ ad z := H.fam.ad_mono _ _ r0.1 h1 rr.2
  have len : (s.least S B T z z).val.2 - ad z ≤ n := by
    have := H.fits.args; have := H.fam.ad_mono _ _ le_rfl rr.1 rr.2; omega
  obtain ⟨av, ac⟩ := H.reads.adm z rr.1 rr.2
  obtain ⟨wv, wc⟩ := H.reads.F i z ((H.feas.1 st.1).1)
  have rd : ∀ x, ad z ≤ x → x ≤ (s.least S B T z z).val.2 → (S.M z x).val = M.val z x ∧ (S.M z x).cost ≤ κ ∧ (s.ext S B T x).cost ≤ κ' := fun x x1 x2 =>
    ⟨(H.reads.M z x (H.feas.1 (H.col h1 h2 x1 (x2.trans p2))).2).1, (H.reads.M z x (H.feas.1 (H.col h1 h2 x1 (x2.trans p2))).2).2,
      (H.ext_does (adl.trans x1) (x2.trans p2)).1⟩
  have e := eq _ st
  unfold wt at e; beta_reduce at e
  have tst : ∀ x, ad z ≤ x → x ≤ (s.least S B T z z).val.2 → ((s.ext S B T x).val.1 - M.val z x ≤ (s.least S B T z z).val.1 + (F.val i z - c) ↔
      Meet.Sits (s.shape B ad) M.val (fun x => (s.ext S B T x).val.1) z x) := fun x x1 x2 => by
    constructor
    · intro h'
      refine ⟨H.col h1 h2 x1 (x2.trans p2), fun y hy => ?_⟩
      have := st.2 y hy; beta_reduce at this ⊢; omega
    · intro h'; have := h'.2 _ st.1; beta_reduce at this; omega
  have up : DynLIS.CubeBlock.K3.Up (ad z) (s.least S B T z z).val.2 fun x => do
      let u ← s.top S B T x; let v ← S.M z x; return decide (u - v ≤ (s.least S B T z z).val.1 + (F.val i z - c)) := fun x y a b d h' => by
    simp only [top, val_bind, val_pure, decide_eq_true_eq] at h' ⊢
    rw [(rd x a (b.trans d)).1] at h'; rw [(rd y (a.trans b) d).1]
    exact (tst y (a.trans b) d).2 (Meet.sits_convex H.good H.rising H.top_of ((tst x a (b.trans d)).1 h') st b d)
  have key := fun y y1 y2 => first_iff up (i := y) y1 y2
  have rng := first_range (fun x => (do
    let u ← s.top S B T x; let v ← S.M z x; return decide (u - v ≤ (s.least S B T z z).val.1 + (F.val i z - c)) : Steps Bool))
    (show ad z ≤ (s.least S B T z z).val.2 + 1 by omega)
  have cst := first_cost_le (N := n) (κ := κ' + κ) (p := fun x => (do
    let u ← s.top S B T x; let v ← S.M z x; return decide (u - v ≤ (s.least S B T z z).val.1 + (F.val i z - c)) : Steps Bool)) len fun x a b => by
      have := rd x a b; simp only [top, cost_bind, cost_pure]; omega
  have vt : ∀ x, (s.top S B T x).val = (s.ext S B T x).val.1 := fun x => rfl
  simp only [vt, val_bind, val_pure, decide_eq_true_eq] at key
  simp only [wit, weight, val_bind, val_pure, cost_bind, cost_pure, H.seed.name, H.seed.sub, av, wv]
  generalize (first (ad z) (s.least S B T z z).val.2 fun x => (do
    let u ← s.top S B T x; let v ← S.M z x; return decide (u - v ≤ (s.least S B T z z).val.1 + (F.val i z - c)) : Steps Bool)) = f at *
  have key' : ∀ y, ad z ≤ y → y ≤ (s.least S B T z z).val.2 → (Meet.Sits (s.shape B ad) M.val (fun x => (s.ext S B T x).val.1) z y ↔ f.val ≤ y) := fun y y1 y2 => by
    rw [← tst y y1 y2, ← key y y1 y2, (rd y y1 y2).1]
  have fl := (key' _ p1 le_rfl).1 st
  refine ⟨⟨(key' _ rng.1 fl).2 le_rfl, fun y hy => ?_⟩, by unfold witCost; omega⟩
  by_contra h'
  exact h' ((key' y hy.1.2.1 (by omega)).1 hy)

/-- The first minimizers never decrease. -/
theorem wit_up : Meet.Up (s.shape B ad) fun z => (s.wit S B T z).val := by
  intro z w hz hw h
  have a := (H.wit_does hz.1 (Int.lt_add_one_iff.1 hz.2)).1
  have b := (H.wit_does hw.1 (Int.lt_add_one_iff.1 hw.2)).1
  by_contra h'
  exact h' (a.2 (Meet.sits_swap H.good H.rising a.1 b.1 h (not_le.1 h').le).1)

/-- **All readers of the four stores.** -/
theorem seed_good {K : ℕ} (hK : witCost n κ κ' ≤ K) : s.Good S B T M ad (fun z => F.val i z - c) K (fun x => (s.ext S B T x).val.1)
    (fun z => (s.least S B T z z).val.1) fun z => (s.wit S B T z).val := by
  unfold witCost leastCost at hK
  have ls := fun l h h1 h2 h3 => (H.least_does (l := l) (h := h) h1 h2 h3).1
  unfold leastCost at ls
  have r := H.rows_in le_rfl H.seed.some
  exact {
    shape := H.good
    rising := H.rising
    top := H.top_of
    coldB := by
      have rw := fun z (h1 : s.lo ≤ z) (h2 : z ≤ s.hi) => H.reads.F i z ((H.feas.1 (H.col h1 h2 le_rfl ((H.seed.row z).1 ⟨h1, h2⟩).2.2)).1)
      refine ⟨fun z h1 h2 => ?_, fun z h1 h2 => ?_, fun _ _ _ _ _ => Nat.zero_le _⟩
      · simp only [coldB, Store.Cold.points, weight, val_bind, val_pure, H.seed.name, H.seed.sub, (rw z h1 h2).1]
      · have := (rw z h1 h2).2
        simp only [coldB, Store.Cold.points, weight, cost_bind, cost_pure, H.seed.name]; omega
    coldG := by
      refine ⟨fun x _ _ => rfl, fun x h1 h2 => ?_, fun _ _ _ _ _ => Nat.zero_le _⟩
      have := (H.ext_does h1 h2).1
      simp only [coldG, Store.Cold.points, top, cost_bind, cost_pure]; omega
    ext := fun x h1 h2 => ⟨by have := (H.ext_does h1 h2).1; omega, rfl, H.first_winner h1 h2⟩
    gap := fun z x hx => (H.gap_of hx.1.1.1 (Int.lt_add_one_iff.1 hx.1.1.2)).2 x hx
    coldGap := by
      refine ⟨⟨fun z _ _ => rfl, fun z h1 h2 => ?_, fun l h h1 h2 h3 => ?_⟩, fun l h h1 h2 h3 => H.gap_low h1 h2 h3⟩
      · have := ls z z h1 le_rfl h2
        simp only [coldGap, cost_bind, cost_pure]; omega
      · have := ls l h h1 h2 h3
        simp only [coldGap, cost_bind, cost_pure]; omega
    coldU := ⟨fun z _ _ => rfl, fun z h1 h2 => by have := (H.wit_does h1 h2).2; unfold witCost leastCost at this; exact this.trans hK, fun _ _ _ _ _ => Nat.zero_le _⟩
    wit := fun z h1 h2 => (H.wit_does h1 h2).1
    up := H.wit_up }

end Seed.Setting

/-! ### `make` -/

theorem make_seed (H : Family B F M lo ad) (R : S.Reads κ B F M lo ad) (hB : Fits B ad n) (i1 : B.n0 ≤ i) (i2 : i ≤ B.n1) (c : ℤ) : let r := Seed.make S B i c
    r.cost ≤ κ + (lg n * (κ + 1) + 1) ∧ match r.val with
      | none => ∀ z, ¬ ((B.s0 ≤ z ∧ z ≤ B.s1) ∧ lo i ≤ z ∧ ad z ≤ B.x1)
      | some s => s.At B lo ad i c := by
  obtain ⟨l1, l2⟩ := R.low i i1 i2
  have down : DynLIS.CubeBlock.K3.Down B.s0 B.s1 fun z => do let t ← S.adm z; return decide (t ≤ B.x1) := fun j k h1 h2 h3 h => by
    simp only [val_bind, val_pure, decide_eq_true_eq, (R.adm j h1 (h2.trans h3)).1, (R.adm k (h1.trans h2) h3).1] at h ⊢
    exact (H.ad_mono j k h1 h2 h3).trans h
  have adm := fun z z1 z2 => last_iff down (i := z) z1 z2
  have le := (last_range (fun z => do let t ← S.adm z; return decide (t ≤ B.x1)) (show B.s0 ≤ B.s1 + 1 by have := hB.some; omega)).2
  have cst := last_cost_le (κ := κ) (p := fun z => do let t ← S.adm z; return decide (t ≤ B.x1)) hB.sites fun z a b => by simpa using (R.adm z a b).2
  simp only [val_bind, val_pure, decide_eq_true_eq] at adm
  simp only [Seed.make, val_bind, val_pure, cost_bind, cost_pure, l1]
  generalize (last B.s0 B.s1 fun z => do let t ← S.adm z; return decide (t ≤ B.x1)) = e at adm le cst ⊢
  have row : ∀ z, max (lo i) B.s0 ≤ z ∧ z ≤ e.val ↔ (B.s0 ≤ z ∧ z ≤ B.s1) ∧ lo i ≤ z ∧ ad z ≤ B.x1 := fun z => by
    constructor
    · intro h; have := (adm z (by omega) (by omega)).2 h.2; rw [(R.adm z (by omega) (by omega)).1] at this; omega
    · rintro ⟨h1, h2, h3⟩; have := (adm z h1.1 h1.2).1 (by rwa [(R.adm z h1.1 h1.2).1]); omega
  refine ⟨by omega, ?_⟩
  split_ifs with h
  · exact ⟨rfl, rfl, h, row⟩
  · intro z hz; have := (row z).2 hz; omega

/-- **The initial functions of one name.** -/
def coldGood : {P // ColdGood P} := by
  obtain ⟨P, hP⟩ : Cheap fun n κ => (κ + (lg n * (κ + 1) + 1) + 4 * κ) + 2 * κ + (lg n * (κ + κ + 1) + 1) := by cheap
  have hP' : ∀ n κ, Seed.witCost n κ κ ≤ P.unit n κ := hP
  refine ⟨P, fun n κ κ' B S T F M lo ad i c H hB R le hr i1 i2 => ?_⟩
  obtain ⟨a, b⟩ := make_seed H R hB i1 i2 c
  have ok : ∀ z, F.ok i z ∧ (∃ x, M.ok z x) ↔ (B.s0 ≤ z ∧ z ≤ B.s1) ∧ lo i ≤ z ∧ ad z ≤ B.x1 := fun z => by
    simp only [H.okF, H.okM]
    exact ⟨fun ⟨⟨_, h2, h3⟩, x, _, h5, h6⟩ => ⟨h2, h3, h5.trans h6⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨⟨i1, i2⟩, h1, h2⟩, B.x1, h1, h3, le_rfl⟩⟩
  refine ⟨a.trans (le_trans ?_ (hP' n κ)), ?_⟩
  · unfold Seed.witCost Seed.Setting.leastCost; omega
  match e : (Seed.make S B i c).val with
  | none => rw [e] at b; exact fun z x h => b z ((ok z).1 ⟨h.1, x, h.2⟩)
  | some s =>
    rw [e] at b
    have hS : s.Setting B S T F M lo ad n κ κ' i c := ⟨H, hB, R, le, hr, i1, i2, b⟩
    refine ⟨fun z => (ok z).trans (b.row z).symm, _, _, _, hS.seed_good (le_trans ?_ (hP' n κ'))⟩
    unfold Seed.witCost Seed.Setting.leastCost
    have : lg n * (κ + 1) ≤ lg n * (κ' + 1) := by gcongr
    have : lg n * (κ' + κ + 1) ≤ lg n * (κ' + κ' + 1) := by gcongr
    omega

end RangeLIS.BelowHalf.Sel
