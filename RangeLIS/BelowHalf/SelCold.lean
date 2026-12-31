module

public import RangeLIS.BelowHalf.SelContracts
public import RangeLIS.BelowHalf.Order
public import RangeLIS.BelowHalf.MeetCold

/-!
# Part 4, the shared cold selector: the initial functions of one name, I

From any tree that answers right. `Seed.At`: the seed of the name `i`. In the words of `MeetDefs.lean` its rows are `s.lo … s.hi`, its weights `F(i, z) - c`.

* `ext_does`, `top_of`, `wins_of`: `ext` gives the maximum `G` and its first and last winner.
* `bracket_does`: `G` minus the maximum over some rows only.
* **`least_does`**: `least` finds the least value of the bracket, by `cold_probe` of `MeetCold.lean`. All three cases of the program occur: no argument whose first winner is at
  or after the rows, none before it, and both.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Sel

open Steps Ord
open DynLIS.CubeOuter (lg)
open DynLIS.CubeBlock.K3 (first last first_iff last_iff first_range last_range first_cost_le last_cost_le)

variable {B : Frame} {S : Src} {T : Tree} {F M : PMat} {lo ad : ℤ → ℤ} {n κ κ' : ℕ} {i c x : ℤ} {s : Seed}

/-- The seed of the name `i`: its rows are the sites of the name that have an argument. -/
structure Seed.At (s : Seed) (B : Frame) (lo ad : ℤ → ℤ) (i c : ℤ) : Prop where
  name : s.i = i
  sub : s.c = c
  some : s.lo ≤ s.hi
  row : ∀ z, s.lo ≤ z ∧ z ≤ s.hi ↔ (B.s0 ≤ z ∧ z ≤ B.s1) ∧ lo i ≤ z ∧ ad z ≤ B.x1

/-- What all lemmas of this file assume. -/
structure Seed.Setting (s : Seed) (B : Frame) (S : Src) (T : Tree) (F M : PMat) (lo ad : ℤ → ℤ) (n κ κ' : ℕ) (i c : ℤ) : Prop where
  fam : Family B F M lo ad
  fits : Fits B ad n
  reads : S.Reads κ B F M lo ad
  le : κ ≤ κ'
  right : Right S B T F M κ'
  i1 : B.n0 ≤ i
  i2 : i ≤ B.n1
  seed : s.At B lo ad i c

namespace Seed

/-- The weights. -/
def wt (F : PMat) (i c z : ℤ) : ℤ := F.val i z - c

namespace Setting

variable (H : s.Setting B S T F M lo ad n κ κ' i c)
include H

theorem feas {z x : ℤ} : (s.shape B ad).Feas z x ↔ F.ok i z ∧ M.ok z x := by
  have := H.seed.row z
  have i1 := H.i1; have i2 := H.i2
  simp only [Meet.Shape.Feas, Meet.Shape.Row, shape, H.fam.okF, H.fam.okM]
  constructor
  · rintro ⟨h1, h2, h3⟩; have := this.1 ⟨h1.1, by omega⟩; exact ⟨⟨⟨i1, i2⟩, this.1, this.2.1⟩, this.1, h2, by omega⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩; have := this.2 ⟨h2, h3, by omega⟩; exact ⟨⟨this.1, by omega⟩, h5, by omega⟩

theorem good : (s.shape B ad).Good where
  mono z w hz hw h := by
    have a := (H.seed.row z).1 ⟨hz.1, Int.lt_add_one_iff.1 hz.2⟩
    have b := (H.seed.row w).1 ⟨hw.1, Int.lt_add_one_iff.1 hw.2⟩
    exact H.fam.ad_mono z w a.1.1 h b.1.2
  full z hz := Int.lt_add_one_iff.2 ((H.seed.row z).1 ⟨hz.1, Int.lt_add_one_iff.1 hz.2⟩).2.2

theorem rising : Meet.Rising (s.shape B ad) M.val := by
  intro z w j k hz hzw hw hjk hk
  have a := (H.feas.1 hw).2
  have b : M.ok z k := (H.feas.1 ⟨hz, ((H.good.mono z w hz hw.1 hzw).trans hw.2.1).trans hjk, hk⟩).2
  exact (H.fam.incM hzw hjk b a).2

/-- What the rows `l … h` offer. -/
theorem within_ok {l h z : ℤ} (hx : x ≤ B.x1) : (within (offer F M i) l h).ok x z ↔ (s.shape B ad).Feas z x ∧ l ≤ z ∧ z ≤ h := by
  rw [H.feas]; simp only [within, PMat.only, offer, true_and]; tauto

theorem col {l : ℤ} (hl : s.lo ≤ l) (hh : l ≤ s.hi) (h1 : ad l ≤ x) (h2 : x ≤ B.x1) : (s.shape B ad).Feas l x := ⟨⟨hl, Int.lt_add_one_iff.2 hh⟩, h1, Int.lt_add_one_iff.2 h2⟩

theorem rows_in {z : ℤ} (hl : s.lo ≤ z) (hh : z ≤ s.hi) : B.s0 ≤ z ∧ z ≤ B.s1 := ((H.seed.row z).1 ⟨hl, hh⟩).1

/-- **`ext`**: the maximum, and the extreme winners. -/
theorem ext_does (h1 : ad s.lo ≤ x) (h2 : x ≤ B.x1) : (s.ext S B T x).cost ≤ κ' ∧ Best (within (offer F M i) B.s0 B.s1) x ((s.ext S B T x).val.1 + c) ∧
    Least (within (offer F M i) B.s0 B.s1) x (s.ext S B T x).val.2.1 ∧ Greatest (within (offer F M i) B.s0 B.s1) x (s.ext S B T x).val.2.2 := by
  obtain ⟨⟨a, b⟩, -⟩ := H.right i x B.s0 B.s1 H.i1 H.i2 h2
  have r := H.rows_in le_rfl H.seed.some
  have ne := (H.within_ok (l := B.s0) (h := B.s1) h2).2 ⟨H.col le_rfl H.seed.some h1 h2, r⟩
  simp only [ext, val_bind, val_pure, cost_bind, cost_pure, H.seed.name, H.seed.sub]
  generalize T.read S B i x B.s0 B.s1 = o at a b
  match e : o.val with
  | none => rw [e] at a; exact absurd ne (a _)
  | some (v, l, g) => rw [e] at a; exact ⟨by omega, by simp only [Option.getD_some, sub_add_cancel]; exact a⟩

/-- The maximum over some rows. -/
theorem best_does' {l h : ℤ} (hl : s.lo ≤ l) (hlh : l ≤ h) (hh : h ≤ s.hi) (h1 : ad l ≤ x) (h2 : x ≤ B.x1) : (T.best S B i x l h).cost ≤ κ' ∧
    Best (within (offer F M i) l h) x ((T.best S B i x l h).val.getD 0) := by
  obtain ⟨-, a, b⟩ := H.right i x l h H.i1 H.i2 h2
  have ne := (H.within_ok (l := l) (h := h) h2).2 ⟨H.col hl (hlh.trans hh) h1 h2, le_rfl, hlh⟩
  generalize T.best S B i x l h = o at a b
  match e : o.val with
  | none => rw [e] at a; exact absurd ne (a _)
  | some v => rw [e] at a; exact ⟨by omega, a⟩

/-- Maxima in the words of `MeetDefs.lean`. -/
theorem top_cut {l h : ℤ} {V : ℤ → ℤ} (hl : s.lo ≤ l) (hh : h ≤ s.hi)
    (hV : ∀ x, ad l ≤ x → x ≤ B.x1 → Best (within (offer F M i) l h) x (V x + c)) : Meet.Top ((s.shape B ad).cut l (h + 1)) (wt F i c) M.val V := by
  have cut : ∀ z x, ((s.shape B ad).cut l (h + 1)).Feas z x ↔ (s.shape B ad).Feas z x ∧ l ≤ z ∧ z < h + 1 := fun z x =>
    Meet.Shape.feas_cut (show (s.shape B ad).lo ≤ l from hl) (show h + 1 ≤ s.hi + 1 by omega)
  constructor
  · intro z x hz
    obtain ⟨f, z1, z2⟩ := (cut z x).1 hz
    have hx : x ≤ B.x1 := Int.lt_add_one_iff.1 f.2.2
    have adl := H.good.mono l z ⟨hl, show l < s.hi + 1 by omega⟩ f.1 z1
    have := (hV x (adl.trans f.2.1) hx).le (z := z) ((H.within_ok hx).2 ⟨f, z1, by omega⟩)
    simp only [within, PMat.only, offer] at this
    unfold wt; omega
  · rintro x ⟨x1, x2⟩
    have hx : x ≤ B.x1 := Int.lt_add_one_iff.1 x2
    obtain ⟨z, hz, e⟩ := hV x x1 hx
    obtain ⟨f, z1, z2⟩ := (H.within_ok hx).1 hz.1
    refine ⟨z, (cut z x).2 ⟨f, z1, by omega⟩, ?_⟩
    simp only [within, PMat.only, offer] at e
    unfold wt; omega

/-- The function `G`. -/
theorem top_of : Meet.Top (s.shape B ad) (wt F i c) M.val fun x => (s.ext S B T x).val.1 := by
  have r := H.rows_in le_rfl H.seed.some
  have r' := H.rows_in H.seed.some le_rfl
  refine H.top_cut (l := s.lo) (h := s.hi) le_rfl le_rfl fun x h1 h2 => ?_
  obtain ⟨-, ⟨z, hz, e⟩, -⟩ := H.ext_does h1 h2
  obtain ⟨f, -⟩ := (H.within_ok h2).1 hz.1
  refine ⟨z, ⟨(H.within_ok h2).2 ⟨f, f.1.1, Int.lt_add_one_iff.1 f.1.2⟩, fun w hw => ?_⟩, e⟩
  obtain ⟨g, w1, w2⟩ := (H.within_ok h2).1 hw
  exact hz.2 w ((H.within_ok h2).2 ⟨g, by omega, by omega⟩)

theorem wins_of (h1 : ad s.lo ≤ x) (h2 : x ≤ B.x1) {z : ℤ} : Meet.Wins (s.shape B ad) (wt F i c) M.val (fun x => (s.ext S B T x).val.1) z x ↔
    Win (within (offer F M i) B.s0 B.s1) x z := by
  obtain ⟨-, b, -⟩ := H.ext_does h1 h2
  constructor
  · rintro ⟨f, e⟩
    refine ⟨(H.within_ok h2).2 ⟨f, H.rows_in f.1.1 (Int.lt_add_one_iff.1 f.1.2)⟩, fun w hw => (b.le hw).trans (le_of_eq ?_)⟩
    simp only [within, PMat.only, offer, wt] at e ⊢; omega
  · intro hz
    refine ⟨((H.within_ok h2).1 hz.1).1, ?_⟩
    have := hz.best.eq b
    simp only [within, PMat.only, offer, wt] at this ⊢; omega

theorem first_winner (h1 : ad s.lo ≤ x) (h2 : x ≤ B.x1) :
    IsLeast {z | Meet.Wins (s.shape B ad) (wt F i c) M.val (fun x => (s.ext S B T x).val.1) z x} (s.ext S B T x).val.2.1 ∧
      IsGreatest {z | Meet.Wins (s.shape B ad) (wt F i c) M.val (fun x => (s.ext S B T x).val.1) z x} (s.ext S B T x).val.2.2 := by
  obtain ⟨-, -, l, g⟩ := H.ext_does h1 h2
  exact ⟨⟨(H.wins_of h1 h2).2 l.1, fun z hz => l.2 z ((H.wins_of h1 h2).1 hz)⟩, (H.wins_of h1 h2).2 g.1, fun z hz => g.2 z ((H.wins_of h1 h2).1 hz)⟩

/-- `G` minus the maximum over the rows `l … h`. -/
theorem bracket_does {l h : ℤ} (hl : s.lo ≤ l) (hlh : l ≤ h) (hh : h ≤ s.hi) (h1 : ad l ≤ x) (h2 : x ≤ B.x1) : (s.bracket S B T l h x).cost ≤ 2 * κ' ∧
    (s.bracket S B T l h x).val = (s.ext S B T x).val.1 - ((T.best S B i x l h).val.getD 0 - c) := by
  have r := H.rows_in hl (hlh.trans hh)
  have h1' : ad s.lo ≤ x := (H.fam.ad_mono _ _ (H.rows_in le_rfl H.seed.some).1 hl r.2).trans h1
  obtain ⟨-, a, b⟩ := H.right i x B.s0 B.s1 H.i1 H.i2 h2
  obtain ⟨d, -⟩ := H.best_does' hl hlh hh h1 h2
  obtain ⟨-, e, l', -⟩ := H.ext_does h1' h2
  simp only [bracket, val_bind, val_pure, cost_bind, cost_pure, H.seed.name]
  generalize T.best S B i x B.s0 B.s1 = o at a b
  refine ⟨by omega, ?_⟩
  match e' : o.val with
  | none => rw [e'] at a; exact absurd l'.1.1 (a _)
  | some v => rw [e'] at a; have := Best.eq a e; simp only [Option.getD_some]; omega

/-- The steps of `least`. -/
def leastCost (n κ κ' : ℕ) : ℕ := κ + (lg n * (κ' + 1) + 1) + 4 * κ'

/-- **`least`** finds the least value of the bracket, and an argument where it is attained. -/
theorem least_does {l h : ℤ} (hl : s.lo ≤ l) (hlh : l ≤ h) (hh : h ≤ s.hi) : let r := s.least S B T l h
    r.cost ≤ leastCost n κ κ' ∧ (ad l ≤ r.val.2 ∧ r.val.2 ≤ B.x1) ∧ r.val.1 = (s.ext S B T r.val.2).val.1 - ((T.best S B i r.val.2 l h).val.getD 0 - c) ∧
      ∀ y, ad l ≤ y → y ≤ B.x1 → r.val.1 ≤ (s.ext S B T y).val.1 - ((T.best S B i y l h).val.getD 0 - c) := by
  have r := H.rows_in hl (hlh.trans hh)
  have r0 := H.rows_in le_rfl H.seed.some
  have adl : ad s.lo ≤ ad l := H.fam.ad_mono _ _ r0.1 hl r.2
  have adx : ad l ≤ B.x1 := ((H.seed.row l).1 ⟨hl, hlh.trans hh⟩).2.2
  obtain ⟨av, ac⟩ := H.reads.adm l r.1 r.2
  have up : DynLIS.CubeBlock.K3.Up (ad l) B.x1 fun x => do let r ← s.ext S B T x; return decide (l ≤ r.2.1) := fun x y a b d e => by
    simp only [val_bind, val_pure, decide_eq_true_eq] at e ⊢
    exact e.trans (Meet.least_up H.good H.rising H.top_of b (H.first_winner (adl.trans a) (b.trans d)).1 (H.first_winner (adl.trans (a.trans b)) d).1)
  have key := fun y y1 y2 => first_iff up (i := y) y1 y2
  have rng := first_range (fun x => do let r ← s.ext S B T x; return decide (l ≤ r.2.1)) (show ad l ≤ B.x1 + 1 by omega)
  have cst := first_cost_le (N := n) (κ := κ') (p := fun x => do let r ← s.ext S B T x; return decide (l ≤ r.2.1))
    (show B.x1 - ad l ≤ n by have := H.fits.args; have := H.fam.ad_mono _ _ le_rfl r.1 r.2; omega) fun x a b => by simpa using (H.ext_does (adl.trans a) b).1
  simp only [val_bind, val_pure, decide_eq_true_eq] at key
  simp only [least, val_bind, val_pure, cost_bind, cost_pure, av]
  generalize (first (ad l) B.x1 fun x => do let r ← s.ext S B T x; return decide (l ≤ r.2.1)) = m at key rng cst ⊢
  have hV : Meet.Top ((s.shape B ad).cut l (h + 1)) (wt F i c) M.val fun x => (T.best S B i x l h).val.getD 0 - c :=
    H.top_cut hl hh fun x x1 x2 => by rw [sub_add_cancel]; exact (H.best_does' hl hlh hh x1 x2).2
  have probe := fun y (y1 : ad l ≤ y) (y2 : y ≤ B.x1) => Meet.cold_probe H.good (show (s.shape B ad).lo ≤ l from hl) (show h + 1 ≤ s.hi + 1 by omega) H.rising H.top_of hV
    (L := fun x => (s.ext S B T x).val.2.1) (fun x hx => (H.first_winner hx.1 (Int.lt_add_one_iff.1 hx.2)).1) (m := m.val) rng.1 rng.2
    (fun x hx h' => not_le.1 fun e => by have := (key x hx.1 (Int.lt_add_one_iff.1 hx.2)).1 e; omega)
    (fun x hx h' => (key x hx.1 (Int.lt_add_one_iff.1 hx.2)).2 h') (y := y) ⟨y1, Int.lt_add_one_iff.2 y2⟩
  have br := fun x => H.bracket_does (x := x) hl hlh hh
  -- a possible argument is `m` or `m - 1`
  have two : ∀ y, ad l ≤ y → y ≤ B.x1 → ∃ x, (x = m.val ∨ x = m.val - 1) ∧ (ad l ≤ x ∧ x ≤ B.x1) ∧
      (s.ext S B T x).val.1 - ((T.best S B i x l h).val.getD 0 - c) ≤ (s.ext S B T y).val.1 - ((T.best S B i y l h).val.getD 0 - c) := fun y y1 y2 => by
    obtain ⟨x, h1, h2, h3⟩ := probe y y1 y2
    exact ⟨x, h1, ⟨h2.1, Int.lt_add_one_iff.1 h2.2⟩, h3⟩
  unfold leastCost
  by_cases e1 : m.val ≤ B.x1 <;> by_cases e2 : ad l < m.val
  · obtain ⟨u1, u2⟩ := br m.val rng.1 e1
    obtain ⟨v1, v2⟩ := br (m.val - 1) (by omega) (by omega)
    simp only [e1, e2, if_true, true_and, not_le.2 e2, false_or, val_bind, cost_bind, val_pure, cost_pure]
    refine ⟨by omega, ?_⟩
    split_ifs with e3
    · refine ⟨⟨rng.1, e1⟩, u2, fun y y1 y2 => ?_⟩
      obtain ⟨x, rfl | rfl, -, h3⟩ := two y y1 y2
      · exact u2.trans_le h3
      · exact (e3.trans_eq v2).trans h3
    · refine ⟨⟨by omega, by omega⟩, v2, fun y y1 y2 => ?_⟩
      obtain ⟨x, rfl | rfl, -, h3⟩ := two y y1 y2
      · exact ((not_le.1 e3).le.trans_eq u2).trans h3
      · exact v2.trans_le h3
  · obtain ⟨u1, u2⟩ := br m.val rng.1 e1
    simp only [e1, e2, if_true, if_false, true_and, not_lt.1 e2, true_or, val_bind, cost_bind, val_pure, cost_pure]
    refine ⟨by omega, ⟨rng.1, trivial⟩, u2, fun y y1 y2 => ?_⟩
    obtain ⟨x, rfl | rfl, h2, h3⟩ := two y y1 y2
    · exact u2.trans_le h3
    · omega
  · obtain ⟨v1, v2⟩ := br (m.val - 1) (by omega) (by omega)
    simp only [e1, e2, if_true, if_false, false_and, val_bind, cost_bind, val_pure, cost_pure]
    refine ⟨by omega, ⟨by omega, by omega⟩, v2, fun y y1 y2 => ?_⟩
    obtain ⟨x, rfl | rfl, h2, h3⟩ := two y y1 y2
    · omega
    · exact v2.trans_le h3
  · omega

end Setting

end Seed

end RangeLIS.BelowHalf.Sel
