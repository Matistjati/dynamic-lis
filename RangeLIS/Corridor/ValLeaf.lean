module

public import RangeLIS.Corridor.ValLeafBox

/-!
# Leaves of the corridor tree (3): paths, and the contract `LeafStmt`

A leaf is the case `k = 1`: a canonical path is its start and its least best end. Between the two neighbours no optimum is lost
(`canon_mem_row`, `Paths*.lean`), so the least best end in the row is the least best end in the box. `nbLeft_of_lbOK`, `nbRight_of_rbOK` and
`mid_row` are for every kind of block.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V2

open Steps

/-! ### Neighbours and rows, for every kind of block -/

section
variable {C : Type} {n : ℕ} {b : Block C} {v : View} {rev : Bool}

/-- The order of two asks is the order of `Paths*.lean`, and the starts are ordered. -/
theorem le_leftOf {a a' : Ask} (h : a.Le a') (u : Word) (hx : a.x ≤ a.job.box.x1) (hx' : a'.job.box.x0 ≤ a'.x) :
    LeftOf a.job.box (wt u a.job.toReq) a'.job.box (wt u a'.job.toReq) ∧ a.x ≤ a'.x := by
  rcases h with ⟨h1, h2⟩ | h
  · exact ⟨Or.inl ⟨by rw [h1], by rw [h1]⟩, h2⟩
  · exact ⟨Or.inr h, hx.trans (h.1.trans hx')⟩

/-- The left neighbour of a midpoint as a function. -/
def lbF (m : Mid) (t : ℕ) : ℕ := (m.lb.map fun l => bdF l t).getD 0
/-- The right neighbour of a midpoint as a function. -/
def rbF (n : ℕ) (m : Mid) (t : ℕ) : ℕ := (m.rb.map fun l => bdF l t).getD n

theorem nbLeft_of_lbOK {m : Mid} (hm : AskOK n b rev m.ask) (h : LbOK n b v rev m) :
    NbLeft (v.A n rev) v.k (v.P n rev) (wt (v.next n rev) m.ask.job.toReq) m.ask.job.box m.ask.x (lbF m) := by
  cases hl : m.lb with
  | none => exact Or.inl fun t _ => by simp [lbF, hl]
  | some l =>
    obtain ⟨a, p, h1, h2, h3, rfl⟩ := h l hl
    have h4 := le_leftOf h2 (v.next n rev) h1.2.2.1 hm.2.1
    have e : lbF m = bdF p.bd := by funext t; simp [lbF, hl]
    rw [e]
    exact Or.inr ⟨_, _, a.x, h4.1, h4.2, h3.2.1⟩

theorem nbRight_of_rbOK {m : Mid} (hm : AskOK n b rev m.ask) (h : RbOK n b v rev m) :
    NbRight (v.A n rev) v.k (v.P n rev) (wt (v.next n rev) m.ask.job.toReq) m.ask.job.box n m.ask.x (rbF n m) := by
  cases hl : m.rb with
  | none => exact Or.inl fun t _ => by simp [rbF, hl]
  | some l =>
    obtain ⟨a, p, h1, h2, h3, rfl⟩ := h l hl
    have h4 := le_leftOf h2 (v.next n rev) hm.2.2.1 h1.2.1
    have e : rbF n m = bdF p.bd := by funext t; simp [rbF, hl]
    rw [e]
    exact Or.inr ⟨_, _, a.x, h1.1.1, h4.1, h4.2, h1.2.2.1, h3.2.1⟩

/-- The rows of a midpoint are not empty, and the canonical path runs inside them. -/
theorem mid_row (h0 : FactsStmt) (hf : Frame n b v) {m : Mid} (hm : AskOK n b rev m.ask) (hl : LbOK n b v rev m)
    (hr : RbOK n b v rev m) :
    (∀ t ≤ v.k, m.lo v t ≤ m.hi n t) ∧
      ∀ q, Canon (v.A n rev) v.k (v.P n rev) (wt (v.next n rev) m.ask.job.toReq) m.ask.job.box q m.ask.x →
        ∀ t ≤ v.k, m.lo v t ≤ q t ∧ q t ≤ m.hi n t := by
  obtain ⟨f1, f2, _⟩ := h0 C n b v hf rev
  have hn : m.ask.job.box.z1 ≤ n := hm.1.2.1.trans hm.1.2.2.1
  have hA : ∀ t < v.k, IsTransfer (v.A n rev t) := fun t _ => (f2 t).1
  have hP : ∀ t, 1 ≤ t → t ≤ v.k → IsTransfer (v.P n rev t) := fun t _ _ => (f2 t).2.2.1
  have g1 := nbLeft_of_lbOK hm hl
  have g2 := nbRight_of_rbOK hm hr
  exact ⟨rowLo_le_rowHi f1 hA hP hm.1.1 hm.2.2.1 hn g1 g2, fun q hq => canon_mem_row f1 hA hP hn g1 g2 hq⟩

end

/-! ### Paths at a leaf -/

theorem Pick.some_of_le {f : ℕ → ℤ} {lo hi : ℕ} {o : Option (ℤ × ℕ)} (h : Pick f lo hi o) (hle : lo ≤ hi) :
    ∃ p, o = some p ∧ IsLeast f lo hi p.2 ∧ p.1 = f p.2 := by
  cases o with
  | none => exact absurd h (Nat.not_lt.mpr hle)
  | some p => exact ⟨p, rfl, h⟩

variable {n : ℕ} {b : Leaf} {v : View} {rev : Bool}

theorem ask_job {C : Type} {b : Block C} {a : Ask} (hf : Frame n b v) (ha : AskOK n b rev a) :
    a.job = (mkJob (splitBuild (dirW n rev v.old) (v.next n rev)).val a.job.toReq).val := by
  rw [← hf.sel rev]; exact ha.2.2.2

/-- For one transfer a canonical path is a start and a least best end. -/
theorem canon_one {A P : ℕ → ℕ → ℕ → ℤ} {β : ℕ → ℤ} {q : Box} {x z : ℕ}
    (h : IsLeast (fun z => P 1 x z + β z) (max x q.z0) q.z1 z) : Canon A 1 P β q (bdF [x, z]) x :=
  ⟨rfl, h, fun t h1 h2 => by omega⟩

theorem leaf_P (h0 : FactsStmt) (h : LeafIs n b v) (rev : Bool) : v.P n rev 1 = v.C n rev ∧ v.P₀ n rev 1 = v.C₀ n rev := by
  have := (h0 _ n b v h.1 rev).2.2.2.1
  rwa [leafIs_k h] at this

/-- The boundaries of `leafMid` are the row of the midpoint. -/
theorem leaf_laneRow (h : LeafIs n b v) {m : Mid} (hl : LbOK n b v rev m) (hr : RbOK n b v rev m) :
    laneRow n true (laneStart n m) = (m.lo v 1, m.hi n 1) := by
  have two : ∀ p : Path, p.bd.length = v.k + 1 → ∃ a c, p.bd = [a, c] := fun p hp =>
    List.length_eq_two.mp (by rw [hp, leafIs_k h])
  have e1 : nbHead 0 (nbTail m.lb) = lbF m 1 := by
    cases e : m.lb with
    | none => simp [lbF, e, nbTail, nbHead]
    | some l =>
      obtain ⟨_, p, _, _, h3, rfl⟩ := hl l e
      obtain ⟨a, c, h4⟩ := two p h3.1
      simp [lbF, e, h4, nbTail, nbHead, bdF]
  have e2 : nbHead n (nbTail m.rb) = rbF n m 1 := by
    cases e : m.rb with
    | none => simp [rbF, e, nbTail, nbHead]
    | some l =>
      obtain ⟨_, p, _, _, h3, rfl⟩ := hr l e
      obtain ⟨a, c, h4⟩ := two p h3.1
      simp [rbF, e, h4, nbTail, nbHead, bdF]
  simp only [laneRow, laneStart, e1, e2, Mid.lo, Mid.hi, rowLo, rowHi, leafIs_k h]
  rfl

/-- The runs of present minus snapshot on a row. -/
theorem leaf_runs (h1 : RunsAlgStmt) (h : LeafIs n b v) (rev : Bool) (x : ℕ) {lo hi : ℕ} (hle : lo ≤ hi) :
    Shows (monoRuns (leafDiff b rev x) (hi + 1 - lo) lo (hi + 1)).val (fun z => v.C n rev x z - v.C₀ n rev x z) lo hi := by
  have h2 := h1.2.2 (leafDiff b rev x) lo (hi + 1) (hi + 1 - lo) (by omega) le_rfl ?_
  · simpa only [leafDiff_val h, Nat.add_sub_cancel] using h2
  · simp only [leafDiff_val h]
    rcases (leafIs_leafy h rev).2 with h3 | h3
    · exact Or.inl fun y z _ hyz _ => h3 _ _ _ _ le_rfl hyz
    · exact Or.inr fun y z _ hyz _ => h3 _ _ _ _ le_rfl hyz

theorem leafMid_isNow (h0 : FactsStmt) (h1 : RunsAlgStmt) (h2 : JobStmt) (h : LeafIs n b v) {m : Mid}
    (hm : AskOK n b rev m.ask) (hl : LbOK n b v rev m) (hr : RbOK n b v rev m) :
    IsNow n v rev m.ask (leafMid n b rev m).val := by
  obtain ⟨_, _, _, _, _, f6, _⟩ := h0 _ n b v h.1 rev
  have hk := leafIs_k h
  obtain ⟨r1, r2⟩ := mid_row h0 h.1 hm hl hr
  have hle := r1 1 hk.ge
  have hJ := ask_job h.1 hm
  have hlo : max m.ask.x m.ask.job.box.z0 ≤ m.lo v 1 := by
    simp only [Mid.lo, rowLo, hk]; simp only [one_ne_zero, ite_false, ite_true]; omega
  have hhi : m.hi n 1 ≤ m.ask.job.box.z1 := by simp only [Mid.hi, rowHi, one_ne_zero, ite_false]; omega
  -- the row
  have hs := leaf_runs h1 h rev m.ask.x hle
  have hp := (h2 n _ _ m.ask.job.toReq f6.1 f6.2 hm.1).2.2.2.2 m.ask.x _
    (fun z => v.C n rev m.ask.x z - v.C₀ n rev m.ask.x z) _ _ hm.2.1 hm.2.2.1 hlo hle hhi
    (fun r hr => ?_) (Covers.cover hs.1)
  swap
  · obtain ⟨g1, g2, g3, g4⟩ := Covers.mem hs.1 r hr
    exact ⟨g1, g2, g3, fun z hz hz' => by rw [← g4 z hz hz']; exact (hs.2 z (by omega) (by omega)).symm⟩
  rw [← hJ, ← h.1.sel rev] at hp
  have hf : (fun z => T (dirW n rev v.old) m.ask.x z + wt (v.next n rev) m.ask.job.toReq z +
      (v.C n rev m.ask.x z - v.C₀ n rev m.ask.x z)) = fun z => v.C n rev m.ask.x z + wt (v.next n rev) m.ask.job.toReq z := by
    funext z; simp only [View.C₀]; ring
  rw [hf] at hp
  obtain ⟨p, e, p1, p2⟩ := Pick.some_of_le hp hle
  -- the whole box
  obtain ⟨q, hq⟩ := exists_canon (v.A n rev) (v.P n rev) v.k (wt (v.next n rev) m.ask.job.toReq) m.ask.job.box m.ask.x
    (hlo.trans (hle.trans hhi)) hk.ge
  have hq1 := r2 q hq 1 hk.ge
  have hq2 := hq.2.1
  rw [hk, (leaf_P h0 h rev).1] at hq2
  have hq3 := (hq2.restrict hlo hhi hq1.1 hq1.2 fun _ _ _ => rfl).unique p1
  rw [hq3] at hq2
  have hv : (leafMid n b rev m).val = ⟨p.1, [m.ask.x, p.2]⟩ := by
    simp only [leafMid, val_bind, val_pure, leaf_laneRow h hl hr, e, Option.getD_some]
  rw [hv]
  refine ⟨by simp [hk], ?_, ?_⟩
  · rw [hk]
    refine canon_one ?_
    rw [(leaf_P h0 h rev).1]
    exact hq2
  · exact p2.trans hq2.opt_eq.symm

theorem leafOld_isOld (h0 : FactsStmt) (h2 : JobStmt) (h : LeafIs n b v) {a : Ask} (ha : AskOK n b rev a) :
    IsOld n v rev a (leafOld b rev a).val := by
  obtain ⟨_, _, _, _, _, f6, _⟩ := h0 _ n b v h.1 rev
  have hk := leafIs_k h
  have hp := (h2 n _ _ a.job.toReq f6.1 f6.2 ha.1).2.2.1 a.x ha.2.1 ha.2.2.1
  rw [← ask_job h.1 ha, ← h.1.sel rev] at hp
  obtain ⟨p1, p2⟩ := hp
  have hv : (leafOld b rev a).val = ⟨(a.job.top (b.selD rev) a.x).val.1, [a.x, (a.job.top (b.selD rev) a.x).val.2]⟩ := rfl
  rw [hv]
  refine ⟨by simp [hk], ?_, p2.trans p1.opt_eq.symm⟩
  rw [hk]
  refine canon_one ?_
  rw [(leaf_P h0 h rev).2]
  exact p1

/-! ### The contract -/

theorem leaf_sweepGood (h0 : FactsStmt) (h1 : RunsAlgStmt) (h2 : JobStmt) (n : ℕ) : SweepGood n (LeafIs n) (leafSweep n) := by
  intro b v h rev ms hms _
  have e : (leafSweep n b rev ms).val = ms.map fun m => (leafMid n b rev m).val := by simp [leafSweep]
  rw [e]
  exact forall₂_map_self fun m hm => leafMid_isNow h0 h1 h2 h (hms m hm).1 (hms m hm).2.1 (hms m hm).2.2

theorem leaf_oldGood (h0 : FactsStmt) (h2 : JobStmt) (n : ℕ) : OldGood n (LeafIs n) leafOld :=
  fun _ _ h _ _ ha => leafOld_isOld h0 h2 h ha

end RangeLIS.Corridor.Alg.V2

namespace RangeLIS.Corridor.Alg

/-- The procedures of a leaf are right. -/
theorem leafStmt (h0 : FactsStmt) (h1 : RunsAlgStmt) (h2 : JobStmt) : LeafStmt := fun n =>
  ⟨⟨fun _ _ h => h.1, V2.leaf_sweepGood h0 h1 h2 n, V2.leaf_oldGood h0 h2 n, V2.leaf_certsGood n⟩, V2.leaf_screenGood h0 n⟩

end RangeLIS.Corridor.Alg
