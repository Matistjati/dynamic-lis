module

public import RangeLIS.Corridor.ValSweepCoord
public import RangeLIS.Corridor.ValFacts

/-!
# The rows of a midpoint

`RowOK`: everything the sweep uses of the rows `m.lo v t, …, m.hi n t` of a midpoint: they are nonempty, increase along the path, lie on
the grid, contain the least best end, and the greatest best predecessor of a height in a row is in the row before. Then the one step
of the restricted programme (`RowOK.step`), the backward step (`RowOK.back`) and the snapshot prefix (`P₀_succ`).
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V4

open Steps

variable {C : Type} {n : ℕ} {b : Block C} {v : View} {rev : Bool}

/-- The weights of an ask at the end of the block. -/
def wtA (n : ℕ) (v : View) (rev : Bool) (a : Ask) : ℕ → ℤ := wt (v.next n rev) a.job.toReq

/-- What the sweep uses of the rows of a midpoint. -/
structure RowOK (n : ℕ) (v : View) (rev : Bool) (m : Mid) : Prop where
  first : m.lo v 0 = m.ask.x ∧ m.hi n 0 = m.ask.x
  low : ∀ t ≤ v.k, m.ask.x ≤ m.lo v t
  ne : ∀ t ≤ v.k, m.lo v t ≤ m.hi n t
  loS : ∀ t < v.k, m.lo v t ≤ m.lo v (t + 1)
  hiS : ∀ t < v.k, m.hi n t ≤ m.hi n (t + 1)
  top : ∀ t ≤ v.k, m.hi n t ≤ n
  box : max m.ask.x m.ask.job.box.z0 ≤ m.lo v v.k ∧ m.hi n v.k ≤ m.ask.job.box.z1
  rbl : ∀ l, m.rb = some l → l.length = v.k + 1
  pred : ∀ t, 1 ≤ t → t < v.k → ∀ z s, m.lo v (t + 1) ≤ z → z ≤ m.hi n (t + 1) →
    IsGreatest (fun s => v.P n rev t m.ask.x s + v.A n rev t s z) m.ask.x z s → m.lo v t ≤ s ∧ s ≤ m.hi n t
  best : ∃ e, IsLeast (fun z => v.C n rev m.ask.x z + wtA n v rev m.ask z) (max m.ask.x m.ask.job.box.z0) m.ask.job.box.z1 e ∧
    m.lo v v.k ≤ e ∧ e ≤ m.hi n v.k

theorem leftOf {a a' : Ask} (h : a.Le a') :
    LeftOf a.job.box (wtA n v rev a) a'.job.box (wtA n v rev a') := by
  rcases h with h | h
  · exact Or.inl ⟨congrArg Req.box h.1, by rw [wtA, wtA, h.1]⟩
  · exact Or.inr h

theorem start_le {a a' : Ask} (h : a.Le a') (h1 : a.x ≤ a.job.box.x1) (h2 : a'.job.box.x0 ≤ a'.x) : a.x ≤ a'.x := by
  rcases h with h | h
  · exact h.2
  · exact h1.trans (h.1.trans h2)

theorem nbLeft {m : Mid} (hm : AskOK n b rev m.ask) (hl : LbOK n b v rev m) :
    NbLeft (v.A n rev) v.k (v.P n rev) (wtA n v rev m.ask) m.ask.job.box m.ask.x (fun t => (m.lb.map fun l => bdF l t).getD 0) := by
  rcases h : m.lb with _ | l
  · exact Or.inl fun _ _ => rfl
  · obtain ⟨a, p, h1, h2, h3, h4⟩ := hl l h
    refine Or.inr ⟨wtA n v rev a, a.job.box, a.x, leftOf h2, start_le h2 h1.2.2.1 hm.2.1, ?_⟩
    have := h3.2.1
    rw [h4] at this
    exact this

theorem nbRight {m : Mid} (hm : AskOK n b rev m.ask) (hr : RbOK n b v rev m) :
    NbRight (v.A n rev) v.k (v.P n rev) (wtA n v rev m.ask) m.ask.job.box n m.ask.x (fun t => (m.rb.map fun l => bdF l t).getD n) := by
  rcases h : m.rb with _ | l
  · exact Or.inl fun _ _ => rfl
  · obtain ⟨a, p, h1, h2, h3, h4⟩ := hr l h
    refine Or.inr ⟨wtA n v rev a, a.job.box, a.x, h1.1.1, leftOf h2, start_le h2 hm.2.2.1 h1.2.1, h1.2.2.1, ?_⟩
    have := h3.2.1
    rw [h4] at this
    exact this

theorem rowOK (h0 : FactsStmt) (F : Frame n b v) {m : Mid} (hm : AskOK n b rev m.ask) (hl : LbOK n b v rev m)
    (hr : RbOK n b v rev m) : RowOK n v rev m := by
  obtain ⟨hk, hT, hJ, ⟨hPk, -⟩, -⟩ := h0 C n b v F rev
  have hA : ∀ t < v.k, IsTransfer (v.A n rev t) := fun t _ => (hT t).1
  have hP : ∀ t, 1 ≤ t → t ≤ v.k → IsTransfer (v.P n rev t) := fun t _ _ => (hT t).2.2.1
  have hb := hm.1.1
  have hn : m.ask.job.box.z1 ≤ n := hm.1.2.1.trans hm.1.2.2.1
  have nl := nbLeft (v := v) hm hl
  have nr := nbRight (v := v) hm hr
  have R := neighbour_rows hA hP hn nl nr
  have hk0 : v.k ≠ 0 := by omega
  have hx : m.ask.x ≤ m.ask.job.box.z1 := hm.2.2.1.trans hb.2.2.2
  refine ⟨R.first, R.low, rowLo_le_rowHi hk hA hP hb hm.2.2.1 hn nl nr, rowLo_mono nl, rowHi_mono hk hA hP hb hm.2.2.1 hn nr,
    fun t _ => ?_, ⟨?_, ?_⟩, fun l h => ?_, R.pred, ?_⟩
  · unfold Mid.hi rowHi
    split_ifs
    · omega
    · exact (min_le_right _ _).trans hn
  · simp only [Mid.lo, rowLo, hk0, ite_false, ite_true]; omega
  · simp only [Mid.hi, rowHi, hk0, ite_false]; omega
  · obtain ⟨a, p, -, -, h3, h4⟩ := hr l h
    rw [← h4]; exact h3.1
  · obtain ⟨q, hq⟩ := exists_canon (v.A n rev) (v.P n rev) v.k (wtA n v rev m.ask) m.ask.job.box m.ask.x (max_le hx hb.2.1) hk
    exact ⟨q v.k, hPk ▸ hq.2.1, canon_mem_row hk hA hP hn nl nr hq v.k le_rfl⟩

/-! ### One child more -/

theorem take_succ_flatMap (l : List (Word × Word)) (f : Word × Word → Word) (hf : f ([], []) = []) (t : ℕ) :
    (l.take (t + 1)).flatMap f = (l.take t).flatMap f ++ f (l.getD t ([], [])) := by
  rcases Nat.lt_or_ge t l.length with h | h
  · rw [List.take_succ_eq_append_getElem h, List.flatMap_append]; simp [List.getD, h]
  · rw [List.take_of_length_le h, List.take_of_length_le (by omega)]; simp [List.getD, h, hf]

theorem P_succ (v : View) (n : ℕ) (rev : Bool) (t : ℕ) {x z : ℕ} (h : x ≤ z) :
    v.P n rev (t + 1) x z = opt (fun s => v.P n rev t x s + v.A n rev t s z) x z := by
  unfold View.P View.A
  rw [take_succ_flatMap _ _ rfl]
  exact concatStmt _ _ x z h

theorem P₀_succ (v : View) (n : ℕ) (rev : Bool) (t : ℕ) {x z : ℕ} (h : x ≤ z) :
    v.P₀ n rev (t + 1) x z = opt (fun s => v.P₀ n rev t x s + v.A₀ n rev t s z) x z := by
  unfold View.P₀ View.A₀
  rw [take_succ_flatMap _ _ rfl]
  exact concatStmt _ _ x z h

theorem P_zero (v : View) (n : ℕ) (rev : Bool) (x z : ℕ) : v.P n rev 0 x z = 0 := rfl
theorem P₀_zero (v : View) (n : ℕ) (rev : Bool) (x z : ℕ) : v.P₀ n rev 0 x z = 0 := rfl

section
variable {m : Mid}

/-- The restricted programme makes no mistake on the next row. -/
theorem RowOK.step (R : RowOK n v rev m) {t : ℕ} (ht : t < v.k) {z : ℕ} (h1 : m.lo v (t + 1) ≤ z) (h2 : z ≤ m.hi n (t + 1)) :
    opt (fun s => v.P n rev t m.ask.x s + v.A n rev t s z) (m.lo v t) (min (m.hi n t) z) = v.P n rev (t + 1) m.ask.x z := by
  have hx : m.ask.x ≤ z := (R.low (t + 1) ht).trans h1
  rw [P_succ v n rev t hx]
  rcases Nat.eq_zero_or_pos t with rfl | h0
  · rw [R.first.1, R.first.2, min_eq_left hx, opt_self]
    refine (opt_eq (f := fun s => v.P n rev 0 m.ask.x s + v.A n rev 0 s z) le_rfl hx fun s s1 _ => ?_).symm
    simp only [P_zero, zero_add]
    exact T_anti_left _ _ s1
  · obtain ⟨g, hg⟩ := exists_isGreatest (fun s => v.P n rev t m.ask.x s + v.A n rev t s z) hx
    have hr := R.pred t h0 ht z g h1 h2 hg
    rw [hg.opt_eq]
    exact (hg.restrict (R.low t ht.le) (min_le_right _ _) hr.1 (le_min hr.2 hg.1.2) fun _ _ _ => rfl).opt_eq

/-- The greatest best predecessor in the row is the greatest best predecessor. -/
theorem RowOK.back (R : RowOK n v rev m) {t : ℕ} (h0 : 1 ≤ t) (ht : t < v.k) {z s : ℕ} (h1 : m.lo v (t + 1) ≤ z)
    (h2 : z ≤ m.hi n (t + 1))
    (h : IsGreatest (fun s => v.P n rev t m.ask.x s + v.A n rev t s z) (m.lo v t) (min (m.hi n t) z) s) :
    IsGreatest (fun s => v.P n rev t m.ask.x s + v.A n rev t s z) m.ask.x z s := by
  have hx : m.ask.x ≤ z := (R.low (t + 1) ht).trans h1
  obtain ⟨g, hg⟩ := exists_isGreatest (fun s => v.P n rev t m.ask.x s + v.A n rev t s z) hx
  have hr := R.pred t h0 ht z g h1 h2 hg
  rw [h.unique (hg.restrict (R.low t ht.le) (min_le_right _ _) hr.1 (le_min hr.2 hg.1.2) fun _ _ _ => rfl)]
  exact hg

/-- The least best end in the last row is the least best end. -/
theorem RowOK.last (R : RowOK n v rev m) {e : ℕ}
    (h : IsLeast (fun z => v.C n rev m.ask.x z + wtA n v rev m.ask z) (m.lo v v.k) (m.hi n v.k) e) :
    IsLeast (fun z => v.C n rev m.ask.x z + wtA n v rev m.ask z) (max m.ask.x m.ask.job.box.z0) m.ask.job.box.z1 e := by
  obtain ⟨g, hg, h1, h2⟩ := R.best
  rw [h.unique (hg.restrict R.box.1 R.box.2 h1 h2 fun _ _ _ => rfl)]
  exact hg

end

end RangeLIS.Corridor.Alg.V4
