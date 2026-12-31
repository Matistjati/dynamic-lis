import RangeLIS.Curve.OOpening

/-!
# One event of the crossing, at its groups

**Paper:** `lem:low-step`.

`own_lane`, `own_flip`: which groups see an event of the span.  `send_spec`: `sendT` finds the group of the slot and gives the event to it alone; for all others the date is a date without event.  Its price is a search and **one** call of a group for each orientation.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.PaperText.Below (Ev evsAt)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock (K3.first)

variable {A : Maker} {Y : Spec A} {W : Truth} {I : Ind.Place} {C : Box} {g g' : ℕ} {cut cut' : ℕ → ℤ} {M' : Ind.Num} {u now V S κ₀ K L H c κ D : ℕ} {x : Cross A} {O : List Begin} {kl : Bool → List (Kid A)} {rs : Bool → ℕ → Script A}

/-! ### Who sees an event -/

theorem evs_one {X n D : ℕ} {es : List Ev} {o : Bool} : (evsAt X n es o D (D + 1)).length ≤ 1 := by
  unfold evsAt; split_ifs <;> simp <;> omega

/-- The only event of a date. -/
theorem evs_eq {v : Ev} (h : (span I C u).own W D (D + 1) = [v]) : evsAt W.X W.n W.es I.g D (D + 1) = [v] ∧ v.InBox I.a I.b C.r₁ C.c₂ := by
  have hv : v ∈ (span I C u).own W D (D + 1) := by rw [h]; exact List.mem_singleton_self v
  unfold Ind.Place.own at hv
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hv
  have h1 : v ∈ evsAt W.X W.n W.es I.g D (D + 1) := h1
  have ln := evs_one (X := W.X) (n := W.n) (D := D) (es := W.es) (o := I.g)
  refine ⟨?_, of_decide_eq_true h2⟩
  match e : evsAt W.X W.n W.es I.g D (D + 1), h1, ln with
  | [w], h1, _ => rw [List.mem_singleton] at h1; rw [h1]

/-- An event of the span is seen by the forward group of its slot. -/
theorem own_lane {v : Ev} (h : (span I C u).own W D (D + 1) = [v]) (a b : ℤ) : (lane I C u a b).own W D (D + 1) = if a < v.c.1 ∧ v.c.1 ≤ b then [v] else [] := by
  obtain ⟨h1, h2⟩ := evs_eq h
  unfold Ind.Place.own
  show List.filter _ (evsAt W.X W.n W.es I.g D (D + 1)) = _
  rw [h1, List.filter_singleton]
  have : decide (Ev.InBox a b C.r₁ C.c₂ v) = decide (a < v.c.1 ∧ v.c.1 ≤ b) := by rw [decide_eq_decide]; unfold Ev.InBox at h2 ⊢; omega
  show (bif decide (Ev.InBox a b C.r₁ C.c₂ v) then [v] else []) = _
  rw [this, cond_eq_ite]; simp only [decide_eq_true_eq]

/-- An event of the span is seen by a turned group only if its height is at most `μ`. -/
theorem own_flip {v : Ev} (h : (span I C u).own W D (D + 1) = [v]) (a b : ℤ) : (flip W I C u a b).own W D (D + 1) = if v.c.2 ≤ C.c₁ ∧ a < (v.turn W.X W.n).c.1 ∧ (v.turn W.X W.n).c.1 ≤ b then [v.turn W.X W.n] else [] := by
  obtain ⟨h1, h2⟩ := evs_eq h
  unfold Ind.Place.own
  show List.filter _ (evsAt W.X W.n W.es (!I.g) D (D + 1)) = _
  rw [evsAt_not, h1, List.map_singleton, List.filter_singleton]
  have : decide (Ev.InBox a b (W.n - C.c₁) (W.n - C.r₁) (v.turn W.X W.n)) = decide (v.c.2 ≤ C.c₁ ∧ a < (v.turn W.X W.n).c.1 ∧ (v.turn W.X W.n).c.1 ≤ b) := by
    rw [decide_eq_decide]; unfold Ev.InBox at h2 ⊢
    show (a < W.X + 1 - v.c.1 ∧ W.X + 1 - v.c.1 ≤ b ∧ (W.n - C.c₁ : ℤ) < W.n + 1 - v.c.2 ∧ W.n + 1 - v.c.2 ≤ W.n - C.r₁) ↔ (v.c.2 ≤ C.c₁ ∧ a < W.X + 1 - v.c.1 ∧ W.X + 1 - v.c.1 ≤ b)
    omega
  show (bif decide (Ev.InBox a b (W.n - C.c₁) (W.n - C.r₁) (v.turn W.X W.n)) then [v.turn W.X W.n] else []) = _
  rw [this, cond_eq_ite]; simp only [decide_eq_true_eq]

/-! ### The row -/

/-- The cuts of a row. -/
def cuts (cut cut' : ℕ → ℤ) (back : Bool) : ℕ → ℤ := if back then cut' else cut

/-- The groups of one row at the date `D`. -/
def RowAt (Y : Spec A) (W : Truth) (I : Ind.Place) (C : Box) (g g' : ℕ) (cut cut' : ℕ → ℤ) (u S κ₀ D : ℕ) (x : Cross A) (os : List ℕ) (back : Bool) (T : Table (Kid A)) (R : List (Kid A)) (r : ℕ → Script A) : Prop :=
  (Rep T (ar g g' back) R ∧ R.length = ar g g' back) ∧ ∀ k, k < ar g g' back → ∃ d, R[k]? = some d ∧ d.I = seat W I C cut cut' u back k ∧ Follows Y W S κ₀ (r k) (seat W I C cut cut' u back k) (famOf W I C g g' cut cut' back k) D (x.lent back k) d.st os

theorem Inv.row (h : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ D x O kl rs) (back : Bool) : RowAt Y W I C g g' cut cut' u S κ₀ D x (O.map Begin.date) back (x.kids back) (kl back) (rs back) := ⟨h.rows back, h.kids back⟩

/-- The work of a row. -/
def rowWk (W : Truth) (r : ℕ → Script A) (m : ℕ) : ℕ := ∑ k ∈ Finset.range m, wk W (r k)

theorem wk_later (r : Script A) (t : ℕ) : wk W { r with now := t } = wk W r := Script.later_work t _

/-- **A row that does not see the event.** -/
theorem RowAt.wait {back : Bool} {T : Table (Kid A)} {R : List (Kid A)} {r : ℕ → Script A} {os : List ℕ} (h : RowAt Y W I C g g' cut cut' u S κ₀ D x os back T R r) (h1 : D + 1 ≤ W.es.length) (h2 : ∀ k < ar g g' back, (seat W I C cut cut' u back k).own W D (D + 1) = []) :
    RowAt Y W I C g g' cut cut' u S κ₀ (D + 1) x os back T R (fun k => { r k with now := D + 1 }) ∧ rowWk W (fun k => ({ r k with now := D + 1 } : Script A)) (ar g g' back) = rowWk W r (ar g g' back) :=
  ⟨⟨h.1, fun k hk => by obtain ⟨d, a, b, e⟩ := h.2 k hk; exact ⟨d, a, b, e.wait h1 (h2 k hk)⟩⟩, Finset.sum_congr rfl fun k _ => wk_later _ _⟩

/-- **The group of the slot gets the event.** -/
theorem send_spec (h : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ D x O kl rs) (E : Env Y W I C g g' cut cut' M' u now V S κ₀ K) (hD : D + 1 ≤ W.es.length) {nn : ℕ} (hn' : c ≤ nn) (hκ₀ : ap nn + tp nn + κ ≤ κ₀) {back : Bool} (hn : ar g g' back ≤ nn) {w : Ev}
    (hw : ∀ k < ar g g' back, (seat W I C cut cut' u back k).own W D (D + 1) = if cuts cut cut' back k < w.c.1 ∧ w.c.1 ≤ cuts cut cut' back (k + 1) then [w] else [])
    (hm : ∀ {i m : ℕ}, i ≤ m → m ≤ ar g g' back → cuts cut cut' back i ≤ cuts cut cut' back m) (hi : cuts cut cut' back 0 < w.c.1 ∧ w.c.1 ≤ cuts cut cut' back (ar g g' back)) : let y := x.sendT back (D + 1) w
    ∃ R r, RowAt Y W I C g g' cut cut' u S κ₀ (D + 1) x (O.map Begin.date) back y.val R r ∧ y.cost + rowWk W (rs back) (ar g g' back) ≤ rowWk W r (ar g g' back) + (ap nn + 2 * tp nn) := by
  intro y
  -- the group
  obtain ⟨m, m1, m2, m3⟩ : ∃ m, m < ar g g' back ∧ cuts cut cut' back m < w.c.1 ∧ w.c.1 ≤ cuts cut cut' back (m + 1) := by
    have ex : ∃ m, w.c.1 ≤ cuts cut cut' back m := ⟨_, hi.2⟩
    have a := Nat.find_spec ex
    have b : Nat.find ex ≤ ar g g' back := Nat.find_le hi.2
    have p : Nat.find ex ≠ 0 := fun e => by rw [e] at a; omega
    refine ⟨Nat.find ex - 1, by omega, ?_, by rw [Nat.sub_add_cancel (by omega)]; exact a⟩
    have := Nat.find_min ex (m := Nat.find ex - 1) (by omega)
    omega
  have ln := (h.rows back).2
  have ed : ∀ k (hk : k < (kl back).length), ((kl back)[k]).I.b = cuts cut cut' back (k + 1) := fun k hk => by
    obtain ⟨d, a, b, -⟩ := h.kids back k (by rw [← ln]; exact hk)
    rw [List.getElem?_eq_getElem hk] at a
    rw [Option.some.inj a, b]; cases back <;> rfl
  set p : ℤ → Steps Bool := fun k => do
    let o ← (x.kids back).get k
    return match o with
      | none => true
      | some c => decide (w.c.1 ≤ c.I.b) with hp
  have har : x.arity back = ar g g' back := by cases back; exacts [h.nums.2.2.1, h.nums.2.2.2]
  have ev : ∀ i : ℤ, 0 ≤ i → i ≤ (x.arity back : ℤ) - 1 → (p i).val = decide (w.c.1 ≤ cuts cut cut' back (i.toNat + 1)) ∧ (p i).cost ≤ tp nn := fun i i1 i2 => by
    obtain ⟨a, b⟩ := (h.rows back).1.get hn (k := i.toNat) (by omega)
    have hi : i.toNat < (kl back).length := by omega
    rw [Int.toNat_of_nonneg i1, List.getElem?_eq_getElem hi] at a
    rw [Int.toNat_of_nonneg i1] at b
    exact ⟨by simp only [hp, val_bind, val_pure, a, ed], by simpa only [hp, cost_bind, cost_pure, add_zero] using b⟩
  have e : (K3.first 0 ((x.arity back : ℤ) - 1) p).val = m := by
    refine DynLIS.CubeBlock.K3.first_eq (by omega) (by omega) (fun i i1 i2 => ?_) fun i i1 i2 => ?_
    · rw [(ev i i1 (by omega)).1, decide_eq_false_iff_not, not_le]
      exact (hm (by omega) (by omega)).trans_lt m2
    · rw [(ev i (by omega) i2).1, decide_eq_true_eq]
      exact m3.trans (hm (by omega) (by omega))
  have cs := DynLIS.CubeBlock.K3.first_cost_le (N := nn) (κ := tp nn) (p := p) (lo := 0) (hi := (x.arity back : ℤ) - 1) (by omega) fun i i1 i2 => (ev i i1 i2).2
  obtain ⟨d, d1, d2, d3⟩ := h.kids back m m1
  obtain ⟨g1, g2⟩ := (h.rows back).1.get hn (k := m) m1.le
  rw [d1] at g1
  have op : ∀ π ∈ O.map Begin.date, π ≤ D := fun π hπ => by obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hπ; exact (h.past o ho).2
  have rt : ∀ π ∈ O.map Begin.date, (x.lent back m).Right (famOf W I C g g' cut cut' back m) W (seat W I C cut cut' u back m) κ₀ π := fun π hπ => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hπ
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
    exact E.lent_right (u := u) h.book hn' hj (h.pages _ (List.getElem_mem hj)) ⟨h.ends.1, h.ends.2.1, h.grid.2⟩ hκ₀ m1
  obtain ⟨f1, f2⟩ := d3.event hD (by rw [hw m m1, if_pos ⟨m2, m3⟩]) op rt
  set a := A.act (x.lent back m) d.st (D + 1) (.event w) with ha
  obtain ⟨t1, t2⟩ := (h.rows back).1.set hn (k := m) (by rw [ln]; exact m1) (⟨d.I, a.val⟩ : Kid A)
  set G : ℤ → Steps (Table (Kid A)) := fun k => do
    let o ← (x.kids back).get k
    match o with
    | none => return x.kids back
    | some c => do
      let s ← A.act (x.lent back k.toNat) c.st (D + 1) (.event w)
      (x.kids back).put k ⟨c.I, s⟩ with hG
  have ey : y = (K3.first 0 ((x.arity back : ℤ) - 1) p) >>= G := rfl
  have yv : y.val = ((x.kids back).put m (⟨d.I, a.val⟩ : Kid A)).val := by
    rw [ey, val_bind, e]
    simp only [hG, val_bind, g1]; rfl
  have yc : y.cost = (K3.first 0 ((x.arity back : ℤ) - 1) p).cost + (((x.kids back).get m).cost + (a.cost + ((x.kids back).put m (⟨d.I, a.val⟩ : Kid A)).cost)) := by
    rw [ey, cost_bind, e]
    simp only [hG, cost_bind, g1]; rfl
  refine ⟨(kl back).set m ⟨d.I, a.val⟩, fun k => if k = m then (rs back m).snoc (x.lent back m) (D + 1, .event w) (D + 1) else { rs back k with now := D + 1 }, ⟨⟨by rw [yv]; exact t1, by rw [List.length_set]; exact ln⟩, fun k hk => ?_⟩, ?_⟩
  · by_cases hkm : k = m
    · subst hkm
      exact ⟨_, List.getElem?_set_self (by rw [ln]; exact hk), d2, by simpa only [↓reduceIte] using f1⟩
    · obtain ⟨d', a1, a2, a3⟩ := h.kids back k hk
      refine ⟨d', by rw [List.getElem?_set_ne (Ne.symm hkm)]; exact a1, a2, ?_⟩
      simp only [if_neg hkm]
      refine a3.wait hD ?_
      rw [hw k hk, if_neg]
      rintro ⟨q1, q2⟩
      rcases Nat.lt_or_gt_of_ne hkm with l | l
      · have := hm (i := k + 1) (m := m) l m1.le; omega
      · have := hm (i := m + 1) (m := k) l hk.le; omega
  · have s : ∀ q : ℕ → Script A, rowWk W q (ar g g' back) = wk W (q m) + ∑ k ∈ (Finset.range (ar g g' back)).erase m, wk W (q k) := fun q => (Finset.add_sum_erase _ _ (Finset.mem_range.2 m1)).symm
    rw [s (rs back), s, yc]
    have s1 : ∑ k ∈ (Finset.range (ar g g' back)).erase m, wk W (if k = m then (rs back m).snoc (x.lent back m) (D + 1, .event w) (D + 1) else { rs back k with now := D + 1 }) = ∑ k ∈ (Finset.range (ar g g' back)).erase m, wk W (rs back k) :=
      Finset.sum_congr rfl fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk)]; exact wk_later _ _
    have s2 : wk W ((rs back m).snoc (x.lent back m) (D + 1, .event w) (D + 1)) = wk W (rs back m) + a.cost := by unfold wk; rw [Script.snoc_len]; exact f2
    rw [s1]; simp only [↓reduceIte]; rw [s2]
    unfold ap; omega

end RangeLIS.Curve.Low
