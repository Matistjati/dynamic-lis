import RangeLIS.Short.LeafSlots

/-!
# Leaf units, part 6: the patch of an event on an ordinary term

**Paper (short proof):** `lem:small` ("an ordinary term: the patch of each event has a description by `≲ S` products"), `lem:signed`.

**`cuts_spec`**: `cutsT` gives `≲ S` disjoint signed rectangles; on the whole box of the term, also below the diagonal, their sum is the change of the score for the pairs `x ≤ j` and zero for the others.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf

open RangeLIS.Steps WaveLIS
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Little
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (Term band)
open RangeLIS.BelowHalf.Piece (Spot Turns Keep winOf winOf_holds rects rectOf rects_spec short_cover grew_of maskS top' step_of mask_reads top_holds)
open RangeLIS.BelowHalf.Store (Mask MaskGood)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS PM : Price} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now : ℕ}

/-- The price of `cutsT`, for one unit of `S`. -/
def cutUnit (PS PM : Price) (n : ℕ) : ℕ := (PS.unit n 0 + 1) * (2 * PM.unit n 0 + 20 + 3 * (12 * lg (5 * (n + 1) * (PS.unit n 0 + 1)) + 13) + 3 * (PM.unit n 0 + 1)) * 5 + (Log.price₂.1).unit n 0

/-- A sorted list with a least and a largest element. -/
theorem ends_sorted {l : List ℤ} {a b : ℤ} (hs : l.Pairwise (· ≤ ·)) (ha : a ∈ l) (hb : b ∈ l) (h : ∀ c ∈ l, a ≤ c ∧ c ≤ b) (d : ℤ) : l.headD d = a ∧ l.getLastD d = b := by
  cases l with
  | nil => exact absurd ha List.not_mem_nil
  | cons x l =>
    constructor
    · rcases List.mem_cons.1 ha with e | e
      · exact e.symm
      · exact le_antisymm ((List.pairwise_cons.1 hs).1 a e) (h x List.mem_cons_self).1
    · have m : (x :: l).getLastD d ∈ x :: l := by rw [List.getLastD_cons]; exact List.getLastD_mem_cons
      refine le_antisymm (h _ m).2 ?_
      have key : ∀ (l : List ℤ) (x : ℤ), (x :: l).Pairwise (· ≤ ·) → ∀ c ∈ x :: l, c ≤ l.getLastD x := by
        intro l
        induction l with
        | nil => intro x _ c hc; rw [List.mem_singleton.1 hc]; exact le_rfl
        | cons y l ih =>
          intro x hp c hc
          rw [List.getLastD_cons]
          obtain ⟨p1, p2⟩ := List.pairwise_cons.1 hp
          rcases List.mem_cons.1 hc with rfl | hc
          · exact (p1 y List.mem_cons_self).trans (ih y p2 y List.mem_cons_self)
          · exact ih y p2 c hc
      rw [List.getLastD_cons]
      exact key l x hs b hb

open Classical in
theorem cuts_spec (hK : Quick K V PL PS) (hM : MaskGood PM) (hG : Little.Given q Z act s₀ now) {o : Ordi σs} (ht : q.spot.Takes o.t) (hl : q.d ≤ o.t.l ∧ o.t.w ≤ q.e) {cur κ : ℕ} (hc : cur < now) {date : ℕ → ℕ}
    {ver : ℕ → OrdVer σs} (h : OrdIs V q o Z act s₀ cur κ date ver) {a : Bool × Point} (ha : act cur = some a) (hs : o.t.Sees a.2.2) : let r := cutsT K q o a.1 a.2
    Nice r.val ∧ r.val.length ≤ cutUnit PS PM q.n * q.S ∧ r.cost ≤ cutUnit PS PM q.n * q.S ∧
      ∀ x j, (boxOf o.t).Has x j → rectSum r.val x j = onF (fun x j => x ≤ j) (fun x j => trans (Z (cur + 1)) q.a q.b x j - trans (Z cur) q.a q.b x j) x j := by
  have hq := hG.site
  have hc0 := h.track.le
  have tr := hG.story.at_ hc0 hc ha
  have Y := hG.story.holds hc0 hc.le
  have Y' := hG.story.holds (hc0.trans (Nat.le_succ _)) hc
  obtain ⟨f1, f2⟩ := h.track.few hq (hG.life o.t le_rfl hc0 hc.le)
  obtain ⟨a₀, a1, a2⟩ := h.state o.log.size le_rfl
  have e0 : band (Z cur) o.t.l o.t.w = band (Z (date o.log.size)) o.t.l o.t.w := by rw [h.quiet hG.story hc.le hc0 le_rfl, ← h.track.size]
  rw [← e0] at a2
  have hh := hq.labels
  obtain ⟨-, -, b3, b4, b5⟩ := (hK.shorts q.spot hq.spot.scale.1).2.2 _ (winOf o.t 0) _ a₀ (band (Z (cur + 1)) o.t.l o.t.w) a.2 a.1 a2 (a1.trans_lt f1) ((winOf_holds o.t 0 _).2 hs)
    ⟨by change -(q.n : ℤ) ≤ _; have := hs.1; omega, by change _ ≤ (q.n : ℤ); have := hs.2; omega⟩ (grew_of tr Y Y' hs)
  obtain ⟨-, -, ⟨p2, p3⟩, -⟩ := (Log.price₂.2 (OrdVer σs) q.n).2 o.log date ver h.track.is
  have cov := short_cover tr Y Y' b3
  obtain ⟨r1, r2, r3⟩ := rects_spec (rectOf o.t a.2.2) ((K.shorts q.spot).event (ver o.log.size).st a.2 a.1).val.2.2 0
  have S := step_of ht tr Y Y'
  have cu := (cuts_of hM hq ht tr Y Y' b3).1
  have box : BelowHalf.Ord.Box (maskS q.spot o.t (top' a.1 (Z cur) (Z (cur + 1))) a.2) := by split_ifs at S <;> exact S.box
  have t1 := ht.low; have t2 : o.t.w ≤ q.n := ht.top; have t3 := ht.right; have t4 := ht.left; have t5 := ht.mark; have t6 := ht.site
  have inn : ∀ r ∈ (rects (fun k b => return rectOf o.t a.2.2 k b) 0 ((K.shorts q.spot).event (ver o.log.size).st a.2 a.1).val.2.2).val, r.In o.t.l o.t.h o.t.v o.t.w := fun r hr => by
    obtain ⟨⟨k, b, -, e⟩, -⟩ := (r1 r).1 hr
    cases e
    exact ⟨⟨le_max_left _ _, by simp only; omega⟩, by simp only; omega, by simp only; omega⟩
  obtain ⟨m1, m2⟩ := mask_reads hM (n := q.n) (R := o.t.l) (R' := o.t.h) (L := o.t.v) (L' := o.t.w) (rs := (rects (fun k b => return rectOf o.t a.2.2 k b) 0 ((K.shorts q.spot).event (ver o.log.size).st a.2 a.1).val.2.2).val) (by omega) t6 (by omega)
    (by omega) t5 t2 inn box cov le_rfl
  obtain ⟨_, L₁, U₁, lo, hi, dr⟩ := m1
  unfold cutsT
  simp only [val_bind, cost_bind, p2, val_mapL, cost_mapL, val_appendL, cost_appendL]
  set r := (K.shorts q.spot).event (ver o.log.size).st a.2 a.1 with hr
  set rs := (rects (fun k b => return rectOf o.t a.2.2 k b) 0 r.val.2.2) with hrs
  set D := Mask.build q.n o.t.l o.t.h o.t.v o.t.w rs.val with hD
  set us := rs.val.map (fun r : BelowHalf.Store.Rect => r.u) with hus
  set vs := rs.val.map (fun r : BelowHalf.Store.Rect => r.v) with hvs
  obtain ⟨s1, s2, s3⟩ := sortT_spec (fun x y : ℤ => decide (x ≤ y)) (o.t.v :: (o.t.w + 1) :: (us ++ vs))
  have s2' := s2 (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega) (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
  change (cutsT.sortT _ _).val.Perm _ at s1
  change (cutsT.sortT _ _).val.Pairwise _ at s2'
  have s3' : ∀ N : ℕ, _ ≤ N → (cutsT.sortT (fun x y : ℤ => decide (x ≤ y)) (o.t.v :: (o.t.w + 1) :: (us ++ vs))).cost ≤ _ := s3
  set s := cutsT.sortT (fun x y : ℤ => decide (x ≤ y)) (o.t.v :: (o.t.w + 1) :: (us ++ vs)) with hs'
  have sorted : s.val.Pairwise (· ≤ ·) := s2'.imp fun h => by simpa using h
  have mem : ∀ c, c ∈ s.val ↔ c = o.t.v ∨ c = o.t.w + 1 ∨ (∃ r ∈ rs.val, r.u = c) ∨ ∃ r ∈ rs.val, r.v = c := fun c => by
    rw [s1.mem_iff, List.mem_cons, List.mem_cons, List.mem_append, hus, hvs, List.mem_map, List.mem_map]
  have rg : ∀ c ∈ s.val, o.t.v ≤ c ∧ c ≤ o.t.w + 1 := fun c hc => by
    rcases (mem c).1 hc with rfl | rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · omega
    · omega
    · have := inn r hr; have := ((r1 r).1 hr).2; have := this.2; have := (inn r hr).2; omega
    · have := inn r hr; have := ((r1 r).1 hr).2; have := this.2; have := (inn r hr).2; omega
  obtain ⟨e1, e2⟩ := ends_sorted sorted ((mem _).2 (Or.inl rfl)) ((mem _).2 (Or.inr (Or.inl rfl))) rg (o.t.w + 1)
  obtain ⟨g1, g2, g3, g4⟩ := slots_spec (D := D.val) (e := BelowHalf.Dual.sign a.1) (rs := rs.val) (lo := lo) (hi := hi) (v := o.t.v) (w := o.t.w) (κ := PM.unit q.n 0) (fun j h1 h2 => dr.ends j ⟨by omega, by omega⟩)
    (fun x j => (cov x j).trans (dr.is_ends.mem j x)) s.val sorted rg fun r hr => ⟨Or.inr ((mem _).2 (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩)))), Or.inr ((mem _).2 (Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩))))⟩
  have ls : s.val.length = 2 * rs.val.length + 2 := by rw [s1.length_eq]; simp [hus, hvs]; omega
  have b4' : r.val.2.2.length ≤ PS.unit q.n 0 * q.S := b4
  have b5' : r.cost ≤ PS.unit q.n 0 * q.S := b5
  have S1 : 1 ≤ q.S := hq.spot.scale.1
  have S2 : q.S ≤ q.n := hq.bins.2.2
  refine ⟨g1, ?_, ?_, fun x j hx => ?_⟩
  · refine g2.trans ?_
    unfold cutUnit
    generalize PS.unit q.n 0 = A at *
    generalize PM.unit q.n 0 = B at *
    have u1 : 5 * ((A + 1) * q.S) ≤ ((A + 1) * (2 * B + 20 + 3 * (12 * lg (5 * (q.n + 1) * (A + 1)) + 13) + 3 * (B + 1)) * 5 + (Log.price₂.1).unit q.n 0) * q.S := by
      have : 5 * (A + 1) ≤ (A + 1) * (2 * B + 20 + 3 * (12 * lg (5 * (q.n + 1) * (A + 1)) + 13) + 3 * (B + 1)) * 5 := by
        rw [Nat.mul_comm 5]; exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
      calc _ = 5 * (A + 1) * q.S := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (this.trans (Nat.le_add_right _ _))
    have : (A + 1) * q.S = A * q.S + q.S := by ring
    omega
  · have lN : (o.t.v :: (o.t.w + 1) :: (us ++ vs)).length ≤ 5 * (q.n + 1) * (PS.unit q.n 0 + 1) := by
      rw [← s1.length_eq, ls]
      have : PS.unit q.n 0 * q.S ≤ PS.unit q.n 0 * q.n := Nat.mul_le_mul_left _ S2
      nlinarith
    have c3 := s3' _ lN
    rw [← s1.length_eq, ls] at c3
    rw [ls] at g3
    have lus : us.length = rs.val.length := List.length_map _
    unfold cutUnit
    generalize PS.unit q.n 0 = A at *
    generalize PM.unit q.n 0 = B at *
    generalize 12 * lg (5 * (q.n + 1) * (A + 1)) + 13 = Q at *
    generalize (Log.price₂.1).unit q.n 0 = Lp at *
    have r2' : rs.val.length ≤ A * q.S := r2.trans b4'
    have r3' : rs.cost ≤ A * q.S + 1 := by rw [r3]; omega
    generalize rs.val.length = m at *
    set X := (A + 1) * q.S with hX
    have hX' : X = A * q.S + q.S := by rw [hX]; ring
    have y1 : B * (m + 1) ≤ B * X := Nat.mul_le_mul_left _ (by omega)
    have y2 : Q * (2 * m + 2 + 1) ≤ Q * (3 * X) := Nat.mul_le_mul_left _ (by omega)
    have y3 : (B + 1) * (2 * m + 2 + 1) ≤ (B + 1) * (3 * X) := Nat.mul_le_mul_left _ (by omega)
    have y4 : ((A + 1) * (2 * B + 20 + 3 * Q + 3 * (B + 1)) * 5 + Lp) * q.S = 5 * (2 * (B * X) + 20 * X + Q * (3 * X) + (B + 1) * (3 * X)) + Lp * q.S := by rw [hX]; ring
    have y5 : Lp ≤ Lp * q.S := Nat.le_mul_of_pos_right _ S1
    rw [y4]
    have m2' : D.cost ≤ B * (m + 1) := m2
    have p3' : o.log.top.cost ≤ Lp := p3
    have := Nat.zero_le (B * X)
    rw [lus]
    omega
  · rw [g4 x j, e1, e2]
    obtain ⟨⟨x1, x2⟩, j1, j2⟩ := hx
    change o.t.v ≤ j at j1; change j ≤ o.t.w at j2
    rw [cu.value x j ⟨⟨x1, x2⟩, j1, j2⟩]
    refine if_congr ?_ rfl rfl
    have en := (dr.ends j ⟨by omega, by omega⟩).1
    have en' : (D.val.cols.ends j).val = (lo j, hi j) := en
    have : ((cutPatch false a.1 D.val).lo j).val = lo j ∧ ((cutPatch false a.1 D.val).hi j).val = hi j - 1 := by
      simp only [cutPatch, val_bind, val_pure]; rw [en']; exact ⟨rfl, rfl⟩
    change _ ↔ ((cutPatch false a.1 D.val).lo j).val ≤ x ∧ x ≤ ((cutPatch false a.1 D.val).hi j).val
    rw [this.1, this.2]
    have := (cov x j).trans (dr.is_ends.mem j x)
    constructor
    · rintro ⟨-, h⟩; have := this.1 h; omega
    · intro h; exact ⟨by omega, this.2 (by omega)⟩

end RangeLIS.Short.Leaf
