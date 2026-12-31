import RangeLIS.Curve.TLegReads
import RangeLIS.BelowHalf.SelGrid

/-!
# T3, the solver of one layer at one date: `fixedGood`

**Paper:** `lem:endpoints`.

"for `≲ 1+m+r` per layer, a raw restricted solver for that endpoint `v`": the library's `selGood` with the starts as names and the pivots as sites, one run for each pivot; the oscillations of the rows of
`C_v` sum to at most `2m` (`marks_sum`).  This is the hypothesis `Fixed.Good` of T3.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps WaveLIS
open RangeLIS.BelowHalf.Sel (Frame Family Src Osc selGood Marks legA legB marks_osc marks_sum colCount rowCount IsAnswer within)
open RangeLIS.BelowHalf.Ord (gridMat_inc column_nw)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap first_iff first_range first_cost_le last last_iff last_range last_cost_le)

/-- **The solver of one layer at an endpoint.** -/
def fixedGood : {P // FixedGood P} := by
  obtain ⟨P₀, h₀⟩ := legsReadGood
  obtain ⟨P₁, h₁⟩ := selGood
  obtain ⟨P, hP⟩ : Cheap fun n _ => P₀.unit n 0 + 4 * P₁.unit n (P₀.unit n 0 + lg n + 1) + lg n + 10 := by cheap
  refine ⟨P, fun n Z ps a b d e x₀ x₁ z₀ z₁ hZ hr0 hin hch hab hx0 hx hx1 hz hz1 hn1 hn2 hm => ?_⟩
  have hP := hP n 0
  beta_reduce at hP
  have hp : Pivots ps a b d e := ⟨hin, hch⟩
  have few := pivots_few hp hr0
  obtain ⟨g1, g2, g3⟩ := h₀ n Z ps a b d e hZ hp hab (by omega) hn1 hn2
  have hmk := pivot_marks hp
  obtain ⟨c1, c2, c3, c4⟩ := countT_spec (ps.length - 1) 1
  have eP : ∀ p : ℤ, (ps.toArray.getD p.toNat (0, 0)) = pivot ps p := fun p => by simp [pivot, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  -- the first pivot at or above a height, the last one at or below
  let lo : ℤ → Steps ℤ := fun x => DynLIS.CubeBlock.K3.first 0 ((ps.length : ℤ) - 1) fun p => return decide (x ≤ (pivot ps p).2)
  let hi : ℤ → Steps ℤ := fun j => last 0 ((ps.length : ℤ) - 1) fun p => return decide ((pivot ps p).2 ≤ j)
  have Lo : ∀ x, (0 ≤ (lo x).val ∧ (lo x).val ≤ (ps.length : ℤ) - 1 + 1) ∧ (∀ p, 0 ≤ p → p ≤ (ps.length : ℤ) - 1 → (x ≤ (pivot ps p).2 ↔ (lo x).val ≤ p)) ∧ (lo x).cost ≤ lg n + 1 := fun x => by
    refine ⟨first_range _ (by omega), fun p h1 h2 => ?_, ?_⟩
    · have up : DynLIS.CubeBlock.K3.Up 0 ((ps.length : ℤ) - 1) fun p => (return decide (x ≤ (pivot ps p).2) : Steps Bool) := fun i k i0 ik k1 h => by
        simp only [val_pure, decide_eq_true_eq] at h ⊢
        exact h.trans (hmk.nw i k ⟨i0, ik.trans k1⟩ ⟨i0.trans ik, k1⟩ ik).2
      rw [← first_iff up h1 h2]; simp
    · have := first_cost_le (N := n) (κ := 0) (p := fun p => (return decide (x ≤ (pivot ps p).2) : Steps Bool)) (lo := 0) (hi := (ps.length : ℤ) - 1) (by omega) fun _ _ _ => le_rfl
      simpa using this
  have Hi : ∀ j, (0 - 1 ≤ (hi j).val ∧ (hi j).val ≤ (ps.length : ℤ) - 1) ∧ (∀ p, 0 ≤ p → p ≤ (ps.length : ℤ) - 1 → ((pivot ps p).2 ≤ j ↔ p ≤ (hi j).val)) ∧ (hi j).cost ≤ lg n + 1 := fun j => by
    refine ⟨last_range _ (by omega), fun p h1 h2 => ?_, ?_⟩
    · have down : DynLIS.CubeBlock.K3.Down 0 ((ps.length : ℤ) - 1) fun p => (return decide ((pivot ps p).2 ≤ j) : Steps Bool) := fun i k i0 ik k1 h => by
        simp only [val_pure, decide_eq_true_eq] at h ⊢
        exact (hmk.nw i k ⟨i0, ik.trans k1⟩ ⟨i0.trans ik, k1⟩ ik).2.trans h
      rw [← last_iff down h1 h2]; simp
    · have := last_cost_le (N := n) (κ := 0) (p := fun p => (return decide ((pivot ps p).2 ≤ j) : Steps Bool)) (lo := 0) (hi := (ps.length : ℤ) - 1) (by omega) fun _ _ _ => le_rfl
      simpa using this
  -- what the program builds
  let R := legsReadT a b d e Z ps
  let S : Src := ⟨R.val.readA a b e ps.length, lo, R.val.readC a b d, fun p => return max z₀ (pivot ps p).2⟩
  let B : Frame := ⟨x₀, x₁, 0, (ps.length : ℤ) - 1, z₁⟩
  let es := (countT (ps.length - 1) 1).val
  have ev : (fixedT a b d e x₀ x₁ z₀ z₁ Z ps).val = ⟨0, (ps.length : ℤ) - 1, Nat.log 2 ps.length + 1, lo, hi, fun x j l h => do
      let o ← (RangeLIS.BelowHalf.Sel.Tree.build S B es).val.read S B x j l h
      match o with
      | none => return (0, l)
      | some v => return (v.1, v.2.1)⟩ := by
    simp only [fixedT, val_bind, val_pure, val_lenL, val_toArrayL, eP]; rfl
  have ec : (fixedT a b d e x₀ x₁ z₀ z₁ Z ps).cost = R.cost + (ps.length + 1) + (ps.length + 1) + (countT (ps.length - 1) 1).cost + (RangeLIS.BelowHalf.Sel.Tree.build S B es).cost := by
    simp only [fixedT, val_bind, cost_bind, val_pure, cost_pure, val_lenL, cost_lenL, val_toArrayL, cost_toArrayL, eP]
    show R.cost + (_ + (_ + (_ + ((RangeLIS.BelowHalf.Sel.Tree.build S B es).cost + 0)))) = _
    ring
  -- the two legs as a family
  let F := (legA Z a x₀ x₁ 0 ((ps.length : ℤ) - 1) (pivot ps))
  let M := (legB Z b 0 ((ps.length : ℤ) - 1) z₀ z₁ (pivot ps))
  have okF : ∀ x p, F.ok x p ↔ (x₀ ≤ x ∧ x ≤ x₁) ∧ (0 ≤ p ∧ p ≤ (ps.length : ℤ) - 1) ∧ (lo x).val ≤ p := fun x p => by
    simp only [F, legA, RangeLIS.BelowHalf.Ord.gridMat, Prod.le_def]
    constructor
    · rintro ⟨⟨h1, h2⟩, -, h3⟩; exact ⟨h1, h2, ((Lo x).2.1 p h2.1 h2.2).1 h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, (hmk.col p h2.1 h2.2).1, ((Lo x).2.1 p h2.1 h2.2).2 h3⟩
  have okM : ∀ p j, M.ok p j ↔ (0 ≤ p ∧ p ≤ (ps.length : ℤ) - 1) ∧ max z₀ (pivot ps p).2 ≤ j ∧ j ≤ z₁ := fun p j => by
    simp only [M, legB, RangeLIS.BelowHalf.Ord.gridMat, Prod.le_def]
    constructor
    · rintro ⟨⟨h1, h2⟩, -, h3⟩; exact ⟨h1, by omega, h2.2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega, h3⟩, (hmk.col p h1.1 h1.2).2, by omega⟩
  have fam : Family B F M (fun x => (lo x).val) fun p => max z₀ (pivot ps p).2 := {
    okF := okF
    okM := okM
    lo_mono := fun x y _ h _ => by
      by_contra h'
      have a1 := (Lo y).1; have a2 := (Lo x).1
      have := ((Lo y).2.1 (lo y).val a1.1 (by omega)).2 le_rfl
      exact h' (((Lo x).2.1 (lo y).val a1.1 (by omega)).1 (h.trans this))
    ad_mono := fun p q h1 h2 h3 => max_le_max le_rfl (hmk.nw p q ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2).2
    incF := gridMat_inc hZ.sorted (column_nw a _) hmk.nw
    incM := gridMat_inc hZ.sorted hmk.nw (column_nw b _) }
  have fits : RangeLIS.BelowHalf.Sel.Fits B (fun p => max z₀ (pivot ps p).2) n := by
    have := hp.inside _ (pivot_mem (ps := ps) (p := 0) ⟨le_rfl, by omega⟩)
    exact ⟨by show x₁ - x₀ ≤ _; omega, by show (0 : ℤ) ≤ (ps.length : ℤ) - 1; omega, by show (ps.length : ℤ) - 1 - 0 ≤ _; omega, by show z₁ - max z₀ (pivot ps 0).2 ≤ _; omega⟩
  have reads : S.Reads (P₀.unit n 0 + lg n + 1) B F M (fun x => (lo x).val) fun p => max z₀ (pivot ps p).2 := ⟨fun x p h => by
      have h' := (okF x p).1 h
      have := g2 x p h'.2.1.1 h'.2.1.2 (by omega) (((Lo x).2.1 p h'.2.1.1 h'.2.1.2).2 h'.2.2)
      exact ⟨this.1, this.2.trans (by omega)⟩, fun p j h => by
      have h' := (okM p j).1 h
      have := g3 p j h'.1.1 h'.1.2 (by omega) (by omega)
      exact ⟨this.1, this.2.trans (by omega)⟩, fun x _ _ => ⟨rfl, (Lo x).2.2.trans (by omega)⟩, fun _ _ _ => ⟨rfl, Nat.zero_le _⟩⟩
  have runs' : RangeLIS.BelowHalf.Sel.Runs B F M es := ⟨c1, fun x hx => by have := (c2 x).1 hx; show 0 < x ∧ x ≤ (ps.length : ℤ) - 1; omega, fun p j n1 m m' => by
      have := (okM _ _).1 m; have := (okM _ _).1 m'
      exact absurd ((c2 (p + 1)).2 ⟨by omega, by omega⟩) n1, fun x p n1 m m' => by
      have := (okF _ _).1 m; have := (okF _ _).1 m'
      exact absurd ((c2 (p + 1)).2 ⟨by omega, by omega⟩) n1⟩
  obtain ⟨q1, q2⟩ := h₁ n _ B S F M _ _ es _ fam fits reads runs' (marks_osc hZ.sorted hmk)
  have s := marks_sum Z hmk
  change (RangeLIS.BelowHalf.Sel.Tree.build S B es).cost ≤ P₁.unit n _ * (1 + es.length + ∑ p ∈ Finset.Ico 0 ((ps.length : ℤ) - 1), (colCount Z (pivot ps) p + rowCount Z (pivot ps) p)) at q1
  dsimp only
  rw [ev, ec]
  refine ⟨rfl, rfl, ⟨?_, ?_, fun x _ _ => ?_, fun j _ _ => ?_, fun x j l r a1 a2 a3 a4 a5 a6 a7 => ?_⟩, ?_⟩
  · show (ps.length : ℤ) - 1 - 0 < 2 ^ (Nat.log 2 ps.length + 1)
    have := Nat.lt_pow_succ_log_self (b := 2) (by omega) ps.length
    have : (ps.length : ℤ) < 2 ^ (Nat.log 2 ps.length + 1) := by exact_mod_cast this
    omega
  · show Nat.log 2 ps.length + 1 ≤ lg n + 1
    have := Nat.log_mono_right (b := 2) (show ps.length ≤ n + 2 by omega)
    unfold lg; omega
  · exact ⟨(Lo x).1, (Lo x).2.1, (Lo x).2.2.trans (by omega)⟩
  · exact ⟨(Hi j).1, (Hi j).2.1, (Hi j).2.2.trans (by omega)⟩
  · change (lo x).val ≤ l at a5
    change r ≤ (hi j).val at a7
    have l0 := (Lo x).1.1; have r1 := (Hi j).1.2
    obtain ⟨⟨w1, w2⟩, -⟩ := q2 x j l r a1 a2 a4
    -- every pivot of the interval has both legs
    have ok : ∀ q, l ≤ q → q ≤ r → (within (RangeLIS.BelowHalf.Ord.offer F M x) l r).ok j q := fun q h1 h2 =>
      ⟨⟨trivial, h1, h2⟩, (okF x q).2 ⟨⟨a1, a2⟩, by omega, by omega⟩, (okM q j).2 ⟨by omega, max_le a3 (((Hi j).2.1 q (by omega) (by omega)).2 (by omega)), a4⟩⟩
    show Peak _ l r (do let o ← (RangeLIS.BelowHalf.Sel.Tree.build S B es).val.read S B x j l r; match o with
      | none => return (0, l)
      | some v => return (v.1, v.2.1) : Steps (ℤ × ℤ)).val ∧ (do let o ← (RangeLIS.BelowHalf.Sel.Tree.build S B es).val.read S B x j l r; match o with
      | none => return (0, l)
      | some v => return (v.1, v.2.1) : Steps (ℤ × ℤ)).cost ≤ _
    simp only [val_bind, cost_bind]
    generalize (RangeLIS.BelowHalf.Sel.Tree.build S B es).val.read S B x j l r = o at w1 w2 ⊢
    match hv : o.val with
    | none => rw [hv] at w1; exact absurd (ok l le_rfl a6) (w1 l)
    | some (v, l', g) =>
      rw [hv] at w1
      obtain ⟨⟨z, z1, z2⟩, ⟨y1, y2⟩, -⟩ := w1
      have yv : F.val x l' + M.val l' j = v := by
        rw [← z2]; exact le_antisymm (z1.2 _ y1.1) (y1.2 _ z1.1)
      refine ⟨⟨y1.1.1.2, yv.symm, fun q h1 h2 => ?_, fun q h1 h2 => ?_⟩, by simp only [cost_pure]; omega⟩
      · show score Z (a, x) (pivot ps q) + score Z (pivot ps q) (b, j) ≤ v
        rw [← yv]; exact y1.2 q (ok q h1 h2)
      · show score Z (a, x) (pivot ps q) + score Z (pivot ps q) (b, j) < v
        change q < l' at h2
        have h3 := ok q h1 (by have := y1.1.1.2.2; omega)
        rw [← yv]
        refine lt_of_le_of_ne (y1.2 q h3) fun e => ?_
        have := y2 q ⟨h3, fun w hw => (y1.2 w hw).trans e.ge⟩
        omega
  · rw [c4]
    change es.length = _ at c3
    rw [c3] at q1
    set u := P₁.unit n (P₀.unit n 0 + lg n + 1)
    have k : (P₀.unit n 0 + 4 * u + lg n + 10) * (Z.length + ps.length + 1) ≤ P.unit n 0 * (Z.length + ps.length + 1) := Nat.mul_le_mul_right _ hP
    have k' : (P₀.unit n 0 + 4 * u + lg n + 10) * (Z.length + ps.length + 1) = P₀.unit n 0 * (Z.length + ps.length + 1) + u * (4 * (Z.length + ps.length + 1)) + lg n * (Z.length + ps.length + 1) + 10 * (Z.length + ps.length + 1) := by ring
    have k'' : u * (1 + (ps.length - 1) + ∑ p ∈ Finset.Ico 0 ((ps.length : ℤ) - 1), (colCount Z (pivot ps) p + rowCount Z (pivot ps) p)) ≤ u * (4 * (Z.length + ps.length + 1)) := Nat.mul_le_mul_left _ (by omega)
    have g1' : R.cost ≤ P₀.unit n 0 * (Z.length + ps.length + 1) := g1
    omega

end RangeLIS.Curve
