import RangeLIS.Curve.BHighIs
import RangeLIS.Curve.TFixed

/-!
# B4, a high cell: the birth of a layer

**Paper:** `lem:small`, `lem:small-lists`.

* `layer_rim`: the pivots of a drawn layer in the words of paper 2.
* `leg_scale`: "`k` the least nonnegative integer for which `Λ ≤ 800·2^k S`": then `(r + 1) (1 + 2 ^ k) S ≲ m`.
* **`lay_build`**: one layer, `≲ 1 + m`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K5 (first_does last_does)
open DynLIS.CubeBlock.K3 (Cheap)
open RangeLIS.BelowHalf (Term band mem_band layer layer_anti layer_rising layer_apart layer_size mem_layer layersS sorted_band)
open RangeLIS.BelowHalf.Piece (Spot Keep winOf winOf_pts Rim mark mark_mem score_band mem_layers)
open RangeLIS.BelowHalf.Meet (Mat)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS PE PF : Price} {q : Site} {t : Term} {l : Lay} {Y : List Point} {k : ℕ}

/-- **A drawn layer is a rim.** -/
theorem layer_rim (hY : q.spot.Holds Y) (t : Term) {B H r : ℕ} {ps : Array Point} (h : ps.toList = layer B H (band Y t.l t.w) r) : Rim q.spot t ps := by
  have hS := sorted_band hY.sorted t.l t.w
  refine ⟨fun p h1 h2 => ?_, by rw [h]; exact layer_anti hS r, fun p hp p' hp' => by rw [h] at hp hp'; exact layer_apart hS hp hp'⟩
  have m := (mark_mem h1 h2).1
  rw [h] at m
  have m := mem_band.1 (mem_layer.1 m).2.1
  exact ⟨(hY.inside _ m.1).1, m.2⟩

/-- **The price of a leg index**, for any number `M` of bins and a longest chain `H ≥ S / 2`. -/
theorem leg_scale {M S H m r k : ℕ} (h1 : S ≤ 2 * H) (h2 : H ≤ m) (h3 : r * H ≤ M * m) (hk : k = 0 ∨ 800 * S * 2 ^ (k - 1) < H) : (r + 1) * (1 + 2 ^ k) * S ≤ 4 * (M + 1) * m := by
  have a : (1 + 2 ^ k) * S ≤ 4 * H := by
    rcases hk with rfl | hk
    · rw [pow_zero]; omega
    · cases k with
      | zero => rw [pow_zero]; omega
      | succ k =>
        rw [Nat.add_sub_cancel] at hk
        have e : (1 + 2 ^ (k + 1)) * S = S + 2 * (S * 2 ^ k) := by ring
        have e' : 800 * S * 2 ^ k = 800 * (S * 2 ^ k) := by ring
        rw [e]; rw [e'] at hk; omega
  calc _ = (r + 1) * ((1 + 2 ^ k) * S) := by ring
    _ ≤ (r + 1) * (4 * H) := Nat.mul_le_mul_left _ a
    _ = 4 * (r * H + H) := by ring
    _ ≤ 4 * (M * m + m) := Nat.mul_le_mul_left _ (Nat.add_le_add h3 h2)
    _ = _ := by ring

/-- The solver of T3 looks at eligible pivots only. -/
theorem fixed_congr {L : Fixed} {ht : ℤ → ℤ} {x₀ x₁ z₀ z₁ : ℤ} {A C A' C' : Mat} {κ κ' n : ℕ} (h : L.Good ht x₀ x₁ z₀ z₁ A C κ n) (hκ : κ ≤ κ')
    (hA : ∀ x p, x₀ ≤ x → x ≤ x₁ → L.p₀ ≤ p → p ≤ L.p₁ → x ≤ ht p → A' x p = A x p) (hC : ∀ p j, z₀ ≤ j → j ≤ z₁ → L.p₀ ≤ p → p ≤ L.p₁ → ht p ≤ j → C' p j = C p j) : L.Good ht x₀ x₁ z₀ z₁ A' C' κ' n where
  axis := h.axis
  depth := h.depth
  lo x h1 h2 := let ⟨a, b, c⟩ := h.lo x h1 h2; ⟨a, b, c.trans hκ⟩
  hi j h1 h2 := let ⟨a, b, c⟩ := h.hi j h1 h2; ⟨a, b, c.trans hκ⟩
  ask x j l r h1 h2 h3 h4 h5 h6 h7 := by
    obtain ⟨a, b, -⟩ := h.lo x h1 h2
    obtain ⟨a', b', -⟩ := h.hi j h3 h4
    obtain ⟨p, c⟩ := h.ask x j l r h1 h2 h3 h4 h5 h6 h7
    exact ⟨p.congr fun u u1 u2 => by rw [hA x u h1 h2 (by omega) (by omega) ((b u (by omega) (by omega)).2 (by omega)), hC u j h3 h4 (by omega) (by omega) ((b' u (by omega) (by omega)).2 (by omega))], c.trans hκ⟩

/-- **The solver of T3 for the points of a span.** -/
theorem lay_fixed (hF : FixedGood PF) (hq : q.Good) (hY : q.spot.Holds Y) (ht : (t.l ≤ t.h ∧ t.v ≤ t.w ∧ t.l ≤ t.v ∧ t.h ≤ t.w) ∧ q.d ≤ t.l ∧ t.w ≤ q.e) {P : List Point} (h0 : 0 < P.length) (hP : ∀ p ∈ P, (q.a ≤ p.1 ∧ p.1 ≤ q.b) ∧ t.Sees p.2)
    (hs : P.Pairwise fun p r => r.1 < p.1 ∧ p.2 < r.2) (hl : l.ps = P.toArray) : let L := fixedT q.a q.b t.l t.w t.l t.h t.v t.w (band Y t.l t.w) P
    (L.val.p₀ = 0 ∧ L.val.p₁ = l.last) ∧ L.val.Good l.ht t.l t.h t.v t.w (l.one q t Y) (l.two q t Y) (PF.unit q.n 0) q.n ∧ L.cost ≤ PF.unit q.n 0 * ((band Y t.l t.w).length + P.length + 1) := by
  obtain ⟨⟨t1, t2, t3, t4⟩, t5, t6⟩ := ht
  have hh := hq.labels
  have pts : Pts (band Y t.l t.w) q.a q.b t.l t.w := ⟨sorted_band hY.sorted _ _, hY.heights.sublist (List.filter_sublist.map _), fun c hc => let m := mem_band.1 hc; ⟨(hY.inside c m.1).1, m.2⟩⟩
  obtain ⟨a1, a2, a3, a4⟩ := hF q.n (band Y t.l t.w) P q.a q.b t.l t.w t.l t.h t.v t.w pts h0 (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1.le, (hP p hp).2.2⟩) hs hq.slab.1 le_rfl t1 t4 t2 le_rfl hq.slab.2 (by omega)
    ((List.length_filter_le _ _).trans hY.size)
  have pt : ∀ p, l.pt p = P.getD p.toNat (0, 0) := fun p => by unfold Lay.pt; rw [hl]; simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have eh : l.ht = fun p => (P.getD p.toNat (0, 0)).2 := by funext p; exact congrArg Prod.snd (pt p)
  refine ⟨⟨a1, by rw [a2]; unfold Lay.last; rw [hl, List.size_toArray]⟩, ?_, a4⟩
  rw [eh]
  refine fixed_congr a3 le_rfl (fun x p h1 h2 h3 h4 h5 => ?_) fun p j h1 h2 h3 h4 h5 => ?_
  · unfold Lay.one legFirst; rw [pt, if_pos h5]
  · unfold Lay.two legSecond; rw [pt, if_pos h5]

/-- The price of one layer at the birth, for `M` bins. -/
def birthPrice (PL PE PF : Price) : {P : Price // ∀ n, 4 * (lg n * 1 + 1) + 5 * PL.unit n 0 + 2 * PF.unit n 0 + 4 * (PE.unit n (PL.unit n 0 + 1) + 9) + 2 ≤ P.unit n 0 ∧ PF.unit n 0 ≤ P.unit n 0} := by
  obtain ⟨Q, hQ⟩ : Cheap fun n _ => 4 * (lg n * 1 + 1) + 5 * PL.unit n 0 + 2 * PF.unit n 0 + 4 * (PE.unit n (PL.unit n 0 + 1) + 9) + 2 := by cheap
  exact ⟨Q, fun n => by have := hQ n 0; beta_reduce at this; exact ⟨by omega, by omega⟩⟩

/-- **The birth of one layer** `P`, not empty; `H` the longest chain of the span. -/
theorem lay_build (hK : Quick K V PL PS) (hE : EdgeTreeGood PE) (hF : FixedGood PF) (hq : q.Good) (hY : q.spot.Holds Y) {e : Item} (he : TermIn q Y e) (hH : q.S ≤ 2 * DynLIS.lis (e.pts.map Prod.snd)) {P : List Point} (h0 : P ≠ [])
    {r : ℕ} (hP : P = layer q.M (DynLIS.lis (e.pts.map Prod.snd)) e.pts r) (hk : DynLIS.lis (e.pts.map Prod.snd) ≤ 800 * q.S * 2 ^ k ∧ (k = 0 ∨ 800 * q.S * 2 ^ (k - 1) < DynLIS.lis (e.pts.map Prod.snd))) :
    let R := layBuildT K q e k P
    LayIs q e.term Y k R.val.1 ((birthPrice PL PE PF).1.unit q.n 0) ∧ VerIs K V q e.term k R.val.1 Y 0 R.val.2 ∧ R.cost ≤ (birthPrice PL PE PF).1.unit q.n 0 * ((q.M + 1) * (e.pts.length + 1)) := by
  obtain ⟨w1, w2⟩ := (birthPrice PL PE PF).2 q.n
  obtain ⟨id, t, pts⟩ := e
  have ep : pts = band Y t.l t.w := he.pts
  subst ep
  dsimp only at hH hP hk ⊢
  set W := band Y t.l t.w with hW
  set H := DynLIS.lis (W.map Prod.snd) with hHd
  have hS : Sorted W := sorted_band hY.sorted _ _
  have hd : (W.map Prod.snd).Nodup := hY.heights.sublist (List.filter_sublist.map _)
  have hn : W.length ≤ q.n := (List.length_filter_le _ _).trans hY.size
  have hHm : H ≤ W.length := (DynLIS.lis_le_length _).trans (by rw [List.length_map])
  have hh := hq.labels
  obtain ⟨t1, t2, t3, t4⟩ : t.l ≤ t.h ∧ t.v ≤ t.w ∧ t.l ≤ t.v ∧ t.h ≤ t.w := he.site
  obtain ⟨t5, t6⟩ : q.d ≤ t.l ∧ t.w ≤ q.e := he.labels
  have h0' : 0 < P.length := List.length_pos_iff.2 h0
  have thin : P.length * H ≤ q.M * W.length := by rw [hP]; exact layer_size _ _ _ _
  have mem : ∀ p ∈ P, p ∈ Y ∧ t.Sees p.2 := fun p hp => by rw [hP] at hp; exact mem_band.1 (mem_layer.1 hp).2.1
  have few : P.length ≤ W.length := by
    have s : P.Nodup := by
      rw [hP]; exact (layer_anti hS r).imp fun h e => by rw [e] at h; exact absurd h.1 (lt_irrefl _)
    refine (List.Nodup.subperm s fun p hp => ?_).length_le
    rw [hP] at hp; exact (mem_layer.1 hp).2.1
  have wide := leg_scale (M := q.M) (S := q.S) (k := k) hH hHm thin hk.2
  have hS1 : 1 ≤ q.S := hq.spot.scale.1
  have strict : P.Pairwise fun p r => r.1 < p.1 ∧ p.2 < r.2 := by rw [hP]; exact layer_rising hS hd r
  have rim : Rim q.spot t P.toArray := layer_rim hY t (ps := P.toArray) (by rw [← hP])
  -- the ends
  have size : ((P.toArray.size : ℤ) - 1) - 0 ≤ (q.n : ℤ) := by rw [List.size_toArray]; omega
  have low : (0 : ℤ) ≤ (P.toArray.size : ℤ) - 1 + 1 := by omega
  let h : ℤ → ℤ := fun p => (P.toArray.getD p.toNat (0, 0)).2
  have mono : ∀ i j : ℤ, 0 ≤ i → i ≤ j → j ≤ (P.toArray.size : ℤ) - 1 → h i ≤ h j := fun i j a b c => (rim.marks.nw i j ⟨a, b.trans c⟩ ⟨a.trans b, c⟩ b).2
  have up := fun y : ℤ => first_does (p := fun p => (return decide (y ≤ h p) : Steps Bool)) (κ := 0) (N := q.n) (G := fun p => y ≤ h p) size low (fun i _ _ => ⟨by simp, le_rfl⟩) fun i j a b c d => d.trans (mono i j a b c)
  have down := fun y : ℤ => last_does (p := fun p => (return decide (h p ≤ y) : Steps Bool)) (κ := 0) (N := q.n) (G := fun p => h p ≤ y) size low (fun i _ _ => ⟨by simp, le_rfl⟩) fun i j a b c d => (mono i j a b c).trans d
  obtain ⟨⟨u1, -, u3⟩, u4⟩ := up t.l
  obtain ⟨⟨v1, -, v3⟩, v4⟩ := up t.h
  obtain ⟨⟨-, x2, x3⟩, x4⟩ := down t.v
  obtain ⟨⟨-, y2, y3⟩, y4⟩ := down t.w
  -- the solver of T3
  set F := fixedT q.a q.b t.l t.w t.l t.h t.v t.w W P with hFd
  -- the legs
  have w := winOf_pts hY t k
  obtain ⟨b1, b2⟩ := (hK.legs q.spot hq.spot.scale.1).2.1 (winOf t k) W P hS ⟨hq.slab.1, hq.slab.2, fun z hz _ _ => by have := (mem_band.1 hz).2; exact ⟨show -(q.n : ℤ) ≤ z.2 by omega, show z.2 ≤ (q.n : ℤ) by omega⟩⟩ (by
      unfold DynLIS.CubeBlock.Low; rw [w]; exact hk.1.trans (le_of_eq (show 800 * q.S * 2 ^ k = 800 * (q.S * 2 ^ k) by ring)))
    (by rw [hP]; exact (layer_anti hS r).imp fun h => ⟨h.2, h.1⟩) (fun p hp => by rw [w]; exact mem_band.2 (mem p hp)) (by rw [w]; exact hn)
  rw [w] at b1 b2
  set st := (K.legs q.spot).build (winOf t k) W P with hst
  set l : Lay := ⟨P.toArray, (DynLIS.CubeBlock.K3.first 0 ((P.toArray.size : ℤ) - 1) fun p => return decide (t.l ≤ h p)).val, (DynLIS.CubeBlock.K3.first 0 ((P.toArray.size : ℤ) - 1) fun p => return decide (t.h ≤ h p)).val,
    (DynLIS.CubeBlock.K3.last 0 ((P.toArray.size : ℤ) - 1) fun p => return decide (h p ≤ t.v)).val, (DynLIS.CubeBlock.K3.last 0 ((P.toArray.size : ℤ) - 1) fun p => return decide (h p ≤ t.w)).val, F.val⟩ with hl
  have fx := lay_fixed (l := l) hF hq hY ⟨⟨t1, t2, t3, t4⟩, t5, t6⟩ h0' (fun p hp => ⟨let i := (hY.inside p (mem p hp).1).1; ⟨le_of_lt i.1, i.2⟩, (mem p hp).2⟩) strict rfl
  have ends_ok : ∀ s p, 0 ≤ p → p ≤ l.last → (ends (boxOf t) false s ≤ l.ht p ↔ l.end_ false s ≤ p) ∧ (l.ht p ≤ ends (boxOf t) true s ↔ p ≤ l.end_ true s) := fun s p h1 h2 => by
    cases s
    · exact ⟨(u3 p h1 h2).symm, (x3 p h1 h2).symm⟩
    · exact ⟨(v3 p h1 h2).symm, (y3 p h1 h2).symm⟩
  have bnd : ∀ s, 0 ≤ l.end_ false s ∧ l.end_ true s ≤ l.last := fun s => by cases s; exacts [⟨u1, x2⟩, ⟨v1, y2⟩]
  have b1' : V.legs q.spot st.val (winOf t k) (band Y t.l t.w) l.ps.toList 0 := b1
  have dts : Sorted W ∧ (W.map Prod.snd).Nodup := ⟨hS, hd⟩
  have sl := hq.slope; have sl' := hq.labels
  have tr := tree_cost hE (n := q.n) st.val (read_one hK hq rim b1') (read_two hK hq rim b1') (first_rising hS hd (lay_marks (l := l) rim) (by omega) _ _) (second_rising hS hd (lay_marks (l := l) rim) (by omega) _ _) ⟨t1, t2⟩
    ⟨by omega, by omega, by unfold Lay.last; rw [hl]; simp only [List.size_toArray]; omega⟩ bnd
  have sz : l.ps.size = P.length := by rw [hl]; exact List.size_toArray
  refine ⟨⟨rim, by rw [List.size_toArray]; exact h0', show l.ps.size ≤ q.n by omega, strict, mem, by rw [List.size_toArray]; exact thin, by rw [List.size_toArray]; exact wide, ends_ok, bnd, fx.1, fixed_congr fx.2.1 w2 (fun _ _ _ _ _ _ _ => rfl) fun _ _ _ _ _ _ _ => rfl⟩,
    ⟨⟨0, le_rfl, b1'⟩, fun a s => by cases a <;> cases s <;> rfl⟩, ?_⟩
  have ver : (layVerT K q t l st.val [] [] none none).cost ≤ 4 * ((PE.unit q.n (PL.unit q.n 0 + 1) + 9) * (P.length + 1)) := by
    have a := tr false false; have b := tr false true; have c := tr true false; have d := tr true true
    rw [sz] at a b c d
    simp only [layVerT, cost_bind, cost_pure]
    omega
  have tot : (layBuildT K q ⟨id, t, W⟩ k P).cost = P.length + 1 + ((DynLIS.CubeBlock.K3.first 0 ((P.toArray.size : ℤ) - 1) fun p => return decide (t.l ≤ h p)).cost + ((DynLIS.CubeBlock.K3.first 0 ((P.toArray.size : ℤ) - 1) fun p => return decide (t.h ≤ h p)).cost +
      ((DynLIS.CubeBlock.K3.last 0 ((P.toArray.size : ℤ) - 1) fun p => return decide (h p ≤ t.v)).cost + ((DynLIS.CubeBlock.K3.last 0 ((P.toArray.size : ℤ) - 1) fun p => return decide (h p ≤ t.w)).cost +
      (F.cost + (st.cost + ((layVerT K q t l st.val [] [] none none).cost + 0))))))) := rfl
  rw [tot]
  have f3 : F.cost ≤ PF.unit q.n 0 * (W.length + P.length + 1) := fx.2.2
  have f4 : st.cost ≤ PL.unit q.n 0 * (W.length + (P.length + 1) * (1 + 2 ^ k)) := b2
  have f5 : (P.length + 1) * (1 + 2 ^ k) ≤ 4 * (q.M + 1) * W.length := (Nat.le_mul_of_pos_right _ hS1).trans wide
  generalize hA : (q.M + 1) * (W.length + 1) = A
  have a1 : W.length + 1 ≤ A := by rw [← hA]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have a2 : 4 * (q.M + 1) * W.length ≤ 4 * A := by rw [← hA, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have g3 : F.cost ≤ 2 * (PF.unit q.n 0 * A) := f3.trans ((Nat.mul_le_mul_left _ (show _ ≤ 2 * A by omega)).trans (le_of_eq (by ring)))
  have g4 : st.cost ≤ 5 * (PL.unit q.n 0 * A) := f4.trans ((Nat.mul_le_mul_left _ (show _ ≤ 5 * A by omega)).trans (le_of_eq (by ring)))
  have g5 : 4 * ((PE.unit q.n (PL.unit q.n 0 + 1) + 9) * (P.length + 1)) ≤ 4 * ((PE.unit q.n (PL.unit q.n 0 + 1) + 9) * A) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have g6 : lg q.n * 1 + 1 ≤ (lg q.n * 1 + 1) * A := Nat.le_mul_of_pos_right _ (by omega)
  have g7 := Nat.mul_le_mul_right A w1
  have e7 : (4 * (lg q.n * 1 + 1) + 5 * PL.unit q.n 0 + 2 * PF.unit q.n 0 + 4 * (PE.unit q.n (PL.unit q.n 0 + 1) + 9) + 2) * A =
      4 * ((lg q.n * 1 + 1) * A) + 5 * (PL.unit q.n 0 * A) + 2 * (PF.unit q.n 0 * A) + 4 * ((PE.unit q.n (PL.unit q.n 0 + 1) + 9) * A) + 2 * A := by ring
  rw [e7] at g7
  omega

end RangeLIS.Curve.Little
