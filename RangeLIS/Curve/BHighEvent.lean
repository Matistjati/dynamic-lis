import RangeLIS.Curve.BHighIs

/-!
# B4, a high cell: one event of one layer

**Paper:** `lem:small`, `lem:small-lists`.

"At every such event it gives the signed interval changes for each pivot on both legs.  Form the R1 indices of R5 for that one event, and install the edge solvers of T2 at that date."

**`lay_event`**: the new version, `≲ S`.  The numbers: `(r + 1) (1 + 2 ^ k) S ≲ m` from the birth, and `m ≤ 2 S²`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)
open RangeLIS.BelowHalf (Term band)
open RangeLIS.BelowHalf.Piece (Turns Keep winOf winOf_holds Rim maskA maskB top' top_holds grew_of told_of rects rectOne rectTwo rects_spec Heard)
open RangeLIS.BelowHalf.Dual (sign)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS PE PR : Price} {q : Site} {t : Term} {l : Lay} {Y Y' : List Point} {z : Point} {up : Bool} {k a κ : ℕ}

/-- The price of one event of one layer, for `M` bins. -/
def stepPrice (PL PE PR : Price) : {P : Price // ∀ n, 20 + 2 * PL.unit n 0 + 2 * (twice PR).1.unit n 0 + 4 * (PE.unit n (PL.unit n 0 + 1) + 9) ≤ P.unit n 0 ∧ (twice PR).1.unit n 0 ≤ P.unit n 0} := by
  obtain ⟨Q, hQ⟩ : Cheap fun n _ => 20 + 2 * PL.unit n 0 + 2 * (twice PR).1.unit n 0 + 4 * (PE.unit n (PL.unit n 0 + 1) + 9) := by cheap
  exact ⟨Q, fun n => by have := hQ n 0; beta_reduce at this; exact ⟨by omega, by omega⟩⟩

/-- `r + 1 ≲ S` and the price of a report. -/
theorem lay_small {Z₀ : List Point} (hl : LayIs q t Z₀ k l κ) (hS : 1 ≤ q.S) (hm : (band Z₀ t.l t.w).length ≤ 2 * q.S ^ 2) : (l.ps.size + 1) * (1 + 2 ^ k) ≤ 8 * (q.M + 1) * q.S ∧ l.ps.size + 1 ≤ 8 * (q.M + 1) * q.S := by
  have a := hl.wide
  have b : (l.ps.size + 1) * (1 + 2 ^ k) * q.S ≤ 8 * (q.M + 1) * q.S * q.S := a.trans (by calc
    _ ≤ 4 * (q.M + 1) * (2 * q.S ^ 2) := Nat.mul_le_mul_left _ hm
    _ = _ := by ring)
  have c := Nat.le_of_mul_le_mul_right b hS
  exact ⟨c, (Nat.le_mul_of_pos_right _ (by positivity)).trans c⟩

/-- **One event of one layer.** -/
theorem lay_event (hK : Quick K V PL PS) (hE : EdgeTreeGood PE) (hR : RectGood PR) (hq : q.Good) (ht : q.spot.Takes t) (hs : t.Sees z.2) {Z₀ : List Point} (hl : LayIs q t Z₀ k l κ) (hm : (band Z₀ t.l t.w).length ≤ 2 * q.S ^ 2)
    (h : Turns up z Y Y') (hY : q.spot.Holds Y) (hY' : q.spot.Holds Y') {v : LayVer σl} (hv : VerIs K V q t k l Y a v) (ha : a < q.S) : let r := layEventT K q t up z l v
    VerIs K V q t k l Y' (a + 1) r.val ∧ StepIs q t l Y Y' up z r.val ((stepPrice PL PE PR).1.unit q.n 0) ∧ r.cost ≤ (stepPrice PL PE PR).1.unit q.n 0 * (8 * (q.M + 1) * q.S) := by
  obtain ⟨w1, w2⟩ := (stepPrice PL PE PR).2 q.n
  have hS := hq.spot.scale.1
  obtain ⟨s1, s2⟩ := lay_small hl hS hm
  have hr := hl.rim
  have hh := hq.labels
  have hW := (top_holds (up := up) hY hY').sorted
  have z1 : q.d ≤ z.2 ∧ z.2 ≤ q.e := by have := (hY.inside z); have := (hY'.inside z); cases up with
    | true => exact (hY'.inside z h.1).2 |> fun x => ⟨x.1.le, x.2⟩
    | false => exact (hY.inside z h.1).2 |> fun x => ⟨x.1.le, x.2⟩
  obtain ⟨b, hb, h1⟩ := hv.legs
  obtain ⟨-, g2, g3, g4, g5⟩ := (hK.legs q.spot hS).2.2 _ (winOf t k) _ _ b (band Y' t.l t.w) z up h1 (hb.trans_lt ha) ((winOf_holds t k _).2 hs) ⟨show -(q.n : ℤ) ≤ z.2 by omega, show z.2 ≤ (q.n : ℤ) by omega⟩ (grew_of h hY hY' hs)
  set o := (K.legs q.spot).event v.st z up with ho
  have heard : Heard q.spot t l.ps (top' up Y Y') z o.val.2.2 := told_of hr h hY hY' g3 g4
  have t1 := told_one hW heard (sign up)
  have t2 := told_two hW heard (sign up)
  obtain ⟨r1, r2, r3⟩ := BelowHalf.Piece.rects_spec (rectOne t l.ps) o.val.2.2 0
  obtain ⟨c1, c2, c3⟩ := BelowHalf.Piece.rects_spec (rectTwo t l.ps) o.val.2.2 0
  have len : o.val.2.2.length = l.ps.size := by rw [g3]; exact Array.length_toList
  set A := rects (fun p x => return rectOne t l.ps p x) 0 o.val.2.2 with hA
  set C := rects (fun p x => return rectTwo t l.ps p x) 0 o.val.2.2 with hC
  rw [len] at r2 r3 c2 c3
  set VA : List Shift := A.val.map fun R => ((R.u, R.a, R.b - 1, sign up) : Shift) with hVA
  set VC : List Shift := C.val.map fun R => ((R.a, R.u, R.v - 1, sign up) : Shift) with hVC
  have sA : ∀ w ∈ VA, w.2.1 ≤ w.2.2.1 ∧ w.2.2.2 = sign up := fun w hw => by
    obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hw
    have := ((r1 R).1 hR).2; exact ⟨by simp only; omega, rfl⟩
  have sC : ∀ w ∈ VC, w.2.1 ≤ w.2.2.1 ∧ w.2.2.2 = sign up := fun w hw => by
    obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hw
    have := ((c1 R).1 hR).2; exact ⟨by simp only; omega, rfl⟩
  classical
  have sum1 : ∀ x p, (full t.l t.h 0 l.last).Feas x p → l.one q t Y' x p = l.one q t Y x p + nameLine VA p x := fun x p f => by
    obtain ⟨f1, f2⟩ := feas_full.1 f
    rw [one_turn hr h hY hY' f1 f2, told_line (r := l.ps.size) (m := fun p x => maskA q.spot t l.ps (top' up Y Y') z x p) t1.sorted (fun w hw => (sA w hw).2) p x, if_congr (t1.mem p x) rfl rfl]
  have sum2 : ∀ p j, (full 0 l.last t.v t.w).Feas p j → l.two q t Y' p j = l.two q t Y p j + nameLine VC p j := fun p j f => by
    obtain ⟨f1, f2⟩ := feas_full.1 f
    rw [two_turn hr h hY hY' f1 f2, told_line (r := l.ps.size) (m := fun p j => maskB q.spot t l.ps (top' up Y Y') z p j) t2.sorted (fun w hw => (sC w hw).2) p j, if_congr (t2.mem p j) rfl rfl]
  have few := hl.few
  have pos := hl.some
  have q1 := ht.low; have q2 : t.w ≤ q.n := ht.top; have q3 : t.v ≤ t.w := ht.mark; have q5 := ht.right; have q4 := ht.left; have q6 := ht.site
  have la : 0 ≤ l.last ∧ l.last - 0 ≤ q.n := by unfold Lay.last; omega
  have big : ∀ m, m ≤ l.ps.size → PR.unit (q.n + m) 0 ≤ (twice PR).1.unit q.n 0 := fun m hm => (twice PR).2 _ _ (by omega)
  have lA : (rectsA VA).val.length ≤ l.ps.size := by simp only [rectsA, val_mapL, List.length_map, hVA]; exact r2
  have lC : (rectsC VC).val.length ≤ l.ps.size := by simp only [rectsC, val_mapL, List.length_map, hVC]; exact c2
  obtain ⟨i1, -, i3⟩ := hR q.n t.l t.h 0 l.last (rectsA VA).val q6 (by omega) la.1 la.2 fun x hx => by
    simp only [rectsA, val_mapL, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx; exact ⟨(sA w hw).1, le_rfl⟩
  obtain ⟨j1, -, j3⟩ := hR q.n 0 l.last t.v t.w (rectsC VC).val la.1 la.2 q3 (by omega) fun x hx => by
    simp only [rectsC, val_mapL, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx; exact ⟨le_rfl, (sC w hw).1⟩
  have ex1 : Exact (rectsT t.l t.h 0 l.last (rectsA VA).val).val.testT (full t.l t.h 0 l.last) (fun x p => l.one q t Y' x p - l.one q t Y x p) ((stepPrice PL PE PR).1.unit q.n 0) := fun B hB =>
    ⟨fun c => ((i3 B hB).1 c).trans (forall_congr' fun x => forall_congr' fun p => imp_congr_right fun hx => by have := sum1 x p (hB.2 x p hx); rw [rectsA_sum]; beta_reduce; constructor <;> intro <;> omega), (i3 B hB).2.trans ((big _ lA).trans w2)⟩
  have ex2 : Exact (rectsT 0 l.last t.v t.w (rectsC VC).val).val.testT (full 0 l.last t.v t.w) (fun p j => l.two q t Y' p j - l.two q t Y p j) ((stepPrice PL PE PR).1.unit q.n 0) := fun B hB =>
    ⟨fun c => ((j3 B hB).1 c).trans (forall_congr' fun p => forall_congr' fun j => imp_congr_right fun hx => by have := sum2 p j (hB.2 p j hx); rw [rectsC_sum]; beta_reduce; constructor <;> intro <;> omega), (j3 B hB).2.trans ((big _ lC).trans w2)⟩
  have good : Sorted (band Y' t.l t.w) ∧ ((band Y' t.l t.w).map Prod.snd).Nodup := ⟨BelowHalf.sorted_band hY'.sorted _ _, hY'.heights.sublist (List.filter_sublist.map _)⟩
  have sl := hq.slope; have sl' := hq.labels
  have tr := tree_cost hE (n := q.n) o.val.2.1 (read_one hK hq hr g2) (read_two hK hq hr g2) (first_rising good.1 good.2 (lay_marks hr) (show (1 : ℤ) ≤ q.L by omega) _ _) (second_rising good.1 good.2 (lay_marks hr) (show (1 : ℤ) ≤ q.L by omega) _ _) ⟨q6, q3⟩
    ⟨by omega, by omega, by omega⟩ hl.bounds
  have ver : (layVerT K q t l o.val.2.1 VA VC (some (rectsT t.l t.h 0 l.last (rectsA VA).val).val) (some (rectsT 0 l.last t.v t.w (rectsC VC).val).val)).cost ≤ 4 * ((PE.unit q.n (PL.unit q.n 0 + 1) + 9) * (l.ps.size + 1)) := by
    have a := tr false false; have b := tr false true; have c := tr true false; have d := tr true true
    simp only [layVerT, cost_bind, cost_pure]
    omega
  refine ⟨⟨⟨b + 1, by omega, g2⟩, fun a s => by cases a <;> cases s <;> rfl⟩, ⟨t1, t2, fun w hw => (List.mem_append.1 hw).elim (sA w) (sC w), ⟨sum1, sum2⟩, ⟨_, rfl, ex1⟩, _, rfl, ex2⟩, ?_⟩
  have tot : (layEventT K q t up z l v).cost = o.cost + (A.cost + (C.cost + (A.val.length + 1 + (C.val.length + 1 + (VA.length + 1 + (VC.length + 1 + ((rectsT t.l t.h 0 l.last (rectsA VA).val).cost + ((rectsT 0 l.last t.v t.w (rectsC VC).val).cost +
      (layVerT K q t l o.val.2.1 VA VC (some (rectsT t.l t.h 0 l.last (rectsA VA).val).val) (some (rectsT 0 l.last t.v t.w (rectsC VC).val).val)).cost)))))))) := rfl
  have vA : VA.length = A.val.length := List.length_map ..
  have vC : VC.length = C.val.length := List.length_map ..
  rw [tot, r3, c3, vA, vC]
  generalize hB : 8 * (q.M + 1) * q.S = B at s1 s2 ⊢
  have B0 : q.S ≤ B := by rw [← hB]; exact Nat.le_mul_of_pos_left _ (by omega)
  have k1 : (rectsT t.l t.h 0 l.last (rectsA VA).val).cost ≤ (twice PR).1.unit q.n 0 * B := i1.trans (Nat.mul_le_mul (big _ lA) (by omega))
  have k2 : (rectsT 0 l.last t.v t.w (rectsC VC).val).cost ≤ (twice PR).1.unit q.n 0 * B := j1.trans (Nat.mul_le_mul (big _ lC) (by omega))
  have k3 : o.cost ≤ PL.unit q.n 0 * (2 * B) := by
    have e : o.cost ≤ PL.unit q.n 0 * (q.S + (l.ps.toList.length + 1) * (1 + 2 ^ k)) := g5
    rw [Array.length_toList] at e
    exact e.trans (Nat.mul_le_mul_left _ (by omega))
  have k4 : 4 * ((PE.unit q.n (PL.unit q.n 0 + 1) + 9) * (l.ps.size + 1)) ≤ 4 * ((PE.unit q.n (PL.unit q.n 0 + 1) + 9) * B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ s2)
  have k5 := Nat.mul_le_mul_right B w1
  have e5 : (20 + 2 * PL.unit q.n 0 + 2 * (twice PR).1.unit q.n 0 + 4 * (PE.unit q.n (PL.unit q.n 0 + 1) + 9)) * B =
      20 * B + 2 * (PL.unit q.n 0 * B) + 2 * ((twice PR).1.unit q.n 0 * B) + 4 * ((PE.unit q.n (PL.unit q.n 0 + 1) + 9) * B) := by ring
  have e6 : PL.unit q.n 0 * (2 * B) = 2 * (PL.unit q.n 0 * B) := by ring
  rw [e5] at k5
  omega

end RangeLIS.Curve.Little
