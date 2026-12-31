module

public import RangeLIS.Corridor.CostAnswerGo
public import RangeLIS.Corridor.ValAnswer
public import RangeLIS.Corridor.ValJob

/-!
# The steps of `pointsWith`

* `job_cost`: `JobCostStmt` for the structures of a block.
* `hard_le`, `hard_ok`: the undecided requests are at most `a' d`, and their asks are ordered.
* `points_tail`: the paths of the undecided requests and their last boundaries. `points_cost`.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.W6

open Steps V6 W1

variable {C : Type} {n K M D a F a' F' : ℕ} {S : Block C → View → Prop} {V : Lvl C} {b : Block C} {v : View} {rev : Bool}
  {scr : Block C → Bool → List Box → Steps (List (Option ℤ))}

/-- The breaks of what `convert` lists for a request. -/
def convB (n : ℕ) (v : View) (rev : Bool) (q : Req) : ℕ :=
  breaks (fun x => gain (v.C₀ n rev) (wt (v.next n rev) q) q.box x - opt (fun z => v.C₀ n rev x z + T (v.next n rev) z q.y) x q.y)
    q.box.x0 q.box.x1

theorem job_cost (hJ : JobCostStmt) (hp : ParOK n K M D) (hf : Frame n b v) (rev : Bool) {q : Req} (hq : ReqOK n q) :
    (mkJob (b.selD rev) q).cost ≤ 4 * (D * sig n) * q.runs.length ∧
      (∀ x, ((mkJob (b.selD rev) q).val.top (b.selD rev) x).cost ≤ 5 * (D * sig n)) ∧
      ((mkJob (b.selD rev) q).val.convert (b.selD rev)).cost ≤ 8 * (D * sig n) * q.runs.length + 3 * (D * sig n) * convB n v rev q ∧
      ((mkJob (b.selD rev) q).val.convert (b.selD rev)).val.length ≤ 2 * q.runs.length + convB n v rev q := by
  have h := hJ n K M D hp _ _ q (frame_grid hf rev) hq
  rw [← hf.sel rev] at h
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-! ### The undecided requests -/

theorem hard_le {α : Type} (qs : List α) (vs : List (Option ℤ)) :
    ((qs.zip vs).filter fun t => t.2.isNone).length ≤ undecided vs := open_zip_le _ qs vs

/-- What is left of an ordered list after screening is ordered. -/
theorem hard_pairwise {α : Type} {R : α → α → Prop} {qs : List α} {vs : List (Option ℤ)} (hl : qs.length = vs.length)
    (h : qs.Pairwise R) : ((qs.zip vs).filter fun t => t.2.isNone).Pairwise fun t t' => R t.1 t'.1 := by
  have h1 : ((qs.zip vs).map Prod.fst).Pairwise R := by rw [List.map_fst_zip hl.le]; exact h
  exact ((List.pairwise_map (f := Prod.fst)).1 h1).sublist List.filter_sublist

theorem mem_hard {α : Type} {qs : List α} {vs : List (Option ℤ)} {t : α × Option ℤ}
    (h : t ∈ (qs.zip vs).filter fun t => t.2.isNone) : t.1 ∈ qs := (List.of_mem_zip (List.mem_filter.1 h).1).1

theorem hard_ok {qs : List (Req × ℕ)} {vs : List (Option ℤ)} (hl : qs.length = vs.length)
    (h : ∀ q ∈ qs, ReqOK n q.1 ∧ q.1.box.x0 ≤ q.2 ∧ q.2 ≤ q.1.box.x1) (hs : (qs.map fun q => q.1.box).Pairwise Box.Before) :
    (∀ a ∈ ((qs.zip vs).filter fun t => t.2.isNone).map fun t => (mkAsk (b.selD rev) t.1).val, AskOK n b rev a) ∧
      (((qs.zip vs).filter fun t => t.2.isNone).map fun t => (mkAsk (b.selD rev) t.1).val).Pairwise Ask.Le := by
  constructor
  · intro a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    obtain ⟨k1, k2, k3⟩ := h t.1 (mem_hard ht)
    exact ⟨k1, k2, k3, rfl⟩
  · rw [List.pairwise_map]
    exact (hard_pairwise hl (List.pairwise_map.1 hs)).imp fun hle => .inr hle

/-! ### The paths -/

theorem tail_arith {K k D d : ℕ} (U F A : ℕ) (hk : k ≤ K) (hK : 1 ≤ K) (hD : 12 ≤ D) (hU : 1 ≤ U) :
    U * K * (13 * (A * d) + 21 * D * d) + 2 * D * F * d + (k + 4) * (A * d) ≤
      D * (U * K * (36 * A + 21 * D + 5) + (2 * D + 2) * F) * d := by
  have h1 : (k + 4) * (A * d) ≤ U * K * (5 * (A * d)) := by
    have : k + 4 ≤ U * K * 5 := by
      have := Nat.le_mul_of_pos_left K hU
      omega
    calc _ ≤ U * K * 5 * (A * d) := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  refine (Nat.add_le_add_left h1 _).trans ?_
  obtain ⟨D_, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ D by omega)
  exact Nat.le.intro (k := U * K * (A * d) * (18 + 36 * D_) + U * K * d * (5 + 26 * D_ + 21 * D_ ^ 2) + F * d * (2 + 4 * D_ + 2 * D_ ^ 2))
    (by ring)

theorem pathEnd_cost (p : Path) : (pathEnd p).cost = p.bd.length + 2 := by
  simp [pathEnd, lastL_cost]; omega

/-- The paths of at most `(4 a + 8) d` asks, and their last boundaries. -/
theorem points_tail (H : Ctx n K M D a F S V) (hb : S b v) {hard : List Ask} (h : ∀ a ∈ hard, AskOK n b rev a)
    (hs : hard.Pairwise Ask.Le) (hl : hard.length ≤ (4 * a + 8) * v.d) :
    (paths V b rev hard).cost + (traverseL pathEnd (paths V b rev hard).val).cost ≤
      D * (unitU n D * K * (36 * (4 * a + 8) + 21 * D + 5) + (2 * D + 2) * F) * v.d + 2 := by
  rcases Nat.eq_zero_or_pos v.d with h0 | hd
  · rw [h0, Nat.mul_zero] at hl
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    simp [paths, traverseL]
  · have p1 := H.pathsC b v hb hd rev hard h hs (by have := H.fits hb hl; omega)
    have g := H.pathsG b v hb rev hard h hs
    have p2 := cost_traverseL_le pathEnd (paths V b rev hard).val (v.k + 3) fun p hp => by
      obtain ⟨a, -, ha⟩ := V5.mem_right_of_forall₂ g hp
      rw [pathEnd_cost, ha.1]
    rw [← g.length_eq] at p2
    have hU : 1 ≤ unitU n D := by have := unit_ge H.par; omega
    have t := tail_arith (d := v.d) (unitU n D) F (4 * a + 8) (H.lvl.fan b v hb) H.par.K1 H.par.D12 hU
    have r1 : unitU n D * K * (13 * hard.length + 21 * D * v.d) ≤ unitU n D * K * (13 * ((4 * a + 8) * v.d) + 21 * D * v.d) :=
      Nat.mul_le_mul_left _ (by omega)
    have r2 : (v.k + 4) * hard.length ≤ (v.k + 4) * ((4 * a + 8) * v.d) := Nat.mul_le_mul_left _ hl
    have r3 : (v.k + 3 + 1) * hard.length = (v.k + 4) * hard.length := rfl
    omega

/-! ### All steps -/

theorem points_cost (hJ : JobCostStmt) (H : Ctx n K M D a F S V) (ha : a' ≤ 4 * a + 8) (hS : ScreenGood n S scr)
    (hC : ScreenCost n (2 ^ (D - 2)) (unitU n D) a' F' S scr) (hb : S b v) (rev : Bool) (qs : List (Req × ℕ))
    (h : ∀ q ∈ qs, ReqOK n q.1 ∧ q.1.box.x0 ≤ q.2 ∧ q.2 ≤ q.1.box.x1) (hs : BoxesOK n (2 ^ (D - 2)) (qs.map fun q => q.1.box)) :
    (pointsWith V scr b rev qs).cost ≤ 2 * unitU n D * (1 + qs.length + supply (qs.map Prod.fst)) +
      (F' + D * (unitU n D * K * (36 * (4 * a + 8) + 21 * D + 5) + (2 * D + 2) * F)) * v.d := by
  have hf := H.good.frame b v hb
  have g := (screened hS hb rev Prod.fst qs (fun q hq => (h q hq).1) hs.2.1).length_eq
  obtain ⟨s1, s2⟩ := hC b v hb rev _ hs
  obtain ⟨vs, evs⟩ : ∃ vs, vs = (scr b rev (qs.map fun q => q.1.box)).val := ⟨_, rfl⟩
  rw [← evs] at g s2
  rw [List.length_map] at s1
  have e1 : (qs.map fun q => (mkAsk (b.selD rev) q).val).map (fun a : Ask => a.job.box) = qs.map fun q => q.1.box := by
    rw [List.map_map]; rfl
  have e2 : (qs.map fun q => (mkAsk (b.selD rev) q).val).zip vs =
      (qs.zip vs).map fun t => ((mkAsk (b.selD rev) t.1).val, t.2) := List.zip_map_left
  obtain ⟨o1, o2⟩ := hard_ok (b := b) (rev := rev) g h hs.2.1
  have o3 := hard_le qs vs
  have t := points_tail H hb o1 o2 (by
    rw [List.length_map]
    exact (o3.trans s2).trans (Nat.mul_le_mul_right _ ha))
  -- the passes
  have k1 : (qs.zip vs).length ≤ qs.length := by rw [List.length_zip]; omega
  have k2 := zipL_cost (qs.map fun q => (mkAsk (b.selD rev) q).val) vs
  rw [List.length_map] at k2
  have k3 : (traverseL (mkAsk (b.selD rev)) qs).cost ≤ 4 * (D * sig n) * supply (qs.map Prod.fst) + 2 * qs.length + 1 := by
    have := traverseL_cost_sum (mkAsk (b.selD rev)) (fun q => 4 * (D * sig n) * q.1.runs.length + 1) qs fun q hq => by
      have := (job_cost hJ H.par hf rev (h q hq).1).1
      simp only [mkAsk, cost_bind, cost_tick, cost_pure]; omega
    rw [sum_add, sum_mul, sum_const] at this
    have e : supply (qs.map Prod.fst) = (qs.map fun q => q.1.runs.length).sum := by rw [supply, List.map_map]; rfl
    rw [e]; omega
  have k4 := cost_traverseL_le (easyPoint (b.selD rev)) ((qs.zip vs).map fun t => ((mkAsk (b.selD rev) t.1).val, t.2))
    (5 * (D * sig n) + 1) fun t ht => by
      obtain ⟨⟨q, o⟩, hq, rfl⟩ := List.mem_map.1 ht
      have := (job_cost hJ H.par hf rev (h q (List.of_mem_zip hq).1).1).2.1 q.2
      cases o with
      | none => simp [easyPoint]
      | some c =>
        simp only [easyPoint, cost_bind, cost_tick, cost_pure]
        change 1 + (((mkJob (b.selD rev) q.1).val.top (b.selD rev) q.2).cost + 0) ≤ _
        omega
  rw [List.length_map] at k4
  have k5 : (5 * (D * sig n) + 1 + 1) * (qs.zip vs).length ≤ (5 * (D * sig n) + 1 + 1) * qs.length := Nat.mul_le_mul_left _ k1
  have e3 : (((qs.zip vs).map fun t => ((mkAsk (b.selD rev) t.1).val, t.2)).filter fun t => t.2.isNone).map Prod.fst =
      ((qs.zip vs).filter fun t => t.2.isNone).map fun t => (mkAsk (b.selD rev) t.1).val := by
    rw [List.filter_map, List.map_map]; rfl
  have total : (pointsWith V scr b rev qs).cost = 1 + ((traverseL (mkAsk (b.selD rev)) qs).cost + ((qs.length + 1) +
      ((scr b rev (qs.map fun q => q.1.box)).cost + ((zipL (qs.map fun q => (mkAsk (b.selD rev) q).val) vs).cost +
      ((traverseL (easyPoint (b.selD rev)) ((qs.zip vs).map fun t => ((mkAsk (b.selD rev) t.1).val, t.2))).cost +
      ((qs.zip vs).length + 1 + ((paths V b rev (((qs.zip vs).filter fun t => t.2.isNone).map
        fun t => (mkAsk (b.selD rev) t.1).val)).cost + ((traverseL pathEnd (paths V b rev (((qs.zip vs).filter
        fun t => t.2.isNone).map fun t => (mkAsk (b.selD rev) t.1).val)).val).cost + ((qs.zip vs).length + 1))))))))) := by
    simp only [pointsWith, cost_bind, cost_tick, val_traverseL, cost_mapL, val_mapL, val_zipL, val_hardAsks, hardAsks_cost, fill_cost,
      List.length_map, e1, ← evs, e2, e3]
  obtain ⟨-, u1, -, u3⟩ := unit_ge H.par
  have m1 : 4 * (D * sig n) * supply (qs.map Prod.fst) ≤ unitU n D * supply (qs.map Prod.fst) := Nat.mul_le_mul_right _ (by omega)
  have m2 : (5 * (D * sig n) + 1 + 1) * qs.length + 20 * qs.length ≤ unitU n D * qs.length := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have m3 : 2 * unitU n D * (1 + qs.length + supply (qs.map Prod.fst)) = 2 * unitU n D + 2 * (unitU n D * qs.length) +
      2 * (unitU n D * supply (qs.map Prod.fst)) := by ring
  have m4 : unitU n D * (1 + qs.length) = unitU n D + unitU n D * qs.length := by ring
  rw [total, m3, Nat.add_mul]
  rw [m4] at s1
  omega

end RangeLIS.Corridor.Alg.W6
