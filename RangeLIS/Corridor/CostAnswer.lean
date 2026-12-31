module

public import RangeLIS.Corridor.CostAnswerPoints
public import RangeLIS.Corridor.ValConv

/-!
# The steps of `profilesWith`, and `AnswerCostStmt`

* `convB_le`, `convB_sum`: `convert` lists the answer minus the change of the weighted optimum, so over the batch its breaks are at
  most the returned runs plus `4 d`.
* `rounds_total`: all rounds for the undecided requests. `full_cost`: the last pass.
* `profiles_cost`, `answerCostStmt`: from `JobCostStmt` alone; the value lemmas are proved in the files `Val*.lean`.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

open Steps

namespace W6

open V6 W1

variable {C : Type} {n K M D a F a' F' : ℕ} {S : Block C → View → Prop} {V : Lvl C} {b : Block C} {v : View} {rev : Bool}
  {scr : Block C → Bool → List Box → Steps (List (Option ℤ))}

/-! ### The breaks of the snapshot part -/

theorem convB_le (q : Req) : convB n v rev q ≤ breaks (v.gap n rev q) q.box.x0 q.box.x1 + breaks (dg n v rev q) q.box.x0 q.box.x1 := by
  have h1 := EditsAux.breaks_add (f := v.gap n rev q) (g := fun x => -dg n v rev q x)
    (e := fun x => gain (v.C₀ n rev) (wt (v.next n rev) q) q.box x - opt (fun z => v.C₀ n rev x z + T (v.next n rev) z q.y) x q.y)
    (lo := q.box.x0) (hi := q.box.x1) fun x => by simp only [View.gap, dg]; ring
  rwa [EditsAux.breaks_neg (f := dg n v rev q) (g := fun x => -dg n v rev q x) fun _ => rfl] at h1

theorem convB_sum (hf : Frame n b v) {qs : List Req} (h : ∀ q ∈ qs, ReqOK n q) (hs : (qs.map Req.box).Pairwise Box.Before)
    {out : List (List Run)} (ho : List.Forall₂ (fun q rs => Shows rs (v.gap n rev q) q.box.x0 q.box.x1 ∧
      rs.IsChain fun r s => r.val ≠ s.val) qs out) : (qs.map (convB n v rev)).sum ≤ returned out + 4 * v.d := by
  have h1 := sum_le (convB n v rev) _ qs fun q _ => convB_le q
  have h2 := gain_breaks hf rev h hs
  have h3 := sum_forall₂_le (f := fun q => breaks (v.gap n rev q) q.box.x0 q.box.x1) (g := List.length) ho
    fun q rs hq => breaks_le_length hq.1
  rw [sum_add] at h1
  exact h1.trans (Nat.add_le_add h3 h2)

/-! ### The rounds -/

/-- The first round: all starts of the undecided boxes. -/
def firstOf (b : Block C) (rev : Bool) (l : List (Req × Option ℤ)) : List Part :=
  (l.filter fun t => t.2.isNone).map fun t => ⟨(mkJob (b.selD rev) t.1).val, t.1.box.x0, t.1.box.x1⟩

theorem rounds_total (H : Ctx n K M D a F S V) (ha : a' ≤ 4 * a + 8) (hb : S b v) {qs : List Req} (h : ∀ q ∈ qs, ReqOK n q)
    (hs : (qs.map Req.box).Pairwise Box.Before) {vs : List (Option ℤ)} (hl : qs.length = vs.length)
    (hu : undecided vs ≤ a' * v.d) :
    let R := profGo V b rev (Nat.log 2 (n + 1) + 2) (firstOf b rev (qs.zip vs))
    R.cost + 2 * returned R.val ≤ (if v.d = 0 then 0 else
      D * (3 * unitU n D * (v.k + 1) * ((4 * a + 8) * v.d) + (unitU n D * K * (13 * (2 * ((4 * a + 8) * v.d)) + 21 * D * v.d) +
        2 * D * F * v.d) + 2 * (unitU n D * K * (2 * ((4 * a + 8) * v.d) + 2) + F * v.d))) + 1 := by
  intro R
  have hf := H.good.frame b v hb
  have o3 : (firstOf b rev (qs.zip vs)).length ≤ (4 * a + 8) * v.d := by
    rw [firstOf, List.length_map]
    exact ((hard_le qs vs).trans hu).trans (Nat.mul_le_mul_right _ ha)
  split_ifs with h0
  · rw [h0, Nat.mul_zero] at o3
    have e := List.length_eq_zero_iff.1 (Nat.le_zero.1 o3)
    obtain ⟨e1, e2⟩ := profGo_nil V b rev (Nat.log 2 (n + 1) + 2)
    simp only [R, e, e1, e2]; omega
  · have hD := H.par.D12
    have hlog : Nat.log 2 (n + 1) ≤ D - 2 := by
      have := Nat.log_mono_right (b := 2) H.par.grid
      rwa [Nat.log_pow Nat.one_lt_two] at this
    refine go_total H hb (Nat.pos_of_ne_zero h0) (by omega) ?_ ?_ o3 ?_
    · intro p hp
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
      have k := h t.1 (mem_hard ht)
      refine ⟨⟨k, rfl, le_rfl, k.1.1, le_rfl⟩, ?_⟩
      have a1 : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have a2 : 2 ^ (Nat.log 2 (n + 1) + 2) = 2 * 2 ^ (Nat.log 2 (n + 1) + 1) := by rw [pow_succ]; ring
      have a3 := k.1.2.2.2
      have a4 := k.2.1
      have a5 := k.2.2.1
      simp only
      omega
    · rw [firstOf, List.pairwise_map]
      exact (hard_pairwise hl (List.pairwise_map.1 hs)).imp fun hle => .inr hle
    · have hh := hard_pairwise hl (List.pairwise_map.1 hs)
      have g := gain_breaks hf rev (qs := ((qs.zip vs).filter fun t => t.2.isNone).map Prod.fst) (fun q hq => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
        exact h t.1 (mem_hard ht)) (by rw [List.map_map, List.pairwise_map]; exact hh)
      rw [List.map_map] at g
      rw [pot, firstOf, List.map_map]
      exact g

/-! ### The last pass -/

/-- What `fullRuns` costs for one request, without the runs of the profile. -/
def lastB (n D : ℕ) (v : View) (rev : Bool) (q : Req) : ℕ :=
  3 + ((8 * (D * sig n) + 4) * q.runs.length + (3 * (D * sig n) + 2) * convB n v rev q)

theorem full_cost (hJ : JobCostStmt) (hp : ParOK n K M D) (hf : Frame n b v) (rev : Bool) {q : Req} (hq : ReqOK n q) (rs : List Run) :
    (fullRuns (b.selD rev) ((mkJob (b.selD rev) q).val, rs)).cost ≤ lastB n D v rev q + 2 * rs.length := by
  obtain ⟨-, -, h1, h2⟩ := job_cost hJ hp hf rev hq
  have h3 := plusRuns_cost rs ((mkJob (b.selD rev) q).val.convert (b.selD rev)).val
  have h4 := plusRuns_length rs ((mkJob (b.selD rev) q).val.convert (b.selD rev)).val
  simp only [fullRuns, cost_bind, cost_tick, joinRuns_cost, lastB, Nat.add_mul]
  omega

theorem last_pass (hJ : JobCostStmt) (hp : ParOK n K M D) (hf : Frame n b v) (rev : Bool) {qs : List Req} (h : ∀ q ∈ qs, ReqOK n q)
    (off : List (List Run)) : (traverseL (fullRuns (b.selD rev)) ((qs.map fun q => (mkJob (b.selD rev) q).val).zip off)).cost ≤
      (8 * (D * sig n) + 4) * supply qs + (3 * (D * sig n) + 2) * (qs.map (convB n v rev)).sum + 4 * qs.length + 2 * returned off + 1 := by
  have h1 := sum_zip_le (fun t => (fullRuns (b.selD rev) t).cost) (fun j : Job => lastB n D v rev j.toReq) (fun rs => 2 * rs.length)
    (qs.map fun q => (mkJob (b.selD rev) q).val) off fun j hj rs => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
      exact full_cost hJ hp hf rev (h q hq) rs
  have h2 : ((qs.map fun q => (mkJob (b.selD rev) q).val).map fun j : Job => lastB n D v rev j.toReq).sum =
      3 * qs.length + ((8 * (D * sig n) + 4) * supply qs + (3 * (D * sig n) + 2) * (qs.map (convB n v rev)).sum) := by
    rw [List.map_map]
    change (qs.map fun q => lastB n D v rev q).sum = _
    simp only [lastB]
    rw [sum_add, sum_add, sum_const, sum_mul, sum_mul]; rfl
  rw [h2, sum_mul] at h1
  have h3 : ((qs.map fun q => (mkJob (b.selD rev) q).val).zip off).length ≤ qs.length := by
    rw [List.length_zip, List.length_map]; omega
  rw [cost_traverseL]
  change _ + _ + 1 ≤ _ + _ + _ + 2 * (off.map List.length).sum + 1
  omega

theorem easyRuns_one (l : List (Job × Option ℤ)) : One (l.map easyRuns) := by
  intro o ho r hr
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 ho
  obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 hr
  simp

/-! ### All steps -/

theorem profiles_cost (hJ : JobCostStmt) (H : Ctx n K M D a F S V) (ha : a' ≤ 4 * a + 8) (hS : ScreenGood n S scr)
    (hC : ScreenCost n (2 ^ (D - 2)) (unitU n D) a' F' S scr) (hb : S b v) (rev : Bool) (qs : List Req)
    (h : ∀ q ∈ qs, ReqOK n q) (hs : BoxesOK n (2 ^ (D - 2)) (qs.map Req.box)) :
    (profilesWith V scr n b rev qs).cost ≤
      2 * unitU n D * (1 + qs.length + supply qs + returned (profilesWith V scr n b rev qs).val) +
      (F' + D * (unitU n D * K * (36 * (4 * a + 8) + 21 * D + 5) + (2 * D + 2) * F)) * v.d := by
  have hf := H.good.frame b v hb
  have good := profiles_good factsStmt canonOptStmt runsAlgStmt (convStmt runsAlgStmt jobStmt) (agreeStmt factsStmt) H.good H.pathsG hS hb rev
    qs h hs.2.1
  have cv := convB_sum hf h hs.2.1 good
  generalize returned (profilesWith V scr n b rev qs).val = r at cv ⊢
  have g := (screened hS hb rev id qs h hs.2.1).length_eq
  obtain ⟨s1, s2⟩ := hC b v hb rev _ hs
  obtain ⟨vs, evs⟩ : ∃ vs, vs = (scr b rev (qs.map Req.box)).val := ⟨_, rfl⟩
  change qs.length = (scr b rev (qs.map Req.box)).val.length at g
  rw [← evs] at g s2
  rw [List.length_map] at s1
  have t := rounds_total (rev := rev) H ha hb h hs.2.1 g s2
  set R := profGo V b rev (Nat.log 2 (n + 1) + 2) (firstOf b rev (qs.zip vs)) with hR
  have e1 : (qs.map fun q => (mkJob (b.selD rev) q).val).map (fun j : Job => j.box) = qs.map Req.box := by
    rw [List.map_map]; rfl
  have e2 : (qs.map fun q => (mkJob (b.selD rev) q).val).zip vs =
      (qs.zip vs).map fun t => ((mkJob (b.selD rev) t.1).val, t.2) := List.zip_map_left
  have e3 : (((qs.zip vs).map fun t => ((mkJob (b.selD rev) t.1).val, t.2)).filter fun t => t.2.isNone).map
      (fun t : Job × Option ℤ => (⟨t.1, t.1.box.x0, t.1.box.x1⟩ : Part)) = firstOf b rev (qs.zip vs) := by
    rw [List.filter_map, List.map_map]; rfl
  -- the passes
  have k1 : (qs.zip vs).length ≤ qs.length := by rw [List.length_zip]; omega
  have k2 := zipL_cost (qs.map fun q => (mkJob (b.selD rev) q).val) vs
  rw [List.length_map] at k2
  have k3 : (traverseL (mkJob (b.selD rev)) qs).cost ≤ 4 * (D * sig n) * supply qs + qs.length + 1 := by
    have := traverseL_cost_sum (mkJob (b.selD rev)) (fun q => 4 * (D * sig n) * q.runs.length) qs fun q hq =>
      (job_cost hJ H.par hf rev (h q hq)).1
    rwa [sum_mul] at this
  obtain ⟨off, eoff⟩ : ∃ off, off = (fill [] (((qs.zip vs).map fun t => ((mkJob (b.selD rev) t.1).val, t.2)).map easyRuns) R.val).val :=
    ⟨_, rfl⟩
  have k4 : returned off ≤ qs.length + returned R.val := by
    have := fill_runs (((qs.zip vs).map fun t => ((mkJob (b.selD rev) t.1).val, t.2)).map easyRuns) R.val (easyRuns_one _)
    rw [← eoff, List.length_map, List.length_map] at this
    omega
  have k5 := last_pass hJ H.par hf rev h off
  have k6 := zipL_cost (qs.map fun q => (mkJob (b.selD rev) q).val) off
  rw [List.length_map] at k6
  have hlog : Nat.log 2 (n + 1) + 2 ≤ D := by
    have := Nat.log_mono_right (b := 2) H.par.grid
    rw [Nat.log_pow Nat.one_lt_two] at this
    have := H.par.D12
    omega
  have total : (profilesWith V scr n b rev qs).cost = 1 + ((traverseL (mkJob (b.selD rev)) qs).cost + ((qs.length + 1) +
      ((scr b rev (qs.map Req.box)).cost + ((zipL (qs.map fun q => (mkJob (b.selD rev) q).val) vs).cost +
      ((qs.zip vs).length + 1 + ((qs.zip vs).length + 1 + (Nat.log 2 (n + 1) + 1 + (R.cost + ((qs.zip vs).length + 1 +
      ((zipL (qs.map fun q => (mkJob (b.selD rev) q).val) off).cost +
      (traverseL (fullRuns (b.selD rev)) ((qs.map fun q => (mkJob (b.selD rev) q).val).zip off)).cost)))))))))) := by
    simp only [profilesWith, cost_bind, cost_tick, val_traverseL, cost_mapL, val_mapL, V6.val_zipL, val_hardParts, hardParts_cost, fill_cost,
      List.length_map, e1, ← evs, e2, e3, (SqrtAlg.log2S_spec _).1, (SqrtAlg.log2S_spec _).2, ← hR, ← eoff]
  -- the sums
  obtain ⟨-, u1, u2, u3⟩ := unit_ge H.par
  set U := unitU n D
  set u := D * sig n
  have m1 : 4 * u * supply qs + (8 * u + 4) * supply qs ≤ U * supply qs := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have m2 : (3 * u + 2) * (qs.map (convB n v rev)).sum ≤ U * (r + 4 * v.d) := Nat.mul_le_mul (by omega) cv
  have m3 : 20 * qs.length ≤ U * qs.length := Nat.mul_le_mul_right _ (by omega)
  have own : (profilesWith V scr n b rev qs).cost ≤ U * (1 + qs.length) + F' * v.d + U * (1 + qs.length + supply qs + r + 4 * v.d) +
      (R.cost + 2 * returned R.val - 1) := by
    have m4 : U * (1 + qs.length + supply qs + r + 4 * v.d) = U + U * qs.length + U * supply qs + U * (r + 4 * v.d) := by ring
    have : 1 ≤ R.cost := by
      rw [hR]
      simp only [profGo, cost_bind, cost_tick]; omega
    rw [total, m4]
    omega
  refine own.trans ?_
  rcases Nat.eq_zero_or_pos v.d with h0 | hd
  · rw [ite_eq_left h0] at t
    rw [h0]
    have m5 : 2 * U * (1 + qs.length + supply qs + r) = U * (1 + qs.length) + U * (1 + qs.length + supply qs + r + 4 * 0) +
        U * (supply qs + r) := by ring
    rw [m5]
    omega
  · rw [ite_eq_right (by omega)] at t
    have hk := (factsStmt C n b v hf rev).1
    refine le_trans ?_ (profiles_arith (k := v.k) U F F' (4 * a + 8) qs.length (supply qs) r hk (H.lvl.fan b v hb) H.par.D12 hd)
    omega

end W6

/-- **`AnswerCostStmt`**: the steps of the four procedures of a height. -/
theorem answerCostStmt (hJ : JobCostStmt) : AnswerCostStmt := by
  intro C n K M D a F a' F' S V scr hp hM hd ha hV hP hS cV cP cS
  have H : W6.Ctx n K M D a F S V := ⟨hp, hM, hd, hV, hP, cV, cP⟩
  refine ⟨fun b v hb rev x y lo hi => ?_, fun b v hb rev qs hq => ?_, fun b v hb rev qs h hs => W6.points_cost hJ H ha hS cS hb rev qs h hs,
    fun b v hb rev qs h hs => W6.profiles_cost hJ H ha hS cS hb rev qs h hs⟩
  · have := W1.frame_split_cost (hV.frame b v hb) rev x y lo hi
    simp only [opsOf, cost_bind, cost_tick]
    omega
  · obtain ⟨h1, h2⟩ := cS b v hb rev qs hq
    exact ⟨h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _), h2⟩

end RangeLIS.Corridor.Alg
