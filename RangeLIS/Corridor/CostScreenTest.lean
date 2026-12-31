module

public import RangeLIS.Corridor.CostArith
public import RangeLIS.Corridor.CostJobBase
public import RangeLIS.Corridor.ValScreen
public import RangeLIS.Corridor.ValCerts

/-!
# The steps of one test

`test_cost`: `test` on `m ≥ 1` ordered boxes, `2 m ≤ N`, at a block with `d ≥ 1` edits costs at most `U K (62 m + 64 D d) + 8 D F d`, with
`8 m + 8` steps to spare for the depth of `screenGo` that asks it. The parts: `paths` for `2 m`, `m` and `m` asks, `2 m` snapshot paths, both
families of `certs`, and passes over lists. The arithmetic is `test_arith`.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.W5

open Steps V8

variable {C : Type}

/-! ### Passes -/

theorem boxAsks_cost : ∀ qs : List Box, (boxAsks qs).cost = qs.length + 1
  | [] => rfl
  | q :: qs => by simp only [boxAsks, cost_bind, cost_tick, cost_pure, boxAsks_cost qs, List.length_cons]; omega

theorem boxAsks_length : ∀ qs : List Box, (boxAsks qs).val.length = 2 * qs.length
  | [] => rfl
  | q :: qs => by simp only [boxAsks, val_bind, val_pure, List.length_cons, boxAsks_length qs]; omega

theorem pair4_cost : ∀ ps qs : List Path, 2 * (pair4 ps qs).cost ≤ ps.length + 2
  | p :: p' :: ps, q :: q' :: qs => by
    have := pair4_cost ps qs
    simp only [pair4, cost_bind, cost_tick, cost_pure, List.length_cons]; omega
  | [], _ => by simp [pair4]
  | [_], _ => by simp [pair4]
  | _ :: _ :: _, [] => by simp [pair4]
  | _ :: _ :: _, [_] => by simp [pair4]

theorem missS_cost : ∀ p p' q q' : List ℕ, (missS p p' q q').cost ≤ p.length + 1
  | p :: ps, p' :: ps', q :: qs, q' :: qs' => by
    have := missS_cost ps ps' qs qs'
    simp only [missS, cost_bind, cost_tick, cost_ite, cost_pure, List.length_cons]
    split_ifs <;> omega
  | [], _, _, _ => by simp [missS]
  | _ :: _, [], _, _ => by simp [missS]
  | _ :: _, _ :: _, [], _ => by simp [missS]
  | _ :: _, _ :: _, _ :: _, [] => by simp [missS]

theorem cornerAsks_cost (far : Bool) : ∀ ts : List Trial, (cornerAsks far ts).cost = ts.length + 1
  | [] => rfl
  | t :: ts => by simp only [cornerAsks, cost_bind, cost_tick, cost_pure, cornerAsks_cost far ts, List.length_cons]; omega

theorem cornerFix_cost {K : Ker} {s : ℕ} (hK : ∀ x z, (kerAt K x z).cost ≤ s) (far : Bool) : ∀ (ts : List Trial) (ps : List Path),
    (cornerFix K far ts ps).cost ≤ (s + 1) * ts.length + 1
  | [], _ => by simp [cornerFix]
  | t :: ts, ps => by
    rw [List.length_cons, Nat.mul_succ]
    by_cases ho : t.open = true
    · cases ps with
      | nil => simp only [cornerFix, cost_bind, cost_tick, ho, ite_true, cost_pure]; omega
      | cons p ps =>
        have h1 := cornerFix_cost hK far ts ps
        have h2 := hK (cornerOf t.box far).1 (cornerOf t.box far).2
        simp only [cornerFix, cost_bind, cost_tick, ho, ite_true, cost_pure]; omega
    · have h1 := cornerFix_cost hK far ts ps
      simp only [cornerFix, cost_bind, cost_tick, ho, ite_false, Bool.false_eq_true, cost_pure]; omega

/-- The unit is large. -/
theorem le_unit {n D : ℕ} (hD : 12 ≤ D) : 1000 ≤ unitU n D ∧ 57 + 2 * sig n ≤ unitU n D := by
  have h1 := (W1.sig_ge n).2
  have h2 : 576 * sig n ≤ unitU n D := by
    unfold unitU
    refine Nat.mul_le_mul_right _ ?_
    have := Nat.pow_le_pow_left hD 2
    omega
  omega

/-! ### One test -/

section
variable {n K U D a F N : ℕ} {S : Block C → View → Prop} {V : Lvl C} {b : Block C} {v : View}
  (hV : LvlGood n S V) (hP : PathsGood n S V) (hL : LvlCost n N K U a F S V) (hC : PathsCost n N K U D F S V)
  (hb : S b v) (hd : 1 ≤ v.d) (rev : Bool)
include hV hP hL hC hb hd

omit hL hC hd in
/-- What the two families of a list of boxes are: pairs that `certs` may be given, in order. -/
theorem families {qs : List Box} (hq : Batch n qs) :
    (panesOf V b rev qs).length = qs.length ∧ (∀ p ∈ panesOf V b rev qs, p.now0.bd.length = v.k + 1) ∧
    ((∀ p ∈ (panesOf V b rev qs).map V5.nowPair, PairOK n v p) ∧
      ((panesOf V b rev qs).map V5.nowPair).Pairwise fun p p' => ∀ t ≤ v.k, bdF p.2 t ≤ bdF p'.1 t) ∧
    ((∀ p ∈ (panesOf V b rev qs).map V5.oldPair, PairOK n v p) ∧
      ((panesOf V b rev qs).map V5.oldPair).Pairwise fun p p' => ∀ t ≤ v.k, bdF p.2 t ≤ bdF p'.1 t) := by
  obtain ⟨h1, h2⟩ := hq.asks (b := b) (rev := rev)
  have h3 : List.Forall₂ (V5.PaneOf n v rev) (qs.map asksOf) (panesOf V b rev qs) := by
    have := V5.panes_spec hV hP hb h1 h2
    unfold panesOf
    rw [val_boxAsks]
    exact this
  obtain ⟨h4, h5⟩ := V5.panes_ordered factsStmt (hV.frame b v hb) h1 h2 h3
  refine ⟨by rw [← h3.length_eq, List.length_map], fun p hp => ?_, h4, h5⟩
  obtain ⟨a, _, h, _⟩ := V5.mem_right_of_forall₂ h3 hp
  exact h.1

omit hP hL in
/-- One round of stage 3. -/
theorem corner_cost (far : Bool) {ts : List Trial} (h : TrialsOK n ts) (hN : ts.length ≤ N) :
    (corner V b rev far ts).cost ≤ (U * K * (13 * ts.length + 21 * D * v.d) + 2 * D * F * v.d) + ((sig n + 2) * ts.length + 3) := by
  obtain ⟨_, h1, h2, h3⟩ := h.asks b rev far
  have h4 := hC b v hb hd rev _ h1 h2 (h3.trans hN)
  have h5 : U * K * (13 * (cornerAsks far ts).val.length + 21 * D * v.d) ≤ U * K * (13 * ts.length + 21 * D * v.d) :=
    Nat.mul_le_mul_left _ (by omega)
  have h6 := cornerFix_cost (W1.frame_ker_cost (hV.frame b v hb) rev) far ts (paths V b rev (cornerAsks far ts).val).val
  have h7 : (sig n + 2) * ts.length = (sig n + 1) * ts.length + ts.length := by ring
  simp only [corner, cost_bind, cost_tick, cornerAsks_cost]
  omega

omit hV in
/-- The four paths of every box. -/
theorem panes_cost {qs : List Box} (hq : Batch n qs) (hN : 2 * qs.length ≤ N) : (panes V b rev (boxAsks qs).val).cost ≤
    2 * U * (v.k + 1) * qs.length + (U * K * (13 * (2 * qs.length) + 21 * D * v.d) + 2 * D * F * v.d) + (3 * qs.length + 3) := by
  obtain ⟨h1, h2⟩ := hq.asks (b := b) (rev := rev)
  have hl := boxAsks_length qs
  have h3 : ∀ a ∈ (boxAsks qs).val, AskOK n b rev a := by
    rw [val_boxAsks]
    intro a ha
    obtain ⟨c, hc, rfl | rfl⟩ := V5.mem_flat2.mp ha
    · exact (h1 c hc).1
    · exact (h1 c hc).2
  have h4 := hC b v hb hd rev (boxAsks qs).val h3 (by rw [val_boxAsks]; exact h2) (hl.trans_le hN)
  have h5 := cost_traverseL_le (V.old b rev) (boxAsks qs).val (U * (v.k + 1)) fun a ha => hL.old b v hb rev a (h3 a ha)
  have h6 := pair4_cost (paths V b rev (boxAsks qs).val).val (traverseL (V.old b rev) (boxAsks qs).val).val
  have h7 : (paths V b rev (boxAsks qs).val).val.length = 2 * qs.length := by
    rw [← (hP b v hb rev _ h3 (by rw [val_boxAsks]; exact h2)).length_eq, hl]
  rw [hl] at h4 h5
  rw [h7] at h6
  have h8 : (U * (v.k + 1) + 1) * (2 * qs.length) = 2 * U * (v.k + 1) * qs.length + 2 * qs.length := by ring
  simp only [panes, cost_bind, cost_tick]
  omega

omit hC in
/-- Stages 1 and 2. -/
theorem agree_cost {qs : List Box} (hq : Batch n qs) (hm : 1 ≤ qs.length) (hN : qs.length ≤ N) :
    (agree V b rev (panesOf V b rev qs)).cost ≤ 2 * (U * K * (2 * qs.length + 2) + F * v.d) + (5 * qs.length + 6) := by
  obtain ⟨h0, _, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ := families hV hP hb rev hq
  have h5 := (hL.certs b v hb hd rev _ h1 h2 (by rwa [List.length_map, h0]) (by rwa [List.length_map, h0])).1
  have h6 := (hL.certs b v hb hd rev _ h3 h4 (by rwa [List.length_map, h0]) (by rwa [List.length_map, h0])).1
  rw [List.length_map, h0] at h5 h6
  have h7 := (hV.certs b v hb rev _ h1 h2).length_eq
  rw [List.length_map, h0] at h7
  have e : (agree V b rev (panesOf V b rev qs)).cost = 1 + (((panesOf V b rev qs).length + 1) + (((panesOf V b rev qs).length + 1) +
      ((V.certs b rev ((panesOf V b rev qs).map V5.nowPair)).cost + ((V.certs b rev ((panesOf V b rev qs).map V5.oldPair)).cost +
        ((zipL (V.certs b rev ((panesOf V b rev qs).map V5.nowPair)).val (V.certs b rev ((panesOf V b rev qs).map V5.oldPair)).val).cost +
          ((zipL (panesOf V b rev qs) (zipL (V.certs b rev ((panesOf V b rev qs).map V5.nowPair)).val
            (V.certs b rev ((panesOf V b rev qs).map V5.oldPair)).val).val).cost +
            ((zipL (panesOf V b rev qs) (zipL (V.certs b rev ((panesOf V b rev qs).map V5.nowPair)).val
              (V.certs b rev ((panesOf V b rev qs).map V5.oldPair)).val).val).val.length + 1))))))) := rfl
  simp only [e, W1.zipL_cost, W1.zipL_val, List.length_zip, h0]
  omega

/-- **One test.** -/
theorem test_cost (hD : 12 ≤ D) (hU : 57 + 2 * sig n ≤ U) {qs : List Box} (hq : Batch n qs) (hm : 1 ≤ qs.length)
    (hN : 2 * qs.length ≤ N) :
    (test V b rev qs).cost + 8 * qs.length + 8 ≤ U * K * (62 * qs.length + 64 * D * v.d) + 8 * D * F * v.d := by
  have hk := (factsStmt C n b v (hV.frame b v hb) rev).1
  have hT := trials_ok (rev := rev) factsStmt canonOptStmt V5.agree_good hV hP hb hq
  have hT' : TrialsOK n (corner V b rev true (trials V b rev qs)).val := by rw [corner_val hV hP hb true hT]; exact hT.fix _ _
  obtain ⟨l1, l2, _⟩ := families hV hP hb rev hq
  have l3 := (test_length factsStmt canonOptStmt V5.agree_good hV hP hb rev hq).2
  have l4 : (tested V b rev qs).length = qs.length := by simp [tested, l1, l3]
  have l5 : (trials V b rev qs).length = qs.length := by rw [trials, List.length_map, l4]
  have l6 : (corner V b rev true (trials V b rev qs)).val.length = qs.length := by
    rw [corner_val hV hP hb true hT, List.length_map, l5]
  have l7 : (corner V b rev false (corner V b rev true (trials V b rev qs)).val).val.length = qs.length := by
    rw [corner_val hV hP hb false hT', List.length_map, l6]
  have c1 := panes_cost hP hL hC hb hd rev hq hN
  have c2 := agree_cost hV hP hL hb hd rev hq hm (by omega)
  have c3 := corner_cost hV hC hb hd rev true hT (by omega)
  have c4 := corner_cost hV hC hb hd rev false hT' (by omega)
  rw [l5] at c3
  rw [l6] at c4
  have c5 := cost_traverseL_le trialOf (tested V b rev qs) (v.k + 3) fun t ht => by
    have h1 := missS_cost t.2.1.now0.bd t.2.1.now1.bd t.2.1.old0.bd t.2.1.old1.bd
    rw [l2 t.2.1 (List.of_mem_zip (List.of_mem_zip ht).2).1] at h1
    simp only [trialOf, cost_bind, cost_tick, cost_pure]; omega
  rw [l4] at c5
  have e : (test V b rev qs).cost = 1 + ((boxAsks qs).cost + ((panes V b rev (boxAsks qs).val).cost +
      ((agree V b rev (panesOf V b rev qs)).cost + ((zipL (panesOf V b rev qs) (agreed V b rev qs)).cost +
        ((zipL qs (zipL (panesOf V b rev qs) (agreed V b rev qs)).val).cost + ((traverseL trialOf (tested V b rev qs)).cost +
          ((corner V b rev true (trials V b rev qs)).cost + ((corner V b rev false (corner V b rev true (trials V b rev qs)).val).cost +
            ((corner V b rev false (corner V b rev true (trials V b rev qs)).val).val.length + 1))))))))) := by
    simp only [test, cost_bind, cost_tick, cost_mapL, val_zipL, val_traverseL]; rfl
  simp only [e, boxAsks_cost, W1.zipL_cost, W1.zipL_val, List.length_zip, l1, l3, l7]
  have g1 := test_arith U F qs.length hk (hL.fan b v hb) hD hd
  have g2 : (v.k + 57 + 2 * sig n) * qs.length ≤ U * (v.k + 1) * qs.length := by
    refine Nat.mul_le_mul_right _ ?_
    have : 1 * v.k ≤ U * v.k := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_succ]; omega
  have g3 : (v.k + 57 + 2 * sig n) * qs.length = v.k * qs.length + 57 * qs.length + 2 * (sig n * qs.length) := by ring
  have g4 : 3 * U * (v.k + 1) * qs.length = 2 * U * (v.k + 1) * qs.length + U * (v.k + 1) * qs.length := by ring
  have g5 : (sig n + 2) * qs.length = sig n * qs.length + 2 * qs.length := by ring
  have g6 : (v.k + 3 + 1) * qs.length = v.k * qs.length + 4 * qs.length := by ring
  omega

end

end RangeLIS.Corridor.Alg.W5
