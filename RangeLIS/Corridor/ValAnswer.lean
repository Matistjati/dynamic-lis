module

public import RangeLIS.Corridor.ValAnswerProf
public import RangeLIS.Corridor.FrozenVal
public import RangeLIS.SqrtAlgBal

/-!
# `AnswerStmt`

* `points_good`: a certified box is read off from the snapshot (`least_const`), the others from the last boundary of their paths
  (`now_pick`); `fill_spec` puts both together.
* `profiles_good`: certified boxes have one run (`gain_const`), the others are halved (`profGo_spec`); then the snapshot part is
  added (`ConvStmt`) and equal neighbours are joined (`RunsAlgStmt`).
* `answerStmt`: with `join` (`splitBest_val'`) and the given screening the contract of the height.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

open Steps

namespace V6

variable {C : Type}

/-! ### Screening of the boxes of requests -/

/-- The answers of the screening, for a list of things with boxes. -/
theorem screened {α : Type} {n : ℕ} {S : Block C → View → Prop} {scr : Block C → Bool → List Box → Steps (List (Option ℤ))}
    (hS : ScreenGood n S scr) {b : Block C} {v : View} (hb : S b v) (rev : Bool) (r : α → Req) (qs : List α)
    (h : ∀ q ∈ qs, ReqOK n (r q)) (hs : (qs.map fun q => (r q).box).Pairwise Box.Before) :
    List.Forall₂ (fun q o => ∀ c, o = some c → Const (fun x z => v.C n rev x z - v.C₀ n rev x z) (r q).box c) qs
      (scr b rev (qs.map fun q => (r q).box)).val := by
  refine List.forall₂_map_left_iff.1 (hS b v hb rev _ (fun q hq => ?_) hs)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
  exact ⟨(h a ha).1, (h a ha).2.1.trans (h a ha).2.2.1⟩

/-! ### Single answers -/

theorem pointsWith_val (V : Lvl C) (scr : Block C → Bool → List Box → Steps (List (Option ℤ))) (b : Block C) (rev : Bool)
    (qs : List (Req × ℕ)) (l : List ((Req × ℕ) × Option ℤ)) (hl : l = qs.zip (scr b rev (qs.map fun q => q.1.box)).val) :
    (pointsWith V scr b rev qs).val =
      (fill (0, 0) (l.map fun t => (easyPoint (b.selD rev) ((mkAsk (b.selD rev) t.1).val, t.2)).val)
        ((paths V b rev ((l.filter fun t => t.2.isNone).map fun t => (mkAsk (b.selD rev) t.1).val)).val.map
          fun p => (pathEnd p).val)).val := by
  have e1 : (qs.map fun q => (mkAsk (b.selD rev) q).val).map (fun a : Ask => a.job.box) = qs.map fun q => q.1.box := by
    rw [List.map_map]; rfl
  have e2 : (qs.map fun q => (mkAsk (b.selD rev) q).val).zip (scr b rev (qs.map fun q => q.1.box)).val =
      l.map fun t => ((mkAsk (b.selD rev) t.1).val, t.2) := hl ▸ List.zip_map_left
  simp only [pointsWith, val_bind, val_traverseL, val_mapL, val_zipL, val_hardAsks, e1, e2, List.filter_map, List.map_map]
  rfl

theorem easy_none (S : Split) (t : Ask × Option ℤ) : (easyPoint S t).val.isNone = t.2.isNone := by
  obtain ⟨a, _ | c⟩ := t <;> rfl

theorem points_good (h0 : FactsStmt) (h3 : JobStmt) {n : ℕ} {S : Block C → View → Prop} {V : Lvl C}
    {scr : Block C → Bool → List Box → Steps (List (Option ℤ))} (hV : LvlGood n S V) (hP : PathsGood n S V)
    (hS : ScreenGood n S scr) {b : Block C} {v : View} (hb : S b v) (rev : Bool) (qs : List (Req × ℕ))
    (h : ∀ q ∈ qs, ReqOK n q.1 ∧ q.1.box.x0 ≤ q.2 ∧ q.2 ≤ q.1.box.x1) (hs : (qs.map fun q => q.1.box).Pairwise Box.Before) :
    List.Forall₂ (fun q r => Pick (fun z => v.C n rev q.2 z + wt (v.next n rev) q.1 z) (max q.2 q.1.box.z0) q.1.box.z1 (some r))
      qs (pointsWith V scr b rev qs).val := by
  have hf := hV.frame b v hb
  obtain ⟨-, -, -, -, -, ⟨nu, nw⟩, -⟩ := h0 C n b v hf rev
  have g := screened hS hb rev Prod.fst qs (fun q hq => (h q hq).1) hs
  rw [pointsWith_val V scr b rev qs _ rfl]
  generalize (scr b rev (qs.map fun q => q.1.box)).val = vs at g ⊢
  obtain ⟨l, el⟩ : ∃ l, l = qs.zip vs := ⟨_, rfl⟩
  rw [← el]
  have hl : l.Pairwise fun t t' => t.1.1.box.Before t'.1.1.box := by
    have : (l.map Prod.fst).Pairwise fun q q' : Req × ℕ => q.1.box.Before q'.1.box := by
      rw [el, List.map_fst_zip g.length_eq.le]; exact List.pairwise_map.1 hs
    exact (List.pairwise_map (f := Prod.fst)).1 this
  refine forall₂_unzip g.length_eq (el ▸ fill_spec _ _ l _ ?_ ?_)
  · -- certified boxes
    rintro ⟨q, o⟩ ht r hr
    rw [el] at ht
    obtain ⟨k1, k2, k3⟩ := h q (List.of_mem_zip ht).1
    cases o with
    | none => cases hr
    | some c =>
      have hc := of_mem_zip g ht c rfl
      have hj := (h3 n _ _ q.1 nu nw k1).2.2.1 q.2 k2 k3
      rw [← hf.sel rev] at hj
      obtain rfl := Option.some.inj hr
      exact least_const hc _ k2 k3 hj
  · -- undecided boxes
    have e : (l.filter fun t => (easyPoint (b.selD rev) ((mkAsk (b.selD rev) t.1).val, t.2)).val.isNone) =
        l.filter fun t => t.2.isNone := List.filter_congr fun t _ => easy_none _ _
    rw [e]
    have hp := hP b v hb rev ((l.filter fun t => t.2.isNone).map fun t => (mkAsk (b.selD rev) t.1).val) ?_ ?_
    · refine List.forall₂_map_right_iff.2 ((List.forall₂_map_left_iff.1 hp).imp fun t p htp => ?_)
      exact now_pick h0 hf htp
    · intro a ha
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
      obtain ⟨k1, k2, k3⟩ := h t.1 (List.of_mem_zip (el ▸ (List.mem_filter.1 ht).1)).1
      exact ⟨k1, k2, k3, rfl⟩
    · rw [List.pairwise_map]
      exact (hl.sublist List.filter_sublist).imp fun hle => .inr hle

/-! ### Whole profiles -/

theorem mkJob_req (S : Split) (q : Req) : (mkJob S q).val.toReq = q := rfl

theorem profilesWith_val (V : Lvl C) (scr : Block C → Bool → List Box → Steps (List (Option ℤ))) (n : ℕ) (b : Block C)
    (rev : Bool) (qs : List Req) (l : List (Req × Option ℤ))
    (hl : l = qs.zip (scr b rev (qs.map fun q => q.box)).val) :
    (profilesWith V scr n b rev qs).val =
      ((qs.map fun q => (mkJob (b.selD rev) q).val).zip
        (fill [] (l.map fun t => easyRuns ((mkJob (b.selD rev) t.1).val, t.2)) (profGo V b rev (Nat.log 2 (n + 1) + 2)
          ((l.filter fun t => t.2.isNone).map fun t => ⟨(mkJob (b.selD rev) t.1).val, t.1.box.x0, t.1.box.x1⟩)).val).val).map
        fun t => (fullRuns (b.selD rev) t).val := by
  have e1 : (qs.map fun q => (mkJob (b.selD rev) q).val).map (fun j : Job => j.box) = qs.map fun q => q.box := by
    rw [List.map_map]; rfl
  have e2 : (qs.map fun q => (mkJob (b.selD rev) q).val).zip (scr b rev (qs.map fun q => q.box)).val =
      l.map fun t => ((mkJob (b.selD rev) t.1).val, t.2) := hl ▸ List.zip_map_left
  simp only [profilesWith, val_bind, val_traverseL, val_mapL, val_zipL, val_hardParts, e1, e2, List.filter_map, List.map_map,
    (SqrtAlg.log2S_spec _).1]
  rfl

theorem full_good (h2 : RunsAlgStmt) (h4 : ConvStmt) (h0 : FactsStmt) {n : ℕ} {b : Block C} {v : View} (hf : Frame n b v)
    (rev : Bool) {q : Req} (hq : ReqOK n q) {rs : List Run} (h : Shows rs (dg n v rev q) q.box.x0 q.box.x1) :
    let r := (fullRuns (b.selD rev) ((mkJob (b.selD rev) q).val, rs)).val
    Shows r (v.gap n rev q) q.box.x0 q.box.x1 ∧ r.IsChain fun r s => r.val ≠ s.val := by
  obtain ⟨-, -, -, -, -, ⟨nu, nw⟩, -⟩ := h0 C n b v hf rev
  have g := h4 n _ _ q nu nw hq
  rw [← hf.sel rev] at g
  have g1 := h2.2.1 _ _ _ _ _ _ h g
  have g2 : Shows _ (v.gap n rev q) q.box.x0 q.box.x1 := Shows.congr g1 fun x _ _ => by
    change gain _ _ _ x - gain _ _ _ x + (gain _ _ _ x - _) = _
    unfold View.gap
    exact sub_add_sub_cancel _ _ _
  exact h2.1 _ _ _ _ g2

theorem profiles_good (h0 : FactsStmt) (h1 : CanonOptStmt) (h2 : RunsAlgStmt) (h4 : ConvStmt) (h5 : AgreeStmt)
    {n : ℕ} {S : Block C → View → Prop} {V : Lvl C} {scr : Block C → Bool → List Box → Steps (List (Option ℤ))}
    (hV : LvlGood n S V) (hP : PathsGood n S V) (hS : ScreenGood n S scr) {b : Block C} {v : View} (hb : S b v) (rev : Bool)
    (qs : List Req) (h : ∀ q ∈ qs, ReqOK n q) (hs : (qs.map Req.box).Pairwise Box.Before) :
    List.Forall₂ (fun q rs => Shows rs (v.gap n rev q) q.box.x0 q.box.x1 ∧ rs.IsChain fun r s => r.val ≠ s.val)
      qs (profilesWith V scr n b rev qs).val := by
  have hf := hV.frame b v hb
  have g := screened hS hb rev id qs h hs
  simp only [id] at g
  rw [profilesWith_val V scr n b rev qs _ rfl]
  generalize (scr b rev (qs.map fun q => q.box)).val = vs at g ⊢
  obtain ⟨l, el⟩ : ∃ l, l = qs.zip vs := ⟨_, rfl⟩
  rw [← el]
  have hl : l.Pairwise fun t t' => t.1.box.Before t'.1.box := by
    have : (l.map Prod.fst).Pairwise fun q q' : Req => q.box.Before q'.box := by
      rw [el, List.map_fst_zip g.length_eq.le]; exact List.pairwise_map.1 hs
    exact (List.pairwise_map (f := Prod.fst)).1 this
  let R : Req → List Run → Prop := fun q rs => Shows rs (dg n v rev q) q.box.x0 q.box.x1
  refine forall₂_zip_map (R := R) _ _ ?_ fun q hq rs hrs => full_good h2 h4 h0 hf rev (h q hq) hrs
  refine forall₂_unzip g.length_eq (el ▸ fill_spec _ _ l _ ?_ ?_)
  · -- certified boxes
    rintro ⟨q, o⟩ ht r hr
    rw [el] at ht
    have k := h q (List.of_mem_zip ht).1
    obtain ⟨c, rfl, rfl⟩ := Option.map_eq_some_iff.1 hr
    have hc := of_mem_zip g ht c rfl
    exact shows_one k.1.1 fun x hx hx' => gain_const hc k.1 _ hx hx'
  · -- undecided boxes
    have e : (l.filter fun t => (easyRuns ((mkJob (b.selD rev) t.1).val, t.2)).isNone) = l.filter fun t => t.2.isNone :=
      List.filter_congr fun t _ => Option.isNone_map
    rw [e]
    have hp := profGo_spec h0 h1 h5 hV hP hb rev (Nat.log 2 (n + 1) + 2)
      ((l.filter fun t => t.2.isNone).map fun t => ⟨(mkJob (b.selD rev) t.1).val, t.1.box.x0, t.1.box.x1⟩) ?_ ?_
    · generalize (profGo V b rev _ _).val = low at hp ⊢
      refine (List.forall₂_map_left_iff.1 hp).imp fun t rs htr => ?_
      simp only [mkJob_req] at htr
      exact htr
    · intro p hp
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
      have k := h t.1 (List.of_mem_zip (el ▸ (List.mem_filter.1 ht).1)).1
      refine ⟨⟨k, rfl, le_rfl, k.1.1, le_rfl⟩, ?_⟩
      have a1 : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have a2 : 2 ^ (Nat.log 2 (n + 1) + 2) = 2 * 2 ^ (Nat.log 2 (n + 1) + 1) := by rw [pow_succ]; ring
      have a3 := k.1.2.2.2
      have a4 := k.2.1
      have a5 := k.2.2.1
      simp only
      omega
    · rw [List.pairwise_map]
      exact (hl.sublist List.filter_sublist).imp fun hle => .inr hle

end V6

/-- **`AnswerStmt`**: from the steps, the paths and the screening of a level to the contract of its four procedures. -/
theorem answerStmt (h0 : FactsStmt) (h1 : CanonOptStmt) (h2 : RunsAlgStmt) (h3 : JobStmt) (h4 : ConvStmt) (h5 : AgreeStmt) :
    AnswerStmt := by
  intro C n S V scr hV hP hS
  refine ⟨fun b v hb rev x y lo hi h => ?_, hS, fun b v hb rev qs h hs => V6.points_good h0 h3 hV hP hS hb rev qs h hs,
    fun b v hb rev qs h hs => V6.profiles_good h0 h1 h2 h4 h5 hV hP hS hb rev qs h hs⟩
  have hf := hV.frame b v hb
  obtain ⟨-, -, -, -, ⟨-, t0, t1⟩, -⟩ := h0 C n b v hf rev
  obtain ⟨g1, g2⟩ := splitBest_val' (u := dirW n rev v.old) (v := v.next n rev) t0 t1 h
  rw [← hf.sel rev] at g1 g2
  exact ⟨g2, g1.trans g2.opt_eq⟩

end RangeLIS.Corridor.Alg
