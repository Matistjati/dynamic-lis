module

public import RangeLIS.Corridor.ValScreenCount
public import RangeLIS.Corridor.ValScreenTest
public import RangeLIS.Corridor.EditsRuns
public import RangeLIS.Corridor.Transfer
public import RangeLIS.Corridor.TransferJoin

/-!
# `ScreenStmt`

* `test_right`: an answer of `test` is the value of (present − snapshot) on the whole box.
* `test_none`: if `test` leaves a box undecided, then stages 1 and 2 (`agreed`) did, or the difference is not constant on the box.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

namespace V8

open Steps

variable {C : Type} {n : ℕ} {S : Block C → View → Prop} {V : Lvl C} {b : Block C} {v : View}

section
variable (h0 : FactsStmt) (h1 : CanonOptStmt) (h2 : AgreeStmt) (hV : LvlGood n S V) (hP : PathsGood n S V) (hb : S b v) (rev : Bool)
include h0 h1 h2 hV hP hb

/-- **The test is right.** -/
theorem test_right : Right (dif n v rev) n (test V b rev) := by
  intro qs hq
  obtain ⟨e1, _, e3⟩ := tested_spec (rev := rev) h2 hV hP hb hq
  rw [test_val h0 h1 h2 hV hP hb hq]
  suffices h : List.Forall₂ (fun q o => ∀ c, o = some c → Const (dif n v rev) q c) ((tested V b rev qs).map Prod.fst)
      ((tested V b rev qs).map (finish (dif n v rev))) by rwa [e1] at h
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  rintro ⟨q, p, o⟩ ht c hc
  obtain ⟨H, hs⟩ := e3 _ ht
  have hG := (hq.1 q (e1 ▸ List.mem_map_of_mem (f := Prod.fst) ht)).1
  rw [finish_eq] at hc
  have key : o = some c ∧ (missB p = true → dif n v rev q.x0 q.z1 = c ∧ dif n v rev q.x1 q.z0 = c) := by
    split_ifs at hc with hm
    · obtain ⟨g1, g2⟩ := Option.filter_eq_some_iff.1 hc
      have g3 := of_decide_eq_true g2
      exact ⟨g1, fun _ => ⟨g3.1.symm, g3.2.symm⟩⟩
    · exact ⟨hc, fun h => absurd h hm⟩
  obtain ⟨f1, f2, c1, c2⟩ := hs c key.1
  exact H.const h0 h1 (hV.frame b v hb) hG f1 f2 c1 c2 fun hm => key.2 (H.missB.2 hm)

theorem test_length {qs : List Box} (hq : Batch n qs) :
    (test V b rev qs).val.length = qs.length ∧ (agreed V b rev qs).length = qs.length := by
  obtain ⟨e1, e2, _⟩ := tested_spec (rev := rev) h2 hV hP hb hq
  have h := congrArg List.length e1
  rw [List.length_map] at h
  rw [test_val h0 h1 h2 hV hP hb hq, ← e2, List.length_map, List.length_map]
  exact ⟨h, h⟩

/-- **An undecided box**: stages 1 and 2 left it undecided, or the difference is not constant on it. -/
theorem test_none {qs : List Box} (hq : Batch n qs) :
    List.Forall₂ (fun q (r : Option ℤ × Option ℤ) => r.2 = none → r.1 = none ∨ ¬ ∃ c, Const (dif n v rev) q c) qs
      ((agreed V b rev qs).zip (test V b rev qs).val) := by
  obtain ⟨e1, e2, e3⟩ := tested_spec (rev := rev) h2 hV hP hb hq
  rw [test_val h0 h1 h2 hV hP hb hq, ← e2, List.zip_map']
  suffices h : List.Forall₂ (fun q (r : Option ℤ × Option ℤ) => r.2 = none → r.1 = none ∨ ¬ ∃ c, Const (dif n v rev) q c)
      ((tested V b rev qs).map Prod.fst) ((tested V b rev qs).map fun t => (t.2.2, finish (dif n v rev) t)) by rwa [e1] at h
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  rintro ⟨q, p, o⟩ ht hc
  obtain ⟨H, hs⟩ := e3 _ ht
  have hG := (hq.1 q (e1 ▸ List.mem_map_of_mem (f := Prod.fst) ht)).1
  dsimp only at hc ⊢
  rw [finish_eq] at hc
  cases o with
  | none => exact Or.inl rfl
  | some c =>
    right
    rintro ⟨e, he⟩
    split_ifs at hc with hm
    have hx := H.apart h0 h1 (hV.frame b v hb) hG (H.missB.1 hm)
    obtain ⟨g1, g2, g3, g4⟩ := hG
    have c1 := (hs c rfl).2.2.1
    rw [now_score g3 H.now0, old_score g3 H.old0] at c1
    have i0 : dif n v rev q.x0 q.z0 = e := he _ _ le_rfl g1 le_rfl g2 g3
    have i1 := he q.x0 q.z1 le_rfl g1 g2 le_rfl (g3.trans g2)
    have i2 := he q.x1 q.z0 g1 le_rfl le_rfl g2 hx
    have i3 : c = e := c1.symm.trans i0
    simp [Option.filter, i1, i2, i3] at hc

omit h1 h2 hP in
open Classical in
/-- On at most two boxes for every edit the difference is not constant. -/
theorem nonconst_le {qs : List Box} (hq : Batch n qs) :
    (qs.filter fun q => ¬ ∃ c, Const (dif n v rev) q c).length ≤ 2 * v.d := by
  obtain ⟨d, hd, he⟩ := (h0 C n b v (hV.frame b v hb) rev).2.2.2.2.2.2.2
  refine (nonconstStmt transferStmt concatStmt d _ _ he (qs.filter fun q => ¬ ∃ c, Const (dif n v rev) q c) (fun q hq' => ?_)
    (hq.2.sublist List.filter_sublist)).trans (Nat.mul_le_mul_left 2 hd)
  obtain ⟨i1, i2⟩ := List.mem_filter.1 hq'
  exact ⟨(hq.1 q i1).1, of_decide_eq_true i2⟩

end

end V8

open V8

/-- **`ScreenStmt`.** -/
theorem screenStmt (h0 : FactsStmt) (h1 : CanonOptStmt) (h2 : AgreeStmt) : ScreenStmt := by
  intro C n S V hV hP b v hb rev qs hG hB
  have hq : Batch n qs := ⟨hG, hB⟩
  have F := hV.frame b v hb
  by_cases hd : b.d = 0
  · have e := (h0 C n b v F rev).2.2.2.2.2.2.1 (F.d ▸ hd)
    dsimp only
    rw [hd, screenWith_zero, List.forall₂_map_right_iff, List.forall₂_same]
    intro q _ c hc x z _ _ _ _ _
    dsimp only
    rw [e, sub_self]
    exact Option.some.inj hc
  · exact screenWith_right (test_right h0 h1 h2 hV hP hb rev) hd qs hq

end RangeLIS.Corridor.Alg
