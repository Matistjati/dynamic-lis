import RangeLIS.Machine.SafeAskScreen

/-!
# Word-size conditions of a query (6): single answers

`pointsWith_safe`: `points` is safe for ordered requests with values at most `n`, if the level (`LvlSafe`) and the screening (`ScreenSafe`) are. The new number is the best snapshot score in a
certified box plus the constant of the box: at most `2 n + n`. That the asks of the undecided boxes are asks for `paths` is as in `V6.points_good`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps RangeLIS.Corridor RangeLIS.Corridor.Alg C.RangeLIS C.RangeLIS.Steps C.RangeLIS.Corridor C.RangeLIS.Corridor.Alg

variable {σ : Setting} {n c : ℕ} {C : Type} {S : Block C → Alg.View → Prop} {V : Lvl C} {d₀ : Block C → Bool → List Mid → Prop} {d₁ : Block C → Bool → Ask → Prop}
  {d₂ : Block C → Bool → List (List ℕ × List ℕ) → Prop} {d₃ : Block C → Bool → List Box → Prop} {scr : Block C → Bool → List Box → Steps (List (Option ℤ))}
  {b : Block C} {v : Alg.View} {rev : Bool}

/-! ### The answers of the screening -/

/-- An answer is the difference of two scores of the block. -/
theorem screened_small (F : Frame n b v) (hS : ScreenGood n S scr) (hb : S b v) {qs : List Box} (hq : ∀ q ∈ qs, q.Good ∧ q.z1 ≤ n) (ho : qs.Pairwise Box.Before) :
    ∀ o ∈ (scr b rev qs).val, ∀ e, o = some e → |e| ≤ (n : ℤ) := fun o hm e he => by
  obtain ⟨q, hqm, H⟩ := mem_forall₂ (hS b v hb rev qs hq ho) o hm
  obtain ⟨L, L'⟩ := F.lengths rev
  obtain ⟨g1, g2, g3, g4⟩ := (hq q hqm).1
  have e := H e he q.x0 q.z1 le_rfl g1 g2 le_rfl (g3.trans g2)
  have t1 := T_between (dirW n rev v.new) q.x0 q.z1
  have t2 := T_between (dirW n rev v.old) q.x0 q.z1
  change T (dirW n rev v.new) _ _ - T (dirW n rev v.old) _ _ = _ at e
  have l1 : ((dirW n rev v.old).length : ℤ) ≤ n := by exact_mod_cast (Nat.le_add_right _ _).trans L
  have l2 : ((dirW n rev v.new).length : ℤ) ≤ n := by exact_mod_cast L'
  rw [← e, abs_le]
  constructor <;> omega

theorem fst_zip_sub {α β : Type} : ∀ (l : List α) (l' : List β), ((l.zip l').map Prod.fst).Sublist l
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: l, _ :: l' => (fst_zip_sub l l').cons_cons x

/-- The boxes of requests are boxes for the screening. -/
theorem box_ok {q : Req} (h : ReqOK n q) : q.box.Good ∧ q.box.z1 ≤ n := ⟨h.1, h.2.1.trans h.2.2.1⟩

/-! ### Single answers -/

theorem easyPoint_safe {T : Split} (h : SelGood n T) (hB : Ample σ n c) {a : Ask} (hJ : Words.weighted n n a.job) (hx : a.x ≤ n) {o : Option ℤ} (ho : ∀ e, o = some e → |e| ≤ (n : ℤ)) :
    easyPoint.Safe σ T (a, o) := by
  refine ⟨fun _ _ => top_safe h hB hJ _, ?_⟩
  rintro e he _ rfl
  have h1 := (top_small h.2 hJ hx).1
  exact hB.int ((abs_add_le _ _).trans ((add_le_add h1 (ho e he)).trans (by push_cast; omega)))

/-- **`points` is safe** under its contract. -/
theorem pointsWith_safe (hB : Ample σ n c) (hV : LvlGood n S V) (H : LvlSafe n c S V d₀ d₁ d₂) (hS : ScreenGood n S scr) (hs : ScreenSafe n c S scr d₃) (hb : S b v)
    {qs : List (Req × ℕ)} (h1 : ∀ q ∈ qs, ReqOK n q.1 ∧ q.1.box.x0 ≤ q.2 ∧ q.2 ≤ q.1.box.x1) (h2 : (qs.map fun q => q.1.box).Pairwise Box.Before)
    (h3 : ∀ q ∈ qs, Light n q.1.runs) (hc : (pointsWith V scr b rev qs).cost ≤ c) : pointsWith.Safe σ C V scr b rev qs d₀ d₁ d₂ d₃ := by
  have F := hV.frame b v hb
  have G := frame_selGood F rev
  obtain ⟨asks, ea⟩ : ∃ l, l = (traverseL (mkAsk (b.selD rev)) qs).val := ⟨_, rfl⟩
  have ea' : asks = qs.map fun q => (mkAsk (b.selD rev) q).val := by rw [ea, val_traverseL]
  have a1 : ∀ a ∈ asks, AskOK n b rev a ∧ Light n a.job.runs := fun a ha => by
    rw [ea'] at ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    obtain ⟨k1, k2, k3⟩ := h1 q hq
    exact ⟨⟨k1, k2, k3, rfl⟩, h3 q hq⟩
  have a2 : asks.Pairwise fun a a' => a.job.box.Before a'.job.box := by
    rw [ea', List.pairwise_map]; exact List.pairwise_map.1 h2
  have b1 : ∀ q ∈ asks.map fun a => a.job.box, q.Good ∧ q.z1 ≤ n := fun q hq => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
    exact box_ok (a1 a ha).1.1
  have b2 : (asks.map fun a => a.job.box).Pairwise Box.Before := List.pairwise_map.2 a2
  simp only [pointsWith, cost_bind, cost_tick, val_mapL] at hc
  rw [← ea] at hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine traverseL_safe σ fun q hq => mkJob_safe G hB (req_small (h1 q hq).1 (h3 q hq)) ?_
    have := cost_mem (mkAsk (b.selD rev)) hq
    simp only [mkAsk, cost_bind, cost_tick] at this
    omega
  · intros; exact mapL_safe σ fun _ _ => trivial
  · rintro _ rfl _ rfl
    rw [← ea]; exact hs b v hb rev (asks.map fun a => a.job.box) b1 b2 (by omega)
  · rintro _ rfl _ rfl _ rfl _ rfl
    rw [← ea]
    refine traverseL_safe σ fun t ht => ?_
    rw [V6.val_zipL] at ht
    obtain ⟨m1, m2⟩ := List.of_mem_zip (show (t.1, t.2) ∈ _ from ht)
    obtain ⟨w1, w2⟩ := ask_small' (a1 t.1 m1).1 (a1 t.1 m1).2
    exact easyPoint_safe G hB w1 w2 (screened_small F hS hb b1 b2 t.2 m2)
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl
    rw [← ea]
    have m : ∀ a ∈ (hardAsks (zipL asks (scr b rev (asks.map fun a => a.job.box)).val).val).val, a ∈ asks := fun a ha => by
      rw [V6.val_hardAsks, V6.val_zipL] at ha
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
      exact (List.of_mem_zip (show (t.1, t.2) ∈ _ from (List.mem_filter.1 ht).1)).1
    refine paths_safe hB hV H hb (fun a ha => (a1 a (m a ha)).1) ?_ (fun a ha => (a1 a (m a ha)).2) (by simp only [val_mapL]; omega)
    have sub : (hardAsks (zipL asks (scr b rev (asks.map fun a => a.job.box)).val).val).val.Sublist asks := by
      rw [V6.val_hardAsks, V6.val_zipL]
      exact (List.filter_sublist.map Prod.fst).trans (fst_zip_sub _ _)
    exact (a2.sublist sub).imp fun h => .inr h
  · intros; exact traverseL_safe σ fun _ _ => trivial

end RangeLIS.Machine
