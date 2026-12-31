import RangeLIS.Curve.QNetPrice
import RangeLIS.PaperText.FRanks

/-!
# P6, physical sources: the assumed operations exist

**Paper:** `lem:row-screen`, `cor:row-long`.

`NetSetting` is not contradictory: for all right roles and every possible sequence of events there are such tools, whose raw tests are the ordinary ones and fail at most four times for each event of their own role (`tools_exist`).  This says nothing about the price: the steps are not counted here.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Net

open RangeLIS.PaperText.Below
open RangeLIS.BelowHalf.Meet (Shape Mat)

/-- The least path of the source `v` to the height `j`, by its edges on the roles of a route. -/
noncomputable def wayOf (P : Finset Dot) (v : Dot) (z j : ℤ) (L : List Role) : List (Visit Unit) := L.map fun r => ⟨r, hgt P v z j r.x, hgt P v z j r.y, ()⟩

theorem way_joint {P : Finset Dot} {v : Dot} {z j : ℤ} : ∀ {L : List Role} {c : ℤ}, Linked c L z → Joint (wayOf P v z j L) j
  | [], _, _ => trivial
  | [r], _, h => by
    have e : r.y = z := h.2
    show hgt P v z j r.y = j
    rw [e, hgt_last]
  | r :: r' :: L, _, h => by
    refine ⟨?_, way_joint (L := r' :: L) h.2⟩
    show hgt P v z j r.y = hgt P v z j r'.x
    rw [h.2.1.1]

theorem tools_exist {N : Net} {h m n e e' : ℕ} {P : Finset Dot} {es : List Ev} (hN : N.Good h m) (one : OneEach P) (ok : OkRun P es) (size : h * es.length ≤ n) (names : N.n₁ - N.a + 1 ≤ 2 ^ e ∧ e ≤ DynLIS.CubeOuter.lg n + 2)
    (axes : 2 * (N.n₁ - N.a) + 2 * (N.e - N.d) + 1 ≤ 2 ^ e' ∧ e' ≤ DynLIS.CubeOuter.lg n + 3) :
    ∃ W : Tools Unit, NetSetting N (fun s => if s then runEv P es else P) (fun _ _ _ _ _ => True) W h m 0 0 0 0 (es.countP fun e => decide (Ev.InBox (N.v N.n₁).1 N.z N.d N.e e)) n e e'
      (fun r => 4 * es.countP fun e => decide (Ev.InBox r.x r.y N.d N.e e)) fun _ => 0 := by
  classical
  have ones : ∀ s : Bool, OneEach (if s then runEv P es else P) := fun s => by cases s; exacts [one, ok.one one]
  let bad : Role → Case Unit → Prop := fun r x => ∀ d, FlatOn (N.slabOf (fun s => if s then runEv P es else P) r).F (N.slabOf (fun s => if s then runEv P es else P) r).gain (x.box d)
  refine ⟨⟨fun s L => ⟨L.map fun x => (wayOf (if s then runEv P es else P) (N.v x.1) N.z x.2 (N.route x.1), N.last (if s then runEv P es else P) x.1 x.2), 0⟩, fun i => ⟨(N.v i).2, 0⟩, ⟨es.map fun e => e.c.1, 0⟩, fun c => ⟨N.roles.filter fun r => decide (r.Holds c), 0⟩,
    fun r L => ⟨L.map fun x => decide (bad r x), 0⟩⟩, ?_⟩
  refine
    { net := hN, one := ones, path := fun s L hL _ => ⟨?_, Nat.zero_le _⟩, low := fun i _ _ => ⟨rfl, le_rfl⟩
      at_ := fun c => ⟨(List.Nodup.of_map _ hN.ids).filter _, fun r => by simp [List.mem_filter], Nat.zero_le _⟩
      log := ⟨Nat.zero_le _, fun c y _ _ _ _ hn => ?_⟩, raw := fun r hr L _ ho => ⟨?_, ?_, Nat.zero_le _⟩
      masks := netMasks N h m P es hN one ok, size := by simpa using size, names := names, axes := axes }
  · rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro x hx
    obtain ⟨⟨h1, h2⟩, h3, -⟩ := hL x hx
    have h2 : x.1 ≤ N.n₁ := Int.lt_add_one_iff.1 h2
    have ro := hN.route x.1 h1 h2
    refine ⟨by simp [wayOf, List.map_map, Function.comp_def], way_joint ro, fun w hw => ?_, fun _ _ => trivial, rfl⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
    have b := (linked_bounds ro).2 r hr
    have so := hN.solid r ((hN.whole x.1 h1 h2 r).1 hr).1
    exact hgt_step (ones s).slotInj h3 b.1 so.le b.2 (by have := b.2; show r.x ≠ N.z; omega)
  · by_contra hc
    obtain ⟨e, he, ec⟩ := runEv_diff es P (c, y) (by simp only [Bool.false_eq_true, if_false, if_true] at hc; tauto)
    exact hn (List.mem_map.2 ⟨e, he, by rw [ec]⟩)
  · rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact fun x _ h => Test.plain (of_decide_eq_true h)
  · have so := hN.solid r (mem_touched.1 hr).1
    have hM := (Low.slab_near so.le N.d N.e es one ok).masks
    have one' : ∀ d, places (fun i : Fin L.length => ¬ FlatOn (N.slabOf (fun s => if s then runEv P es else P) r).F (N.slabOf (fun s => if s then runEv P es else P) r).gain ((L.get i).box d)) ≤ 2 * es.countP fun e => decide (Ev.InBox r.x r.y N.d N.e e) := fun d => by
      have q := nonflat_two hM (B := fun i : Fin L.length => (L.get i).box d) fun i i' hi => List.pairwise_iff_getElem.1 ho i i' i.2 i'.2 hi d
      refine (places_mono fun i hi hf => hi ?_).trans q
      obtain ⟨c, hc⟩ := hf
      exact ⟨c, fun x j hx hF => hc x j hx ⟨⟨hF.1, by have := hF.2.1; have := hF.2.2; show x < N.e + 1; omega⟩, hF.2.1, Int.lt_add_one_iff.2 hF.2.2⟩⟩
    have h1 := places_date _ one'
    have h2 := places_mono (P := fun i : Fin L.length => ¬ bad r (L.get i)) (Q := fun i => ∃ d, ¬ FlatOn (N.slabOf (fun s => if s then runEv P es else P) r).F (N.slabOf (fun s => if s then runEv P es else P) r).gain ((L.get i).box d)) fun i h => not_forall.1 h
    rw [places_get L fun x => ¬ bad r x] at h2
    rw [List.countP_map]
    have e : ((fun t : Bool => !t) ∘ fun x => decide (bad r x)) = fun x => decide (¬ bad r x) := funext fun x => by simp
    rw [e]
    omega

end RangeLIS.Curve.Net
