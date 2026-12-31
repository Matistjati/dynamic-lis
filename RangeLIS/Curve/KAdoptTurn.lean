import RangeLIS.Curve.PCellPass
import RangeLIS.Curve.KAdoptLists

/-!
# D4, one adoption: the change of one name at the entrances of its groups

**Paper:** `lem:high-step`.

"Its magnitude is at most `H` and its variation at most `2 H`": `turn_vary`, for each cut of the way; at the height of the vertex the change is `0`: `kept_low`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open RangeLIS.PaperText.Below
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Low (scores)
open RangeLIS.BelowHalf.Store (Splits)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B fan D : ℕ} {F : Flank A} {tms : ℕ → ℕ}

/-- No point is strictly above the vertex and not above its height. -/
theorem Flank.kept_low (t : ℕ) (c i : ℤ) : F.kept W t c i (F.at_ i).2 = 0 := by
  unfold Flank.kept scores; rw [ch_zero fun z => by have := z.2; simp only at this; omega]; rfl

/-- **The variation of the change at a cut.** -/
theorem Flank.turn_vary (h : F.Good Z W p k κ₀ B fan tms D) (hW : W.Ok B) {π t : ℕ} (hπ : π ≤ t) {i : ℤ} (hi : F.n₀ ≤ i ∧ i ≤ F.n₁) {j : ℕ} (hj : j < ((F.at_ i).1 :: (F.net.route i).map Role.y).length) {P : List Piece}
    (hP : let c := ((F.at_ i).1 :: (F.net.route i).map Role.y).getD j 0; Runs (fun x => F.kept W t c i x - F.kept W π c i x) (F.at_ i).2 F.J.e P) :
    let c := ((F.at_ i).1 :: (F.net.route i).map Role.y).getD j 0; vary (fun x => F.kept W t c i x - F.kept W π c i x) (F.at_ i).2 F.J.e ≤ 2 * (F.J.own W π t).length := by
  have net := h.net hW hπ
  have lab := h.labels i hi.1 hi.2
  obtain ⟨c1, c2⟩ := linked_cut (net.route i hi.1 hi.2)
  have now : runEv (F.J.file W π) (evsAt W.X W.n W.es F.J.g π t) = F.J.file W t := (Low.file_run hW.one hW.run hπ).2.2.symm
  set L := F.net.route i with hL
  set C := (F.at_ i).1 :: L.map Role.y with hC
  set cut : ℕ → ℤ := fun k => C.getD k 0 with hcut
  have f := h.field_good hW hπ
  have cuts : ∀ j < L.length, cut j ≤ cut (j + 1) := fun j hj => by
    obtain ⟨a, b, c⟩ := c1 j _ (List.getElem?_eq_getElem hj)
    show C.getD j 0 ≤ C.getD (j + 1) 0
    rw [show C.getD j 0 = _ from a, show C.getD (j + 1) 0 = _ from b]; exact c
  have ok : ((F.field W π t).src L.length cut (fun _ => i) i).Ok F.J.a := by
    refine ⟨f.one, f.run, cuts, fun _ _ => le_rfl, fun j hj i' a b => ?_, fun i' i'' a b c => ?_, fun i' a b => ?_, fun i' a b => ?_⟩
    · obtain rfl : i' = i := le_antisymm b a
      exact Pass.up_all (c := cut) (g := L.length) cuts (Nat.zero_le j) hj
    · obtain rfl : i' = i := le_antisymm (b.trans c) a
      obtain rfl : i'' = i' := le_antisymm c b
      exact ⟨le_rfl, le_rfl⟩
    · obtain rfl : i' = i := le_antisymm b a
      exact lab.2
    · obtain rfl : i' = i := le_antisymm b a
      exact lab.1.1
  have row : ((F.field W π t).src L.length cut (fun _ => i) i).row.Good (F.J.own W π t).length :=
    ok.good ((Pass.Field.count_mono le_rfl (show cut L.length ≤ F.J.b from (show cut L.length = F.J.b from c2).le)).trans_eq (Flank.field_count _ _))
  have turn : (((F.field W π t).src L.length cut (fun _ => i) i).row.turn j i) = fun x => F.kept W t (cut j) i x - F.kept W π (cut j) i x := funext fun x =>
    congrArg (fun P => scores P F.at_ (cut j) i x - scores (F.J.file W π) F.at_ (cut j) i x) now
  have hj' : j ≤ L.length := by rw [hC, List.length_cons, List.length_map] at hj; omega
  have := (row.runs_one hj' (i := i) ⟨le_rfl, le_rfl⟩ (P := P) (by rw [turn]; exact hP)).2
  rw [turn] at this
  exact this

/-- The names of `namesT`. -/
theorem Flank.sent (h : F.Good Z W p k κ₀ B fan tms D) (hW : W.Ok B) {π t : ℕ} (hπ : π ≤ t) {V : ℤ → List (List Piece)} {i : ℤ} (hi : F.n₀ ≤ i ∧ i ≤ F.n₁) (hw : (F.way i).roles = F.net.route i)
    (hV : let C := (F.at_ i).1 :: (F.net.route i).map Role.y; (V i).length = C.length ∧ ∀ j < C.length, Runs (fun x => F.kept W t (C.getD j 0) i x - F.kept W π (C.getD j 0) i x) (F.at_ i).2 F.J.e ((V i).getD j []) ∧ ((V i).getD j []).length ≤ 2 * (F.J.own W π t).length + 1) :
    Sent F (fun c i x => F.kept W t c i x - F.kept W π c i x) (F.J.own W π t).length V i := by
  have net := h.net hW hπ
  have li : Net.Linked (F.at_ i).1 (F.net.route i) F.J.b := net.route i hi.1 hi.2
  have c1 := (linked_cut li).1
  have sub : ((F.net.route i).map Role.id).Nodup := by
    have inj := List.inj_on_of_nodup_map h.below.2
    have nr : (F.net.route i).Nodup := by
      have s := fun r hr => net.solid r ((net.whole i hi.1 hi.2 r).1 hr).1
      have west : ∀ {L : List Role} {c z : ℤ}, Net.Linked c L z → (∀ r ∈ L, r.x < r.y) → L.Nodup := fun {L} => by
        induction L with
        | nil => exact fun _ _ => List.nodup_nil
        | cons r L ih =>
          intro c z l s
          refine List.nodup_cons.2 ⟨fun q => ?_, ih l.2 fun r hr => s r (List.mem_cons_of_mem _ hr)⟩
          have := linked_west l.2 r q
          have := s r List.mem_cons_self
          omega
      exact west li s
    exact nr.map_on fun a ha b hb e => inj ((net.whole i hi.1 hi.2 a).1 ha).1 ((net.whole i hi.1 hi.2 b).1 hb).1 e
  have lt : ∀ {j : ℕ} {r : Role}, (F.net.route i)[j]? = some r → j < ((F.at_ i).1 :: (F.net.route i).map Role.y).length := fun e => by
    have := (List.getElem?_eq_some_iff.1 e).1
    rw [List.length_cons, List.length_map]; omega
  refine ⟨⟨hw, sub⟩, by rw [hV.1, List.length_cons, List.length_map], (h.labels i hi.1 hi.2).2.2, fun j r e => ?_, fun c => by rw [Flank.kept_low, Flank.kept_low, sub_zero], fun r hr => ?_⟩
  · obtain ⟨a, b⟩ := hV.2 j (lt e)
    have cx := (c1 j r e).1
    rw [cx] at a
    exact ⟨a.1, b⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have e := List.getElem?_eq_getElem hj
    have v := Flank.turn_vary h hW hπ hi (lt e) (hV.2 j (lt e)).1
    have cx := (c1 j _ e).1
    dsimp only at v
    rw [cx] at v
    exact v

end RangeLIS.Curve.Ind.Tall
