import RangeLIS.Short.VoteSharp
import RangeLIS.Short.VoteLemma

/-!
# Short proof, §12.5: the assumptions of `lem_group_boxes` hold for a real group, and a box is accepted

The group of `VoteExample`: the points `4, 5, 2, 1` at the save, `4, 5, 2, 3, 1` now, one name, one marked high term, one layer with the pivots `(5,1), (3,2), (1,4)`, which hits every pair at both dates, so `m = 0`.  One event, so `ΔF^f` is `1` at the ends `3, 4`.
* `ok_real`, `changes_real`: the structures `GroupStep.Ok` and `GroupStep.Changes` are not empty, with a high term.
* `box_real`: the box with the ends `3 … 4` satisfies `Work.Good`, and the tests return the right constant `1`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Pass.VoteExample

open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Mat)

/-- The group at both dates with its one term, which is the only one of its node `[0,5]`. -/
def H : GroupStep Unit fun _ => Unit := ⟨grp Zo, grp Zn, fun _ => ⟨tm, 0, 5, 0⟩, fun _ _ => layG Zo, fun _ _ => layG Zn, 0⟩

open Classical in
theorem ok_real : H.Ok fun _ => True where
  old := setup.ok
  new := setup.ok'
  same := setup.same
  range := by decide
  term := fun _ _ => setup.term
  layO := fun _ _ _ => layG_ok (Or.inl rfl)
  layN := fun _ _ _ => layG_ok (Or.inr rfl)
  piv := fun _ _ _ => rfl
  denseO := fun _ _ x z hx hz => (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun _ _ h => h (good_hits hx hz).1)).le
  denseN := fun _ _ x z hx hz => (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun _ _ h => h (good_hits hx hz).2)).le

/-- The one event: `(4,3)` appears. -/
theorem dates : Dates 1 Zo Zn :=
  Dates.came (Z' := Zo) (4, 3) (Dates.refl (by unfold WaveLIS.Sorted; decide +kernel) (by decide +kernel)) (by unfold WaveLIS.Sorted; decide +kernel) (by decide +kernel) (by decide +kernel)

theorem marks_good : RangeLIS.BelowHalf.Sel.Marks 0 5 1 3 good where
  col := fun p h1 h2 => by
    obtain rfl | rfl | rfl : p = 1 ∨ p = 2 ∨ p = 3 := by omega
    all_goals decide
  nw := fun p q hp hq h => by
    obtain ⟨p1, p2⟩ := hp
    obtain ⟨q1, q2⟩ := hq
    obtain rfl | rfl | rfl : p = 1 ∨ p = 2 ∨ p = 3 := by omega
    all_goals obtain rfl | rfl | rfl : q = 1 ∨ q = 2 ∨ q = 3 := by omega
    all_goals first | exact absurd h (by decide) | exact ⟨by decide, by decide⟩

theorem changes_real : H.Changes (fun _ => True) 0 1 1 1 1 1 (fun _ => F) (fun _ _ _ => False) (fun _ _ => True) := by
  have s := steep_a_path (Ω := Ω) dates (by decide +kernel) 0 0 1 5 (by norm_num) marks_good
  have s' := steep_a_path (Ω := Ω) dates (by decide +kernel) 0 5 0 5 (by norm_num) marks_good
  refine ⟨⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ => ord_iff.1 ok_real.new.famF⟩, rfl, rfl, s'.1, ⟨fun _ => show (((0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 5) ∧ (0 : ℤ) ≤ 1 ∧ (5 : ℤ) ≤ 5) by decide, fun _ => show 0 < 1 by decide, fun _ _ _ => Or.inl rfl, fun _ => by simp⟩, fun _ => ⟨0, trivial⟩, fun _ => by simp, fun _ _ _ => ?_, fun _ _ _ => ?_⟩
  · have key : ∀ n, n = 1 → Curve.Path (full 0 0 1 3) n (layG Zo).fl (layG Zn).fl := fun n e => by rw [e]; exact s.2.1
    exact key _ (by simp)
  · have key : ∀ n, n = 1 → Curve.Path (full 1 3 1 5) n (layG Zo).sl (layG Zn).sl := fun n e => by rw [e]; exact s.2.2.1
    exact key _ (by simp)

/-- The box: the name `1`, the ends `3 … 4`. -/
def jb : Job := ⟨2, 2, 0, 0, 1, 1, some 0, some 1⟩
def wk : Work Unit fun _ => Unit := ⟨⟨1, 1, 3, 4⟩, 0, 0, 0, 0, 0, 1, 1, .high (), none, fun _ _ => some jb⟩

theorem w_good (Z : List (ℤ × ℤ)) (i p : ℤ) : (layG Z).w tm.X₀ tm.X₁ F i p = F i 0 + (layG Z).fl 0 p := (one_site fun x => F i x + (layG Z).fl x p).mx

theorem three : ∀ q : ℤ, 1 ≤ q → q ≤ 3 → q ∈ [(1 : ℤ), 2, 3] := fun q h1 h2 => by simp; omega

theorem site_real {Z : List (ℤ × ℤ)} (hZ : Z = Zo ∨ Z = Zn) {z : ℤ} (hz : z = 3 ∨ z = 4) : (grp Z).SiteOf 1 z 0 := by
  refine lbest_test (R := [0, 1, 2, 3, 4, 5]) (fun y (h1 : 0 ≤ y) (h2 : y ≤ 5) => by simp; omega) (show (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 5 by decide) ?_
  rcases hZ with rfl | rfl <;> rcases hz with rfl | rfl <;> decide +kernel

theorem val_real {z : ℤ} (hz : z = 3 ∨ z = 4) : 1 = (grp Zn).val 1 z - (grp Zo).val 1 z := by
  have a := (site_real (Or.inr rfl) hz).mx
  have b := (site_real (Or.inl rfl) hz).mx
  refine Eq.trans ?_ (congrArg₂ (· - ·) a b).symm
  rcases hz with rfl | rfl <;> decide +kernel

/-- The first contact now of `(0,3)` and of `(0,4)` is the pivot `2`. -/
theorem contact_real {z : ℤ} (hz : z = 3 ∨ z = 4) : (layG Zn).First (T Zn) 0 z 2 := by
  refine ⟨by rcases hz with rfl | rfl <;> decide +kernel, fun q h => ?_⟩
  by_contra c
  have h1 : 1 ≤ q := h.1.1
  obtain rfl : q = 1 := by omega
  rcases hz with rfl | rfl <;> exact absurd h (by decide +kernel)

theorem pivot_real {Z : List (ℤ × ℤ)} {z s : ℤ} (hz : z = 3 ∨ z = 4) (h : Z = Zo ∧ s = 1 ∨ Z = Zn ∧ s = 2) : LBest 1 3 (fun p => (layG Z).w tm.X₀ tm.X₁ F 1 p + (layG Z).sl p z) s := by
  simp only [w_good]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with rfl | rfl <;> exact lbest_test three (by decide) (by decide +kernel)

theorem good_real : wk.Good H fun _ => True where
  ne := by decide
  names := by decide
  ends := by decide
  site₁ := site_real (Or.inr rfl) (Or.inl rfl)
  site₂ := site_real (Or.inr rfl) (Or.inr rfl)
  old₁ := site_real (Or.inl rfl) (Or.inl rfl)
  old₂ := site_real (Or.inl rfl) (Or.inr rfl)
  const := fun _ _ _ _ => sub_self _
  fst := val_real (Or.inl rfl)
  lst := val_real (Or.inr rfl)
  cut := fun h => by cases h
  low := fun h => by cases h
  high := fun _ _ => by
    refine ⟨trivial, fun x z h => ⟨h.1, ?_⟩, fun _ j hj => ?_⟩
    · have h1 : (3 : ℤ) ≤ z := h.2.1
      have h2 : z ≤ (4 : ℤ) := h.2.2
      exact ⟨show (1 : ℤ) ≤ z by omega, show z ≤ (5 : ℤ) by omega⟩
    · obtain rfl : jb = j := Option.some.inj hj
      refine ⟨contact_real (Or.inl rfl), contact_real (Or.inr rfl), one_site _, one_site _, pivot_real (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩), pivot_real (Or.inr rfl) (Or.inl ⟨rfl, rfl⟩), fun c hc x p hx hp => ?_, fun c hc p z hp hz => ?_⟩
      · obtain rfl : (0 : ℤ) = c := Option.some.inj hc
        obtain rfl : x = 0 := le_antisymm hx.2 hx.1
        obtain rfl : p = 2 := le_antisymm hp.2 hp.1
        show (layG Zn).fl 0 2 - (layG Zo).fl 0 2 = 0
        decide +kernel
      · obtain rfl : (1 : ℤ) = c := Option.some.inj hc
        obtain rfl : p = 2 := le_antisymm hp.2 hp.1
        have h1 : (3 : ℤ) ≤ z := hz.1
        have h2 : z ≤ (4 : ℤ) := hz.2
        show (layG Zn).sl 2 z - (layG Zo).sl 2 z = 1
        obtain rfl | rfl : z = 3 ∨ z = 4 := by omega
        all_goals decide +kernel

theorem g_real {z : ℤ} (hz : z = 3 ∨ z = 4) : (layG Zn).g tm.X₀ tm.X₁ F 1 z - (layG Zo).g tm.X₀ tm.X₁ F 1 z = 1 := by
  have a := (pivot_real hz (Or.inr ⟨rfl, rfl⟩)).mx
  have b := (pivot_real hz (Or.inl ⟨rfl, rfl⟩)).mx
  unfold Layer.g
  refine (congrArg₂ (· - ·) a b).trans ?_
  beta_reduce
  rw [w_good, w_good]
  rcases hz with rfl | rfl <;> decide +kernel

/-- The layer returns `1`. -/
theorem vote_real : wk.vote H () () = some 1 := by
  have w0 : (layG Zn).w tm.X₀ tm.X₁ F 1 2 - (layG Zo).w tm.X₀ tm.X₁ F 1 2 = 0 := by rw [w_good, w_good]; decide +kernel
  have a : (jb.fstItem tm F F (layG Zo) (layG Zn) ⟨1, 1, 3, 4⟩ 0 0 0).accept = some 0 := accept_some.2 ⟨0, 0, rfl, rfl, rfl, Or.inl w0, w0⟩
  have b : (jb.sndItem tm F F (layG Zo) (layG Zn) ⟨1, 1, 3, 4⟩ 0 0 0).accept = some 1 := accept_some.2 ⟨0, 1, a, rfl, (g_real (Or.inl rfl)).trans (g_real (Or.inr rfl)).symm, Or.inl (g_real (Or.inl rfl)), g_real (Or.inl rfl)⟩
  exact b

/-- **The box is accepted with the right constant**, by one vote (`m = 0`). -/
theorem box_real : wk.out H = some 1 ∧ ∀ i z, wk.B.Has i z → H.G.val i z - H.Go.val i z = 1 := by
  have o : wk.out H = some 1 := by
    unfold Work.out
    simp only [wk]
    refine if_pos ⟨rfl, 1, ?_, Or.inl rfl⟩
    refine Finset.card_pos.2 ⟨(), Finset.mem_filter.2 ⟨Finset.mem_univ _, vote_real⟩⟩
  have r := lem_group_boxes (q := 1) (fun _ => by simp) ok_real changes_real (L := [wk]) (fun w hw => by rw [List.mem_singleton.1 hw]; exact good_real) (List.pairwise_singleton _ _) fun w hw _ _ => by
    rw [List.mem_singleton.1 hw]
    exact Finset.card_pos.2 ⟨(), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  exact ⟨o, r.1 wk (List.mem_singleton.2 rfl) 1 o⟩

end RangeLIS.Short.Pass.VoteExample
