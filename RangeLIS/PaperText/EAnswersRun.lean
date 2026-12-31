import RangeLIS.PaperText.EAnswersFile

/-!
# `E*.lean`, part 38: the whole structure of the text (the file and one epoch), its run against an adversary, and the outer world
-/

namespace RangeLIS.PaperText.Below
open Finset

namespace Whole

open RangeLIS.Gap (slotN slotN_le')
open RangeLIS.BelowHalf (File buildS assignS fileRun Proper Legal after buildS_spec FileInv file_run assignS_spec assignS_phases owners)
open E (Cont SortedFile arr arrAfter gridPts lisT Op Adversary)

/-! ### The structure -/

/-- **What the structure of the text keeps**: the file of lem:file, and one epoch with its snapshot. -/
structure Str (g : Par) {Q : ℕ} (χ : Fin Q → ℕ) where
  file : File
  mem : Mem g χ

/-- The preprocessing: "the file and the random numbers", and `Epoch` "at the very beginning", for the points of the file. -/
noncomputable def Str.start (g : Par) {Q : ℕ} (χ : Fin Q → ℕ) (A : ℕ → ℤ) : Str g χ :=
  let F := (buildS (arr g.n A)).val
  ⟨F, Mem.new g χ (gridPts g.n g.X (E.cont F.slots))⟩

/-- **`Assign(h,y)`**: "for each event of the file, a point `c*` that disappears or appears: …" (`Mem.event`). -/
noncomputable def Str.assign {g : Par} {Q : ℕ} {χ : Fin Q → ℕ} (σ : Str g χ) (h : ℕ) (y : ℤ) : Str g χ :=
  let R := (assignS σ.file (h - 1) y).val
  ⟨R.1, (R.2.map fun z => toEv (E.ev z)).foldl Mem.event σ.mem⟩

/-- **`Query(l,r)`**: "find the outer term of the pair `(l-1,r)`; read it …" -/
noncomputable def Str.ask {g : Par} {Q : ℕ} {χ : Fin Q → ℕ} (σ : Str g χ) (l r : ℕ) : ℕ := σ.mem.read ((l : ℤ) - 1) r

/-- One operation.  The state is: the structure, the array (it is not used by the structure), and the answers given so far, the newest first (`none`: an assignment is done). -/
noncomputable def operate {g : Par} {Q : ℕ} {χ : Fin Q → ℕ} : Op → Str g χ × (ℕ → ℤ) × List (Option ℕ) → Str g χ × (ℕ → ℤ) × List (Option ℕ)
  | .assign h y, (σ, A, seen) => (σ.assign h y, Function.update A h y, none :: seen)
  | .report l r, (σ, A, seen) => (σ, A, some (σ.ask l r) :: seen)

/-- **The run** against an adversary, after `t` operations.  The adversary sees the answers only. -/
noncomputable def play (g : Par) {Q : ℕ} (χ : Fin Q → ℕ) (A : ℕ → ℤ) (adv : Adversary) : ℕ → Str g χ × (ℕ → ℤ) × List (Option ℕ)
  | 0 => (Str.start g χ A, A, [])
  | t + 1 => operate (adv (play g χ A adv t).2.2) (play g χ A adv t)

/-- "all answers are right", for the first `t` operations: whenever the next operation is a report, the answer is `LIS(A[l..r])` for the array at that time. -/
def AllRight (g : Par) {Q : ℕ} (χ : Fin Q → ℕ) (A : ℕ → ℤ) (adv : Adversary) (t : ℕ) : Prop :=
  ∀ s < t, ∀ l r, adv (play g χ A adv s).2.2 = .report l r → (play g χ A adv s).1.ask l r = lisT (play g χ A adv s).2.1 l r

/-! ### The file after some assignments -/

/-- the file after the assignments `as` -/
def fileAt (n : ℕ) (A : ℕ → ℤ) (as : List (ℕ × ℤ)) : File := fileRun (buildS (arr n A)).val (as.map E.low)

variable {n : ℕ} {A : ℕ → ℤ}

/-- **lem:file with the number of slots**: `X = slotN n`, the length of the list of slots.  (`lem_file` says that there is such a number.  The proof is the same.) -/
theorem file_facts (hn : 1 ≤ n) (A : ℕ → ℤ) : (n ≤ slotN n ∧ slotN n ≤ 12 * n ∧ (buildS (arr n A)).val.slots.length = slotN n) ∧
    ∀ as : List (ℕ × ℤ), (∀ a ∈ as, 1 ≤ a.1 ∧ a.1 ≤ n) →
      (SortedFile n (slotN n) (arrAfter A as) (E.cont (fileAt n A as).slots) ∧ E.All n (E.cont (fileAt n A as).slots)) ∧
      ∀ (p : ℕ) (y : ℤ), 1 ≤ p → p ≤ n → ∀ R, R = (assignS (fileAt n A as) (p - 1) y).val →
        (R.2.map E.ev).length ≤ 4 * slotN n ∧ E.Ev.run (E.cont (fileAt n A as).slots) (R.2.map E.ev) = E.cont R.1.slots ∧
        (∀ x v z, R.2.map E.ev = x ++ v :: z → v.Ok n (slotN n) (E.Ev.run (E.cont (fileAt n A as).slots) x)) ∧
        ∀ x z, R.2.map E.ev = x ++ z → ∃ A', SortedFile n (slotN n) A' (E.Ev.run (E.cont (fileAt n A as).slots) x) := by
  have build := buildS_spec (arr n A)
  rw [E.length_arr] at build
  have len0 : (buildS (arr n A)).val.slots.length = slotN n := by have := build.1.length_slots; rwa [E.length_arr] at this
  have big : n ≤ slotN n := by
    have h2 := build.1.holds.1.length_eq
    rw [E.length_arr, List.length_range] at h2
    have h3 : (owners (buildS (arr n A)).val.slots).length ≤ (buildS (arr n A)).val.slots.length := List.length_filterMap_le ..
    omega
  refine ⟨⟨big, slotN_le' hn, len0⟩, fun as has => ?_⟩
  have has' : ∀ a ∈ as.map E.low, a.1 < (arr n A).length := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    rw [E.length_arr]; simp only [E.low]; have := has b hb; omega
  have inv : FileInv (arr n (arrAfter A as)) (fileAt n A as) := by rw [E.arr_run as A fun a ha => (has a ha).1]; exact (file_run (arr n A) _ has').1
  have len : (fileAt n A as).slots.length = slotN n := by rw [inv.length_slots, E.length_arr]
  have pr : Proper n (fileAt n A as).slots := by
    refine ⟨inv.holds.1.nodup_iff.2 List.nodup_range, fun p hp => ?_⟩
    have := List.mem_range.1 (inv.holds.1.subset hp)
    rwa [E.length_arr] at this
  refine ⟨⟨E.sorted_cont len pr (.of_owners inv.holds.2), E.all_cont inv.holds⟩, fun p y p1 p2 R hR => ?_⟩
  have hp : p - 1 < (arr n (arrAfter A as)).length := by rw [E.length_arr]; omega
  obtain ⟨-, s2, s3⟩ := assignS_spec inv hp y
  rw [E.length_arr] at s2
  obtain ⟨z₁, z₂, e, -, st1, st2⟩ := E.assign_sorted inv hp y
  have phases := (assignS_phases inv hp y).1
  rw [← hR] at s2 s3 e phases
  rw [E.length_arr] at phases
  have legal : ∀ x z, R.2 = x ++ z → Legal n (fileAt n A as).slots x := fun x z q => by rw [q] at s2; exact (E.Legal.left s2).1
  have proper : ∀ x z, R.2 = x ++ z → Proper n (after (fileAt n A as).slots x) := fun x z q => by
    have := (legal x z q).proper pr x.length
    rwa [List.take_length] at this
  refine ⟨?_, ?_, fun x v z q => ?_, fun x z q => ?_⟩
  · rw [List.length_map]; exact phases.trans (Nat.mul_le_mul_left 4 big)
  · rw [← E.cont_after _ _ s2]; exact congrArg _ s3
  · obtain ⟨x', w, q1, rfl, q2⟩ := List.map_eq_append_iff.1 q
    obtain ⟨v', z', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 q2
    rw [← E.cont_after _ _ (legal x' _ q1)]
    rw [q1] at s2
    exact E.ok_ev (by rw [E.length_after, len]) (E.Legal.left s2).2.1 (proper x' _ q1)
  · obtain ⟨x', w, q1, rfl, rfl⟩ := List.map_eq_append_iff.1 q
    rw [← E.cont_after _ _ (legal x' _ q1)]
    rcases List.append_eq_append_iff.1 (q1.symm.trans e) with ⟨u, rfl, -⟩ | ⟨u, rfl, rfl⟩
    · exact ⟨arrAfter A as, E.sorted_cont (by rw [E.length_after, len]) (proper x' _ q1) (st1 x' u rfl)⟩
    · refine ⟨Function.update (arrAfter A as) p y, E.sorted_cont (by rw [E.length_after, len]) (proper _ _ q1) ?_⟩
      rw [E.arr_update p1]; exact st2 u w rfl

/-! ### The outer world of lem:below-history -/

/-- assignments to positions of the array -/
abbrev Asg (n : ℕ) := {as : List (ℕ × ℤ) // ∀ a ∈ as, 1 ≤ a.1 ∧ a.1 ≤ n}

/-- the events of an operation; a report has none -/
def evsOf (n : ℕ) (A : ℕ → ℤ) (as : List (ℕ × ℤ)) : Op → List Ev
  | .assign h y => (assignS (fileAt n A as) (h - 1) y).val.2.map fun z => toEv (E.ev z)
  | .report _ _ => []

/-- the state after an operation -/
def nextOf (as : Asg n) : {o : Op // o.In n} → Asg n
  | ⟨.assign h y, k⟩ => ⟨as.1 ++ [(h, y)], fun a ha => by
      rcases List.mem_append.1 ha with ha | ha
      · exact as.2 a ha
      · rw [List.mem_singleton.1 ha]; exact k⟩
  | ⟨.report _ _, _⟩ => as

/-- **The file as the outer world**: a state is the list of the assignments done so far; the right answers are `LIS(A[l..r])`. -/
def world (n : ℕ) (A : ℕ → ℤ) : World {o : Op // o.In n} (Option ℕ) where
  F := Asg n
  init := ⟨[], fun _ h => by cases h⟩
  pts as := gridPts n (slotN n) (E.cont (fileAt n A as.1).slots)
  evs as o := evsOf n A as.1 o.1
  next as o := nextOf as o
  ans as o := match o.1 with
    | .assign _ _ => none
    | .report l r => some (lisT (arrAfter A as.1) l r)

theorem fileAt_snoc (as : List (ℕ × ℤ)) (h : ℕ) (y : ℤ) : fileAt n A (as ++ [(h, y)]) = (assignS (fileAt n A as) (h - 1) y).val.1 := by
  unfold fileAt fileRun; rw [List.map_append, List.foldl_append]; rfl

/-- one assignment, for the points -/
theorem assign_points (hn : 1 ≤ n) (as : Asg n) {h : ℕ} (y : ℤ) (h1 : 1 ≤ h) (h2 : h ≤ n) :
    gridPts n (slotN n) (E.cont (fileAt n A (as.1 ++ [(h, y)])).slots) = runEv (gridPts n (slotN n) (E.cont (fileAt n A as.1).slots)) (evsOf n A as.1 (.assign h y)) ∧
    OkRun (gridPts n (slotN n) (E.cont (fileAt n A as.1).slots)) (evsOf n A as.1 (.assign h y)) ∧ (∀ e ∈ evsOf n A as.1 (.assign h y), EvIn (slotN n) n e) ∧
    (evsOf n A as.1 (.assign h y)).length ≤ 4 * slotN n := by
  obtain ⟨f1, f2, f3, f4⟩ := ((file_facts hn A).2 as.1 as.2).2 h y h1 h2 _ rfl
  obtain ⟨g1, g2, g3⟩ := pts_run _ _ f3 f4
  have e : ((assignS (fileAt n A as.1) (h - 1) y).val.2.map E.ev).map toEv = evsOf n A as.1 (.assign h y) := by unfold evsOf; rw [List.map_map]; rfl
  rw [e] at g1 g2 g3
  rw [fileAt_snoc, ← f2]
  exact ⟨g1, g2, g3, by rw [← e, List.length_map]; exact f1⟩

/-- lem:file gives all that lem:below-history needs -/
theorem world_ok (hn : 1 ≤ n) (A : ℕ → ℤ) : (world n A).Ok (slotN n) where
  one := one_grid ((file_facts hn A).2 [] fun _ h => by cases h).1.1
  run as o _ := by
    obtain ⟨o, k⟩ := o
    cases o with
    | assign h y => exact (assign_points hn as y k.1 k.2).2.1
    | report l r => exact trivial
  next as o := by
    obtain ⟨o, k⟩ := o
    cases o with
    | assign h y => exact (assign_points hn as y k.1 k.2).1
    | report l r => rfl
  few as o := by
    obtain ⟨o, k⟩ := o
    cases o with
    | assign h y => exact (assign_points hn as y k.1 k.2).2.2.2
    | report l r => exact Nat.zero_le _

end Whole
end RangeLIS.PaperText.Below
