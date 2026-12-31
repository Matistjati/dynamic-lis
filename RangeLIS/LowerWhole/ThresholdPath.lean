module

public import RangeLIS.LowerWhole.ThresholdSwitch

/-!
# Every intermediate state of a threshold edit

`Passage` composes over concatenated scripts, recording the endpoint, the answers read,
legality and the two-length promise. We prove it for a switch between any two legal
configurations of the marker construction.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Threshold

theorem asg_append : ∀ o t : List WOp, asg (o ++ t) = asg o ++ asg t
  | [], _ => rfl
  | .report :: o, t => asg_append o t
  | .assign p y :: o, t => congrArg ((p, y) :: ·) (asg_append o t)

theorem asg_fill : ∀ (o : List WOp) (a : List ℤ), fill a (asg o) = after a o
  | [], _ => rfl
  | .report :: o, _ => asg_fill o _
  | .assign _ _ :: o, _ => asg_fill o _

theorem asg_write : ∀ ws : Writes, asg (writeOps ws) = ws
  | [] => rfl
  | (p, y) :: ws => congrArg ((p, y) :: ·) (asg_write ws)

def Fits (b : Block) (a : List ℤ) := lis a = b.height ∨ lis a = b.level

structure Passage (b : Block) (a : List ℤ) (o : List WOp) (c : List ℤ) (out : List ℕ) : Prop where
  last : after a o = c
  reports : lengths a o = out
  legal : WholeOps b.totalN o
  path : Path (Fits b) a (asg o)

namespace Passage

variable {b : Block} {a c d : List ℤ} {o t : List WOp} {l r : List ℕ}

theorem nil (h : Fits b a) : Passage b a [] a [] :=
  ⟨rfl, rfl, (fun _ _ he => by cases he), h⟩

theorem report (h : Fits b a) : Passage b a [.report] a [lis a] :=
  ⟨rfl, rfl, fun _ _ he => by simp at he, h⟩

theorem append (p : Passage b a o c l) (q : Passage b c t d r) :
    Passage b a (o ++ t) d (l ++ r) where
  last := by rw [after_append, p.last, q.last]
  reports := by rw [lengths_append, p.reports, p.last, q.reports]
  legal := wholeOps_append.mpr ⟨p.legal, q.legal⟩
  path := by
    rw [asg_append]
    exact p.path.append (by rw [asg_fill, p.last]; exact q.path)

end Passage
end Threshold

namespace Block

open Threshold

variable (b : Block)

/-- The mutable part, omitting the fixed prefix and final sentinel. -/
def ready (xs : List ℤ) : Prop :=
  (∀ x ∈ xs, x ≤ b.ceilingVal) ∧
  lis (xs.filter fun x => decide (x < b.ceilingVal)) ≤ b.height

def wrap (xs : List ℤ) := b.guardRun ++ (xs ++ [b.ceilingVal])

theorem ready_clear (xs : List ℤ) (i : ℕ) (h : b.ready xs) :
    b.ready (xs.set i b.ceilingVal) := by
  refine ⟨?_, (Threshold.monotone (sub_clear xs i b.ceilingVal)).trans h.2⟩
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with h' | h'
  · exact h.1 x h'
  · exact h'.le

theorem fits_wrap {xs : List ℤ} (h : b.ready xs) : Fits b (b.wrap xs) := by
  rw [Fits, wrap, b.guard_score _ h.1, level]
  have := h.2
  omega

theorem ready_middle (v : Vector) {j ℓ : ℤ} (hj : b.row j) (hl : b.group ℓ) :
    b.ready (b.middle v j ℓ) := by
  have hr : ∀ x ∈ b.middle v j ℓ, x ≤ b.ceilingVal :=
    fun _ hx => (b.middle_range v hj hl hx).2
  refine ⟨hr, ?_⟩
  have h := b.protected_score v hj hl
  dsimp only [protectedArr] at h
  rw [b.guard_score _ hr, level] at h
  omega

theorem fits_protected (v : Vector) {j ℓ : ℤ} (hj : b.row j) (hl : b.group ℓ) :
    Fits b (b.protectedArr v j ℓ) :=
  b.fits_wrap (b.ready_middle v hj hl)

theorem lift_edits {xs : List ℤ} {ws : Writes} (h : Path b.ready xs ws)
    (legal : Legal xs.length ws) :
    let edits := ws.map (fun p => (b.height + p.1, p.2))
    Path (Fits b) (b.wrap xs) edits ∧ fill (b.wrap xs) edits = b.wrap (fill xs ws) := by
  induction ws generalizing xs with
  | nil => exact ⟨b.fits_wrap h, rfl⟩
  | cons p ws ih =>
    obtain ⟨i, y⟩ := p
    have hi : i < xs.length := legal _ List.mem_cons_self
    have eq : (b.wrap xs).set (b.height + i) y = b.wrap (xs.set i y) := by
      unfold wrap
      rw [List.set_append_right _ _ (by rw [guard_len]; omega), guard_len, Nat.add_sub_cancel_left,
        List.set_append_left _ _ hi]
    have h' := ih h.2 (by
      rw [List.length_set]
      exact fun q hq => legal q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, Threshold.Path, fill, eq]
    exact ⟨⟨b.fits_wrap h.1, h'.1⟩, h'.2⟩

theorem switch_legal {xs : List ℤ} {ws : Writes} (hn : (b.wrap xs).length = b.totalN)
    (legal : Legal xs.length ws) (small : ∀ p ∈ ws, SmallVal b.totalN p.2) :
    WholeOps b.totalN (writeOps (b.switch ws)) := by
  simp only [wrap, List.length_append, b.guard_len, List.length_cons, List.length_nil] at hn
  intro i y hi
  rcases List.mem_append.mp (mem_writes.mp hi) with hi | hi
  · obtain ⟨p, hp, he⟩ := List.mem_map.mp hi
    have := legal p hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨by omega, b.ceiling_small⟩
  · obtain ⟨p, hp, he⟩ := List.mem_map.mp hi
    have := legal p hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨by omega, small p hp⟩

theorem passage_switch {xs ys : List ℤ} {ws : Writes}
    (hn : (b.wrap xs).length = b.totalN) (hx : b.ready xs) (hy : b.ready ys)
    (hw : fill xs ws = ys) (hu : Unique ws)
    (legal : Legal xs.length ws) (small : ∀ p ∈ ws, SmallVal b.totalN p.2) :
    Passage b (b.wrap xs) (writeOps (b.switch ws)) (b.wrap ys) [] := by
  have hp := (path_clear _ b.ready_clear hx ws).append
    (path_install _ b.ready_clear hu (by rw [hw]; exact hy))
  have hl : Legal xs.length (clearAt b.ceilingVal ws) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact legal q hq
  have step := b.lift_edits hp (hl.append legal)
  dsimp only at step
  rw [fill_append, cleared _ _ hu, hw, List.map_append, clearAt, List.map_map] at step
  refine ⟨?_, lengths_writes _ _, b.switch_legal hn legal small, ?_⟩
  · rw [after_writes]; exact step.2
  · rw [asg_write]; exact step.1

end Block
end RangeLIS.Lower.Whole
