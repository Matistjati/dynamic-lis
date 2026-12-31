import RangeLIS.Machine.CubeRoomDefs

/-!
# One assignment of `cubeSpace`, word by word

`stepS_code`: what the words of the new state are, in terms of the words of the old one. Of `serve` and of what is in `next` only the reach is known. Either (`stayP`) the clock is one more, and both reach at most a
little more than before; or (`turnP`) the clock is 0, `serve` is what was in `next`, and the new job was made from the list `a` in `next`, the log, and constants.
So nothing of the old `serve` can be reached after the end of a period. The reason is in the program: the job is ordered by a function of its own (`orderRenew`), and `O.start`, `O.step` are closures, whose
bodies do not see the environment of the caller.

"A little more" is a constant (sizes of programs) and three pairs for each step, some times.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.CubeRoom

open V State Space
open C.DynLIS.CubeOuter

variable {σ : Setting} {M : Final.Machine} {T : ℕ} {RO Rω Ss Sj Sl Sg Sa Sr X Y Z lK j : ℕ} {m age : ℕ} {J P : Pr} {vr vr' vo : V} {a b c f w g o : V}

/-- Follow a way into the argument. -/
macro "go" : tactic => `(tactic| repeat first | exact HT.path_fst | exact HT.path_snd | exact HT.path_reach _ | apply HT.path_false | apply HT.path_true)

/-- The sizes of the programs that are not looked into. -/
noncomputable def sizes (lK : ℕ) : ℕ := (LaterRule.goC lK).pairs + (Space.orderRenew.code (lK := lK)).pairs + Space.renewS.code.pairs + 1000

/-- The next structure: in the making (`Sl`: the two lists), or running (`Sa`: the list). -/
def makingP (Sj Sl : ℕ) : Pr := .pair (.num 0) (.pair (.reach Sj) (.reach Sl))
def runningP (Sg Sa : ℕ) : Pr := .pair (.num 1) (.pair (.reach Sg) (.reach Sa))

/-- The arguments of `nextS`. -/
def argN (m : ℕ) (RO Rω : ℕ) (age : ℕ) (vr : V) (Sr : ℕ) (J : Pr) : Pr :=
  .pair (.num m) (.pair (.reach 0) (.pair (.reach RO) (.pair (.reach Rω) (.pair (.reach 0) (.pair (.reach 0) (.pair (.num age) (.pair (.tree vr Sr) J)))))))

/-- What `nextS` returns, with its count: `X` for the structure or its job, `Y` for the lists. -/
def nextQ (X Y : ℕ) : Pr := .pair (.pair .any (.pair (.reach X) (.reach Y))) .any

/-- Read an array, and write into it; the arguments are there already. -/
noncomputable def readC : V := seq (seq args3 C.RangeLIS.Machine.Arr.getD.code) fst
noncomputable def writeC : V := both (seq (seq args3 C.RangeLIS.Machine.Arr.set.code) fst) (quote (int 1))

/-- A number reaches nothing. -/
theorem num_reach (h : HT M T c P (.num m)) : HT M T c P (.reach 0) := h.weaken (fun _ _ => id) fun _ _ i => i ▸ Rch.num _

section
attribute [local irreducible] LaterRule.goC Space.orderRenew.code Space.renewS.code C.RangeLIS.Machine.Arr.getD.code C.RangeLIS.Machine.Arr.set.code

/-- The next structure is in the making. The two lists count (`h₂`) only if it is made at once: they are not added to what the job reaches in every assignment. -/
theorem next_making (h₁ : Sj + sizes lK + 6 * T ≤ X) (h₂ : 2 * Sl + RO + Rω + sizes lK + 3 * T ≤ X) (hY : X + 2 * Sl + 1 ≤ Y) :
    HT M T (Space.nextS.code (lK := lK)) (argN m RO Rω age vr Sr (makingP Sj Sl)) (nextQ X Y) := by
  unfold sizes at h₁ h₂
  unfold Space.nextS.code
  refine HT.seq (HT.both (A := makingP Sj Sl) (by unfold argN; go) HT.ident) (HT.sw_zero ?_)
  -- the job pays
  refine HT.bind (A := .reach (Sj + 0 + 1 + (LaterRule.goC lK).pairs + 3 * T)) (HT.on (HT.pr ?_ ?_)) ?_
  · go
  · unfold argN; go
  -- is it the middle of the period?
  refine HT.seq (HT.both HT.any HT.ident) (HT.branch ?_ ?_)
  · refine HT.cases_reach (HT.on (HT.path_false (HT.path_reach [false]))) ?_ ?_
    · -- finished
      refine HT.seq (HT.both (HT.path_false (HT.path_reach [false])) HT.ident) (HT.both (HT.both HT.any (HT.both (HT.up (HT.path_false (HT.path_reach [false])) ?_)
        (HT.up (HT.path_false (HT.path_reach [true])) ?_))) HT.any)
      all_goals simp only [LaterRule.ifHalt, haltC, tst, Machine.seq, Machine.both, Machine.branch, Machine.quote, path, Machine.fst, Machine.snd, Machine.ident, prim, Rule.bin, V.pairs]; omega
    · -- late: made at once
      refine HT.bind (HT.on (HT.pr (S₁ := 0) ?_ (HT.pr (S₁ := 0) ?_ (HT.pr (S₁ := RO) ?_ (HT.pr (S₁ := Rω) ?_ (HT.pr (S₁ := 0) ?_ (HT.pr (S₁ := Sl) (S₂ := Sl) ?_ ?_)))))))
        (HT.both (HT.both HT.any (HT.both (HT.up (HT.seq (HT.path_false (HT.path_reach [false])) HT.fst_reach) ?_)
          (HT.up (HT.seq (HT.path_false (HT.path_reach [false])) HT.snd_reach) ?_))) HT.any)
      · apply num_reach (m := m); unfold argN; go
      all_goals first | omega | (unfold argN; go)
  · -- not yet
    refine HT.both (HT.both HT.any (HT.both (HT.up (HT.path_false (HT.path_reach [false])) (by omega)) (HT.up (S := Sl + Sl + 1) (HT.pr ?_ ?_) (by omega)))) HT.any
    · go
    · go

/-- `O.step ω g o`, by three calls. -/
theorem step_call {R₁ R₂ R₃ R₄ : ℕ} (hf : HT M T f P (.reach R₁)) (hw : HT M T w P (.reach R₂)) (hg : HT M T g P (.reach R₃)) (ho : HT M T o P (.reach R₄))
    (le : R₁ + R₂ + R₃ + R₄ + 6 + 9 * T ≤ X) :
    HT M T (seq (both (seq (both (seq (both f w) call) g) call) o) call) P (.reach X) := HT.up (HT.app (HT.app (HT.app hf hw) hg) ho) (by omega)

/-- What is in cell `i` of the ring is one pair (or nothing). -/
def Small (σ : Setting) (vr : V) (i : ℕ) : Prop := ∃ v j, v.pairs ≤ 1 ∧ (step σ)^[j] (run readC (pair vr (pair (int i) (pair (int ((0 : ℕ) : ℤ)) (int 0)))) (int 0)) = ret v (int 0)

theorem look {i : ℕ} (ag : Sim.Matches σ M) (s : Small σ vr i) (hr : HT M T a P (.tree vr Sr)) (hi : HT M T b P (.num i)) :
    HT M T (seq (both a (both b (both (quote (int ((0 : ℕ) : ℤ))) (quote (int 0))))) readC) P (.reach 1) := by
  obtain ⟨v, j, h1, h2⟩ := s
  refine HT.seq (Q := .tree (pair vr (pair (int i) (pair (int ((0 : ℕ) : ℤ)) (int 0)))) (Sr + (0 + (0 + 0 + 1) + 1) + 1)) ((hr.both (hi.both (HT.const.both HT.const))).weaken (fun _ _ => id) fun h w p => ?_)
    ((HT.ev ag h2).weaken (fun _ _ => id) fun _ _ p => (Rch.tree p.1).le h1)
  exact join (pair_mono (fun _ _ => id) (fun _ _ p => join (pair_mono (fun _ _ => of_num) (fun _ _ p => join (pair_mono (fun _ _ => of_num) (fun _ _ => of_num) p)) p)) p)

/-- The place in the ring, from the clock. -/
theorem place (le : m ≤ age) (ha : HT M T a P (.num age)) (hm : HT M T b P (.num m)) :
    HT M T (Rule.bin 5 (quote (int ((2 : ℕ) : ℤ))) (seq (both (Rule.bin 7 a b) ident) (branch (quote (int 0)) (Rule.bin 4 a b)))) P (.num ((2 * (age - m) : ℕ) : ℤ)) := by
  refine HT.bin (o := 5) (p := ((2 : ℕ) : ℤ)) (q := ((age - m : ℕ) : ℤ)) (by omega) (by push_cast; rfl) HT.const ?_
  refine HT.seq (HT.both (HT.bin (o := 7) (r := 0) (by omega) ?_ ha hm) HT.ident) (HT.branch_zero (HT.bin (o := 4) (by omega) ?_ ha hm))
  · change some (if (age : ℤ) < m then (1 : ℤ) else 0) = _
    rw [ite_eq_right (by omega)]
  · change some ((age : ℤ) - m) = _
    rw [Nat.cast_sub le]

theorem next_running (ag : Sim.Matches σ M) (le : m ≤ age) (s₁ : Small σ vr (2 * (age - m))) (s₂ : Small σ vr (2 * (age - m) + 1)) (hX : Sg + 2 * (RO + Rω + sizes lK + 12 * T) ≤ X) :
    HT M T (Space.nextS.code (lK := lK)) (argN m RO Rω age vr Sr (runningP Sg Sa)) (nextQ X Sa) := by
  unfold sizes at hX
  unfold Space.nextS.code
  refine HT.seq (HT.both (A := runningP Sg Sa) (by unfold argN; go) HT.ident) (HT.sw_one ?_)
  refine HT.bind (A := .reach (Sg + (RO + Rω + 7 + 9 * T))) (step_call (R₁ := RO) (R₂ := Rω) (R₃ := Sg) (R₄ := 1) ?_ ?_ ?_ (look (Sr := Sr) ag s₁ ?_ (place le ?_ ?_)) ?_) ?_
  · refine HT.seq (Q := .reach RO) ?_ (HT.path_reach _); unfold argN; go
  · unfold argN; go
  · go
  · unfold argN; go
  · unfold argN; go
  · unfold argN; go
  · omega
  refine HT.bind (A := .reach X) (step_call (R₁ := RO) (R₂ := Rω) (R₃ := Sg + (RO + Rω + 7 + 9 * T)) (R₄ := 1) ?_ ?_ ?_ (look (Sr := Sr) ag s₂ ?_
    (HT.bin (o := 3) (p := ((2 * (age - m) : ℕ) : ℤ)) (q := ((1 : ℕ) : ℤ)) (by omega) (by push_cast; rfl) (place le ?_ ?_) HT.const)) ?_)
    (HT.both (HT.both HT.any (HT.both (HT.seq (HT.path_false (HT.path_reach [false])) HT.fst_reach) ?_)) HT.any)
  · refine HT.seq (Q := .reach RO) ?_ (HT.path_reach _); unfold argN; go
  · unfold argN; go
  · exact HT.seq (HT.path_false (HT.path_reach [false])) HT.fst_reach
  · unfold argN; go
  · unfold argN; go
  · unfold argN; go
  · omega
  · go

/-! ### The whole assignment -/

/-- The words of a state: `serve`, the next structure, the clock. -/
def stateP (S : ℕ) (J : Pr) (a : ℕ) : Pr := .pair .any (.pair .any (.pair (.reach S) (.pair J (.pair .any (.pair .any (.num a))))))

/-- The state before an assignment. -/
def beforeP (Ss : ℕ) (J : Pr) (Sg : ℕ) (vr : V) (Sr age : ℕ) : Pr :=
  .pair (.reach 0) (.pair (.reach 0) (.pair (.reach Ss) (.pair J (.pair (.reach Sg) (.pair (.tree vr Sr) (.num age))))))

/-- The arguments of `stepS`. -/
def argS (m RO Rω : ℕ) (St : Pr) (vo : V) : Pr := .pair (.num m) (.pair (.reach 0) (.pair (.reach RO) (.pair (.reach Rω) (.pair St (.tree vo 1)))))

/-- After an assignment that is not the last one of a period, and after the last one. -/
def stayP (X Y age : ℕ) : Pr := stateP X (.pair .any (.pair (.reach Y) .any)) (age + 1)
def turnP (Y Z : ℕ) : Pr := stateP Y (.pair .any (.pair (.reach Z) .any)) 0

attribute [local irreducible] Space.nextS.code

/-- **One assignment.** `hn`: what `nextS` does with the word `J`. -/
theorem stepS_code (ag : Sim.Matches σ M) (hw : (step σ)^[j] (run writeC (pair vr (pair (int age) vo)) (int 0)) = ret (pair vr' (int 1)) (int 0))
    (hn : ∀ Sr, HT M T (Space.nextS.code (lK := lK)) (argN m RO Rω age vr' Sr J) (nextQ Y Sa))
    (hX : Ss + RO + Rω + 7 + 9 * T ≤ X) (hZ : RO + Rω + Sa + Sg + 10 + sizes lK + 3 * T ≤ Z) :
    HT M T (Space.stepS.code (lK := lK)) (argS m RO Rω (beforeP Ss J Sg vr Sr age) vo) (.pair (.pair (.or (turnP Y Z) (stayP X Y age)) .any) .any) := by
  unfold sizes at hZ
  unfold Space.stepS.code
  -- the structure that answers
  refine HT.tick (HT.bind (A := .reach X) (step_call (R₁ := RO) (R₂ := Rω) (R₃ := Ss) (R₄ := 1) ?_ ?_ ?_ ?_ ?_) ?_)
  · refine HT.seq (Q := .reach RO) ?_ (HT.path_reach _); unfold argS; go
  · unfold argS; go
  · refine HT.seq (Q := beforeP Ss J Sg vr Sr age) ?_ ?_
    · unfold argS; go
    · unfold beforeP; go
  · refine HT.weaken (Q := .tree vo 1) ?_ (fun _ _ => id) fun _ _ i => i.2
    unfold argS; go
  · omega
  -- the ring
  refine HT.bind (A := .pair (.tree vr' (Sr + (0 + 1 + 1) + 1 + writeC.pairs + 3 * T)) .any) (HT.seq (Q := .tree (pair vr (pair (int age) vo)) (Sr + (0 + 1 + 1) + 1)) ?_ ((HT.ev ag hw).weaken (fun _ _ => id) fun _ _ i => pair_mono (fun _ _ => id) (fun _ _ => to_any) (split i))) ?_
  · refine (HT.both (A := .tree vr Sr) ?_ (HT.both (A := .num age) (B := .tree vo 1) ?_ ?_)).weaken (fun _ _ => id) fun _ _ p => join (pair_mono (fun _ _ => id) (fun _ _ p => join (pair_mono (fun _ _ => of_num) (fun _ _ => id) p)) p)
    · refine HT.seq (Q := beforeP Ss J Sg vr Sr age) ?_ ?_
      · unfold argS; go
      · unfold beforeP; go
    · refine HT.seq (Q := beforeP Ss J Sg vr Sr age) ?_ ?_
      · unfold argS; go
      · unfold beforeP; go
    · unfold argS; go
  -- the next structure
  refine HT.bind (A := nextQ Y Sa) (HT.seq (Q := argN m RO Rω age vr' (Sr + (0 + 1 + 1) + 1 + writeC.pairs + 3 * T) J) ?_ (hn _)) ?_
  · unfold argN
    refine HT.both ?_ (HT.both ?_ (HT.both ?_ (HT.both ?_ (HT.both ?_ (HT.both ?_ (HT.both ?_ (HT.both ?_ ?_)))))))
    rotate_left 4
    iterate 3
      · refine HT.seq (Q := beforeP Ss J Sg vr Sr age) ?_ ?_
        · unfold argS; go
        · unfold beforeP; go
    · go
    · refine HT.seq (Q := beforeP Ss J Sg vr Sr age) ?_ ?_
      · unfold argS; go
      · unfold beforeP; go
    all_goals unfold argS; go
  -- the end of the period?
  refine HT.seq (HT.both HT.any HT.ident) (HT.branch (HT.seq (HT.both (A := .pair .any (.pair (.reach Y) (.reach Sa))) ?_ HT.ident) (HT.sw_any ?_ ?_)) ?_)
  · unfold nextQ; go
  · -- the end, and the next structure is still in the making (this does not happen)
    refine HT.both (HT.both (HT.weaken (Q := stayP X Y age) ?_ (fun _ _ => id) fun _ _ => .inr) HT.any) HT.any
    unfold stayP stateP
    refine HT.both HT.any (HT.both HT.any (HT.both (HT.seq (Q := .reach X) ?_ HT.fst_reach) (HT.both (HT.both HT.any (HT.both ?_ HT.any)) (HT.both HT.any (HT.both HT.any
      (HT.bin (o := 3) (p := (age : ℤ)) (q := ((1 : ℕ) : ℤ)) (by omega) (by push_cast; rfl) (HT.seq (Q := beforeP Ss J Sg vr Sr age) ?_ ?_) HT.const))))))
    · go
    · go
    · unfold argS; go
    · unfold beforeP; go
  · -- the end: the next structure takes over, and a new one is ordered
    refine HT.both (HT.both (HT.weaken (Q := turnP Y Z) ?_ (fun _ _ => id) fun _ _ => .inl) HT.any) HT.any
    unfold turnP stateP
    refine HT.both HT.any (HT.both HT.any (HT.both ?_ (HT.both (HT.both HT.any (HT.both (HT.up (HT.on (HT.pr (S₁ := 0) ?_ (HT.pr (S₁ := 0) ?_ (HT.pr (S₁ := RO) ?_ (HT.pr (S₁ := Rω) ?_
      (HT.pr (S₁ := 0) ?_ (HT.pr (S₁ := Sa) (S₂ := 1 + Sg + 1) ?_ (HT.pr ?_ ?_)))))))) ?_) HT.any)) (HT.both HT.any (HT.both HT.any HT.const)))))
    · go
    · apply num_reach (m := m); unfold argS; go
    · unfold argS; go
    · unfold argS; go
    · unfold argS; go
    · refine HT.seq (Q := beforeP Ss J Sg vr Sr age) ?_ ?_
      · unfold argS; go
      · unfold beforeP; go
    · go
    · refine HT.weaken (Q := .tree vo 1) ?_ (fun _ _ => id) fun _ _ i => i.2
      unfold argS; go
    · refine HT.seq (Q := beforeP Ss J Sg vr Sr age) ?_ ?_
      · unfold argS; go
      · unfold beforeP; go
    · omega
  · -- not the end
    refine HT.both (HT.both (HT.weaken (Q := stayP X Y age) ?_ (fun _ _ => id) fun _ _ => .inr) HT.any) HT.any
    unfold stayP stateP
    refine HT.both HT.any (HT.both HT.any (HT.both (HT.seq (Q := .reach X) ?_ HT.fst_reach) (HT.both ?_ (HT.both HT.any (HT.both HT.any
      (HT.bin (o := 3) (p := (age : ℤ)) (q := ((1 : ℕ) : ℤ)) (by omega) (by push_cast; rfl) (HT.seq (Q := beforeP Ss J Sg vr Sr age) ?_ ?_) HT.const))))))
    · go
    · refine HT.weaken (Q := .pair .any (.pair (.reach Y) (.reach Sa))) ?_ (fun _ _ => id) fun _ _ => pair_mono (fun _ _ => id) fun _ _ => pair_mono (fun _ _ => id) fun _ _ i => ⟨_, i⟩
      unfold nextQ; go
    · unfold argS; go
    · unfold beforeP; go

end

end RangeLIS.Machine.CubeRoom
