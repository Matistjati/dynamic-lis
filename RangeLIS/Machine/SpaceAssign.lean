import RangeLIS.Machine.SpaceLogic
import RangeLIS.Machine.RecFinal

/-!
# One assignment, word by word

`assign_code`: what the words of the new state are, in terms of the words of the old one. Either (no new snapshot) the snapshot is the same word as before, and the job reaches at most what it reached before and
three pairs for each step; or (a new snapshot) the snapshot is a part of the job, and the new job reaches at most what is reached from the array of the snapshot and the list of assignments, and three pairs for each step.
So nothing of the old snapshot stays reachable from the new state in the second case, and nothing adds up from one period to the next. Here it matters that the job is ordered by a function of its own (`orderT`).

For the other words nothing is said here (`any`): they are bounded by the size of their trees, in `SpaceTree.lean`.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.Space

open V State RangeLIS.Corridor
open Final (Heap)
open Sim

/-! ### The job: which trees `work` and `take?` return -/

variable {σ : Setting}

/-- If `seq a b` returns `z`, and `a` returns `y`, then `b` returns `z` on `y`. -/
theorem ev_of_seq {a b x y z : V} {t t' : ℕ} (h : Ev σ a x y t) (h' : Ev σ (seq a b) x z t') : ∃ j, (step σ)^[j] (run b y (int 0)) = ret z (int 0) := by
  obtain ⟨m, _, e⟩ := h (pair (pair (int 0) b) (int 0))
  obtain ⟨m', _, e'⟩ := h' (int 0)
  have e1 : (step σ)^[m + 1 + 1] (run (seq a b) x (int 0)) = run b y (int 0) := by
    rw [iter_succ]
    exact iter_add _ (r := ret y (pair (pair (int 0) b) (int 0))) e rfl
  refine ⟨m', ?_⟩
  rw [← e1, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, e', iter_fix rfl]

/-- The program of `take?`, on the job. -/
def takeC : V := LaterRule.ifHalt (seq (both (Rule.bin 7 (path [true]) (path [false, true, false, true])) ident)
  (branch (quote (int 0)) (both (path [false, true, false, false]) (quote (int 0))))) (quote (int 0))

variable {α : Type} {A : Ty α} [Flat A] {fK : ℕ} {d : Later α} {u : V}

theorem take_ev (hd : (Ty.later σ fK A).R 0 d u) : ∃ v j, (Ty.opt A).R 0 d.take? v ∧ (step σ)^[j] (run takeC u (int 0)) = ret v (int 0) := by
  have h : Cert σ 0 0 u d ident (Ty.later σ fK A) 1 := Cert.of_free fun _ => ⟨u, hd, Ev.ident.mono (tm0 σ.one le_rfl)⟩
  obtain ⟨v, hv, e⟩ := (LaterRule.take h).free (Nat.zero_le _)
  obtain ⟨j, hj⟩ := ev_of_seq Ev.ident e
  exact ⟨v, j, hv, hj⟩

theorem work_ev {k : ℕ} (room : σ.Room fK) (W : σ.W = σ.L) (hd : (Ty.later σ fK A).R 0 d u) (hk : k ≤ σ.lim) (hc : (Later.work k d).cost ≤ σ.lim) :
    ∃ v c j, (Ty.later σ fK A).R 0 (Later.work k d).val v ∧ (step σ)^[j] (run (LaterRule.goC fK) (pair u (int k)) (int 0)) = ret (pair v (int c)) (int 0) := by
  have h1 : Cert σ (Later.work k d).cost (800 * fK) (pair u (int k)) d (path [false]) (Ty.later σ fK A) 1 :=
    Cert.of_free fun _ => ⟨u, Flat.flat hd, Ev.fst.mono (tm0 σ.one le_rfl)⟩
  have h2 : Cert σ (Later.work k d).cost (800 * fK) (pair u (int k)) k (path [true]) (Ty.nat σ) 1 :=
    Cert.of_free fun _ => ⟨int k, ⟨rfl, σ.lim_fits hk⟩, Ev.snd.mono (tm0 σ.one le_rfl)⟩
  obtain ⟨_, ⟨v, rfl, hv⟩, e⟩ := LaterRule.work room W h2 h1 hk le_rfl hc le_rfl
  obtain ⟨j, hj⟩ := ev_of_seq (Ev.fst.both Ev.snd) e
  exact ⟨v, _, j, Flat.flat hv, hj⟩

/-! ### Trees and words -/

namespace Pr

variable {h : Heap} {w : Final.Word} {x y : V} {S S' : ℕ} {B C D E : Pr} {z : ℤ}

theorem join (i : (Pr.pair (.tree x S) (.tree y S')).P h w) : (Pr.tree (V.pair x y) (S + S' + 1)).P h w := by
  obtain ⟨a, u, v, rfl, h1, ⟨h2, h3⟩, h4, h5⟩ := i
  exact ⟨⟨a, u, v, rfl, h1, h2, h4⟩, Rch.pair h1 h3 h5⟩

theorem split (i : (Pr.tree (V.pair x y) S).P h w) : (Pr.pair (.tree x S) (.tree y S)).P h w := by
  obtain ⟨⟨a, u, v, rfl, h1, h2, h4⟩, r⟩ := i
  exact ⟨a, u, v, rfl, h1, ⟨h2, (Rch.parts h1 r).1⟩, h4, (Rch.parts h1 r).2⟩

theorem of_num (i : (Pr.num z).P h w) : (Pr.tree (int z) 0).P h w := ⟨i, i ▸ Rch.num z⟩
theorem to_num (i : (Pr.tree (int z) S).P h w) : (Pr.num z).P h w := i.1
theorem to_any (i : B.P h w) : Pr.any.P h w := B.rch i
theorem to_reach (i : (Pr.tree y S).P h w) : (Pr.reach S).P h w := i.2
/-- The size of the tree is a bound, too. -/
theorem to_pairs (i : (Pr.tree y S).P h w) : (Pr.reach y.pairs).P h w := Rch.tree i.1
theorem pair_mono (h1 : ∀ h w, B.P h w → D.P h w) (h2 : ∀ h w, C.P h w → E.P h w) (i : (Pr.pair B C).P h w) : (Pr.pair D E).P h w :=
  let ⟨a, u, v, k1, k2, k3, k4⟩ := i; ⟨a, u, v, k1, k2, h1 _ _ k3, h2 _ _ k4⟩
theorem reach_pair (i : (Pr.pair (.reach S) (.reach S')).P h w) : (Pr.reach (S + S' + 1)).P h w :=
  let ⟨_, _, _, k1, k2, k3, k4⟩ := i; show Rch h w _ from k1 ▸ Rch.pair k2 k3 k4

end Pr

/-! ### The program -/

/-- Follow a way into the argument. -/
macro "way" : tactic => `(tactic| repeat first | exact HT.path_fst | exact HT.path_snd | apply HT.path_false | apply HT.path_true)

/-- The words of a state: the snapshot, the list, the job, the budget, the age. -/
def stP (I L J b a : Pr) : Pr := .pair I (.pair .any (.pair .any (.pair L (.pair J (.pair .any (.pair b a))))))

variable {M : Final.Machine} {T : ℕ} {lK : ℕ} {I : Pr} {Sl Sv SJ Sa j₁ j₂ : ℕ} {b a c : ℤ} {jt jt' vt : V} {x : Pr}

/-- What the job reaches after one more assignment. -/
def workS (lK T SJ : ℕ) : ℕ := SJ + 1 + (LaterRule.goC lK).pairs + 3 * T
/-- What a job that was just ordered reaches. -/
noncomputable def orderS (lK T Sa Sl : ℕ) : ℕ := Sa + Sl + 1 + (C.RangeLIS.Machine.orderT.code (lK := lK)).pairs + 3 * T
/-- What the new snapshot reaches. -/
def takeS (S T : ℕ) : ℕ := S + takeC.pairs + 3 * T

theorem go_code (ag : Matches σ M) (e : (step σ)^[j₁] (run (LaterRule.goC lK) (pair jt (int b)) (int 0)) = ret (pair jt' (int c)) (int 0)) :
    HT M T (LaterRule.goC lK) (.pair (.tree jt SJ) (.num b)) (.pair (.tree jt' (workS lK T SJ)) .any) :=
  (HT.ev (S := SJ + 0 + 1) ag e).weaken (fun _ _ i => Pr.join (Pr.pair_mono (fun _ _ => id) (fun _ _ => Pr.of_num) i))
    fun _ _ i => Pr.pair_mono (fun _ _ => id) (fun _ _ => Pr.to_any) (Pr.split i)

/-- The question whether there is a new snapshot, as `take?` of the job: no, or a snapshot with its array. -/
theorem take_code (ag : Matches σ M) (e : (step σ)^[j₂] (run takeC jt' (int 0)) = ret vt (int 0))
    (hv : vt = int 0 ∨ ∃ s a, vt = pair (pair s a) (int 0) ∧ a.pairs ≤ Sa) :
    HT M T takeC (.tree jt' SJ) (.or (.num 0) (.pair (.pair (.reach (takeS SJ T)) (.reach Sa)) (.num 0))) := by
  refine (HT.ev ag e).weaken (fun _ _ => id) fun h w i => ?_
  rcases hv with rfl | ⟨s, a, rfl, ha⟩
  · exact .inl (Pr.to_num i)
  · refine .inr (Pr.pair_mono (fun _ _ i => Pr.pair_mono (fun _ _ => Pr.to_reach) (fun _ _ i => ?_) (Pr.split i)) (fun _ _ => Pr.to_num) (Pr.split i))
    exact (Pr.to_pairs i).le ha

/-- The state after an assignment without a new snapshot, and with one. -/
def keepP (I : Pr) (jt' : V) (SJ : ℕ) (a : ℤ) : Pr := stP I .any (.tree jt' SJ) .any (.num (a + 1))
def newP (SI SJ : ℕ) : Pr := stP (.reach SI) .any (.reach SJ) .any (.num 0)

attribute [local irreducible] C.RangeLIS.Machine.Arr.set.code C.RangeLIS.Corridor.Worst.Lists.touch.code C.RangeLIS.Corridor.Worst.Lists.turn.code C.RangeLIS.Machine.orderT.code
  LaterRule.goC

/-- **One assignment.** `jt'`: the job after the work of this assignment. -/
theorem assign_code (ag : Matches σ M) (e₁ : (step σ)^[j₁] (run (LaterRule.goC lK) (pair jt (int b)) (int 0)) = ret (pair jt' (int c)) (int 0))
    (e₂ : (step σ)^[j₂] (run takeC jt' (int 0)) = ret vt (int 0)) (hv : vt = int 0 ∨ ∃ s a, vt = pair (pair s a) (int 0) ∧ a.pairs ≤ Sa) :
    HT M T (C.RangeLIS.Machine.assignT.code (lK := lK)) (.pair (stP I (.reach Sl) (.tree jt SJ) (.num b) (.num a)) (.pair (.reach 0) (.reach Sv)))
      (.pair (.or (keepP I jt' (workS lK T SJ) a) (newP (takeS (workS lK T SJ) T) (orderS lK T Sa (0 + Sv + 1 + Sl + 1)))) .any) := by
  unfold C.RangeLIS.Machine.assignT.code
  -- the array
  refine HT.seq (HT.both (HT.seq (HT.both (HT.seq (Q := .any) HT.any (HT.both HT.any HT.any)) HT.ident) ?_) HT.any) (HT.addCost (B := .any) (C := .any))
  -- the lists
  refine HT.seq (HT.both (HT.seq (HT.both HT.any HT.ident) ?_) HT.any) (HT.addCost (B := .any) (C := .any))
  -- the job
  refine HT.seq (HT.both (HT.seq (HT.both (HT.seq (HT.both (A := .tree jt SJ) (B := .num b) ?_ ?_) (go_code ag e₁)) HT.ident) ?_) HT.any) (HT.addCost (B := .any) (C := .any))
  · apply HT.seq <;> way
  · apply HT.seq <;> way
  -- the list of assignments
  refine HT.seq (HT.both (HT.seq (HT.both (A := .reach (0 + Sv + 1 + Sl + 1)) ?_ HT.ident) ?_) HT.any) (HT.addCost (B := .any) (C := .any))
  · refine (HT.both (A := .reach (0 + Sv + 1)) ((HT.both (A := .reach 0) (B := .reach Sv) ?_ ?_).weaken (fun _ _ => id) fun _ _ => Pr.reach_pair) (B := .reach Sl) ?_).weaken
      (fun _ _ => id) fun _ _ => Pr.reach_pair
    · way
    · way
    · apply HT.seq <;> way
  refine HT.cases (A := .pair (.reach (takeS (workS lK T SJ) T)) (.reach Sa)) (B := .num 0) ?_ ?_ ?_
  · -- is there a new snapshot?
    refine HT.seq (HT.both HT.any HT.ident) (HT.branch (HT.const.weaken (fun _ _ => id) fun _ _ => .inl) ?_)
    exact HT.seq (Q := .tree jt' (workS lK T SJ)) (by way) (take_code ag e₂ hv)
  · -- yes
    refine HT.seq (HT.both (by way) HT.ident) (HT.both (HT.weaken (Q := newP _ _) ?_ (fun _ _ => id) fun _ _ => .inr) HT.any)
    refine HT.both (by way) (HT.both HT.any (HT.both HT.any (HT.both HT.any (HT.both ?_ (HT.both HT.any (HT.both HT.any HT.const))))))
    refine HT.seq (HT.both (A := .reach Sa) (B := .reach (0 + Sv + 1 + Sl + 1)) ?_ ?_) (HT.box_pr fun _ _ => Pr.reach_pair)
    · way
    · way
  · -- no
    refine HT.both (HT.weaken (Q := keepP I jt' _ a) ?_ (fun _ _ => id) fun _ _ => .inl) HT.any
    refine HT.both (HT.seq (Q := stP I (.reach Sl) (.tree jt SJ) (.num b) (.num a)) (by way) (by way)) (HT.both HT.any (HT.both HT.any (HT.both HT.any
      (HT.both (by way) (HT.both HT.any (HT.both HT.any (HT.add (HT.seq (Q := stP I (.reach Sl) (.tree jt SJ) (.num b) (.num a)) (by way) (by way)) HT.const)))))))

end RangeLIS.Machine.Space
