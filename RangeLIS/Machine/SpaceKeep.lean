import RangeLIS.Machine.SpaceOp
import RangeLIS.Machine.FinalRun
import RangeLIS.Machine.SafeTop

/-!
# What stays true between two operations

`Keep`: the snapshot reaches at most `SI` pairs, and the job at most `SJ`, and `G` more for each assignment since it was ordered. `keep_assign`: an assignment keeps this, if `SI`, `SJ`, `G` are large enough
(`Enough`); the bounds do not grow with the number of operations: when the period ends, the snapshot gets what the job had, and the new job is made from two small trees.
`SpaceMain.lean`: so before each of any number of operations the bound of `Keep.rch` holds.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.Space

open V State RangeLIS.Corridor
open Final (Heap Op Event Within)
open Final.Word
open Sim

variable {σ : Setting} {M : Final.Machine} {h h' : Heap} {d d' : Final.Word} {a₀ : _root_.RangeLIS.Arr} {n B E s SI SJ G T κ : ℕ} {ops : List (ℕ × Option ℤ)}

def Keep (σ : Setting) (E : ℕ) (a₀ : _root_.RangeLIS.Arr) (SI SJ G : ℕ) (ops : List (ℕ × Option ℤ)) (h : Heap) (d : Final.Word) : Prop :=
  ∃ w, Rep h d w ∧ StateR σ (Top.stateOf E a₀ ops) w ∧ (stP (.reach SI) .any (.reach (SJ + ops.length % E * G)) .any .any).P h d

theorem Keep.mono (k : Keep σ E a₀ SI SJ G ops h d) (e : Ext h h') : Keep σ E a₀ SI SJ G ops h' d := let ⟨w, h1, h2, h3⟩ := k; ⟨w, h1.mono e, h2, Pr.mono _ e h3⟩

/-- The pairs between two operations. -/
theorem Keep.rch (k : Keep σ E a₀ SI SJ G ops h d) (hn : a₀.length = n) (hE : 1 ≤ E) : Rch h d (SI + (SJ + E * G) + 9 * n + 3 * E + 14) := by
  obtain ⟨w, h1, h2, h3⟩ := k
  obtain ⟨vI, vA, vL, vl, vJ, vP, rfl, k1, k2, _⟩ := state_words hn hE h2
  obtain ⟨w0, w3, w4, w6, w7, i0, _, i4, _, _, _, r⟩ := stP_rep h3 h1
  refine (r _ _ i0.1 i4.1).le ?_
  have := Nat.mul_le_mul_right G (Nat.mod_lt ops.length hE).le
  simp only [V.pairs]
  omega

/-- The bounds are large enough for programs that take at most `T` steps for an assignment. -/
structure Enough (n E T SI SJ G : ℕ) : Prop where
  work : 1 + (LaterRule.goC stateK).pairs + 3 * T ≤ G
  order : orderS stateK T (2 * n) (3 * E + 3) ≤ SJ
  take : SJ + E * G + takeC.pairs + 3 * T ≤ SI

theorem opt_code {α : Type} {A : Ty α} {m : ℕ} : ∀ {o : Option α} {v : V}, (Ty.opt A).R m o v → v = int 0 ∨ ∃ x a, o = some x ∧ v = pair a (int 0) ∧ A.R m x a
  | none, _, h => .inl h
  | some x, _, ⟨a, h1, h2⟩ => .inr ⟨x, a, rfl, h1, h2⟩

/-- The operation in front of the program, in the heap. -/
theorem loaded {x : ℕ} {v : Option ℤ} (St : Pr) (hd : St.P h d) :
    (Pr.pair St (.pair (.num 0) (.pair (.reach 0) (.reach 1)))).P (Final.cons ((Op.assign x v).tree.load h).1 d ((Op.assign x v).tree.load h).2).1
      (Final.cons ((Op.assign x v).tree.load h).1 d ((Op.assign x v).tree.load h).2).2 := by
  obtain ⟨r1, e1, _⟩ := load_spec (Op.assign x v).tree h
  have e2 := Ext.cons ((Op.assign x v).tree.load h).1 d ((Op.assign x v).tree.load h).2
  refine ⟨_, _, _, rfl, get_cons _ _ _, St.mono (e1.trans e2) hd, rep_pair (r1.mono e2) (fun _ r => r) fun _ r => rep_pair r (fun _ r => Rch.tree r) fun _ r => ?_⟩
  refine (Rch.tree r).le ?_
  cases v
  exacts [Nat.zero_le _, le_rfl]

theorem keep_assign (ag : Matches σ M) (R : Top.Right Top.initV Top.progV κ σ) (room : σ.Room stateK) (b : Top.Big σ n B E s) (hn : a₀.length = n) (hB : ∀ y, some y ∈ a₀ → |y| ≤ B)
    (hT : ∀ ops x v, σ.L * (κ * ((Worst.assign corridor (Top.stateOf E a₀ ops) x v).cost + 1)) ≤ T) (en : Enough n E T SI SJ G) (ho : Top.OpsOk n B ops) (hs : ops.length < s)
    {x : ℕ} {v : Option ℤ} (ok : (Op.assign x v).Ok n B) {p u : Final.Word} {t : ℕ} {z : ℤ} (rp : Rep h p Top.progV) (k : Keep σ E a₀ SI SJ G ops h d) :
    let (h₁, w) := (Op.assign x v).tree.load h
    let (h₂, y) := Final.cons h₁ d w
    RunsT M t h₂ p y h' u → h'.at u = some (d', num z) → Keep σ E a₀ SI SJ G (ops ++ [(x, v)]) h' d' ∧ Ext h h' := by
  intro r hu
  obtain ⟨hx, hv⟩ := Top.ok_assign ok
  obtain ⟨w, h1, h2, h3⟩ := k
  -- what the certificate says
  obtain ⟨r1, e1, _⟩ := load_spec (Op.assign x v).tree h
  have e2 := Ext.cons ((Op.assign x v).tree.load h).1 d ((Op.assign x v).tree.load h).2
  have cost := ((Top.costs hn b.pos b.le).2 ops).2 x v |>.trans b.steps
  obtain ⟨w', k1, k2⟩ := R.assign _ x v w h2 (b.fits_pos (by omega)) (fun y hy => b.fits_value (hv y hy)) (Top.assignSafe σ n B E s a₀ ops x v b hn hB ho hs hx hv) cost
  rw [← Top.stateOf_snoc] at k1
  obtain ⟨h'', u', r', k3, e3, _⟩ := k2.heap ag (rp.mono (e1.trans e2)) (Rep.cons (h1.mono e1) r1)
  have r₂ := r'
  obtain ⟨c₁, z₁, q₁⟩ := r
  obtain ⟨c₂, z₂, q₂⟩ := r'
  cases steps_det q₁ q₂
  obtain ⟨a', _, _, rfl, k4, k5, k6⟩ := k3
  cases k4.symm.trans hu
  -- the job
  obtain ⟨vI, vA, vL, vl, vJ, vP, rfl, m1, m2, m3⟩ := state_words hn b.pos h2
  obtain ⟨w0, w3, w4, w6, w7, i0, i3, i4, i6, i7, i8, _⟩ := stP_rep h3 h1
  have I := state_inv a₀ hn b.pos ops
  have I' := I.job
  obtain ⟨bud, eb⟩ : ∃ bud, bud = Worst.share n E (Phi 149 n) := ⟨_, rfl⟩
  have hb : bud + 1 ≤ σ.lim := by
    have := b.budget.1
    have := Nat.div_le_self ((n + 1) * (Phi 149 n + 2)) E
    have := b.pos
    rw [eb, Worst.share]
    omega
  rw [← eb] at i6
  obtain ⟨jt', c, j₁, m4, m5⟩ := work_ev room b.whole m3 (k := bud) (by omega) (by change min _ _ + 1 ≤ _; omega)
  obtain ⟨vt, j₂, m6, m7⟩ := take_ev m4
  have small : vt = int 0 ∨ ∃ s a, vt = pair (pair s a) (int 0) ∧ a.pairs ≤ 2 * n := by
    rcases opt_code m6 with e | ⟨q, _, e, rfl, s, a, rfl, _, m8⟩
    · exact .inl e
    · refine .inr ⟨s, a, rfl, (pairs_list (fun _ _ => pairs_opt) _ _ m8).trans ?_⟩
      have e' : q = (Top.stateOf E a₀ ops).job.result := by
        unfold Later.take? at e
        split at e
        · exact (Option.some.inj e).symm
        · cases e
      rw [e', I'.1, Wrap.length_ops, hn]
  have old := i8 (.reach SI) (.reach (3 * E)) (.tree vJ (SJ + ops.length % E * G)) (.num bud) (.num (ops.length % E : ℕ)) i0.1 ((Rch.tree i3.2).le m2) ⟨i4.2, i4.1⟩ i6.2 i7.2
  have new := ((prog_assign (assign_code (T := T) ag m5 m7 small)).runs (rp.mono (e1.trans e2)) (loaded _ old) r₂ r₂ (hT ops x v)).1
  obtain ⟨_, _, _, e, l1, l2, _⟩ := new
  cases e
  cases l1.symm.trans hu
  refine ⟨⟨w', k5, k1, ?_⟩, (e1.trans e2).trans e3⟩
  obtain ⟨_, _, _, _, _, _, rfl, -, -, -⟩ := state_words hn b.pos k1
  have g1 := en.work
  have g2 := en.order
  have g3 := en.take
  have g4 : ops.length % E * G + G ≤ E * G := by
    have := Nat.mul_le_mul_right G (Nat.succ_le_of_lt (Nat.mod_lt ops.length b.pos))
    rwa [Nat.succ_mul] at this
  rcases l2 with l2 | l2
  · -- no new snapshot: the age tells it
    obtain ⟨_, _, _, _, _, j0, j3, j4, j6, j7, j8, _⟩ := stP_rep l2 k5
    have age := rep_num (show Rep h' (num ((ops.length % E : ℕ) + 1)) _ from (show _ = num _ from j7.1) ▸ j7.2)
    have age : (ops ++ [(x, v)]).length % E = ops.length % E + 1 := by
      have := V.int.inj age
      exact_mod_cast this
    refine j8 _ _ _ _ _ j0.1 ⟨_, Rch.tree j3.2⟩ (j4.1.2.le ?_) ⟨_, Rch.tree j6.2⟩ ⟨_, Rch.tree j7.2⟩
    rw [age, workS, Nat.add_mul, Nat.one_mul]
    omega
  · obtain ⟨_, _, _, _, _, j0, j3, j4, j6, j7, j8, _⟩ := stP_rep l2 k5
    refine j8 _ _ _ _ _ (j0.1.le ?_) ⟨_, Rch.tree j3.2⟩ (j4.1.le ?_) ⟨_, Rch.tree j6.2⟩ ⟨_, Rch.tree j7.2⟩
    · rw [takeS, workS]; omega
    · refine le_trans (le_of_eq ?_) (g2.trans (Nat.le_add_right _ _))
      unfold orderS; omega

end RangeLIS.Machine.Space
