import RangeLIS.Machine.CubeRoomProg

/-!
# What stays true between two assignments of `cubeSpace`

`Keep`: with the clock `age`, the next structure (or the job that makes it) reaches at most `S₀ + age · G` pairs, and the structure that answers at most `S₀ + (2 M + age) · G`; here `M = T ^ 2`, half a period.
`keep_step`: an assignment keeps this, if `S₀` and `G` are large enough (`Enough`). The bounds do not grow with the number of assignments: at the end of a period the structure that answers is replaced by the next
one, and the new job starts from two lists.

The other words of a state are two lists, an array and numbers; their trees are small (`state_trees`).
-/

set_option autoImplicit false
set_option maxRecDepth 20000

unseal RangeLIS.Machine.C.DynLIS.CubeOuter.Space.State.ty RangeLIS.Machine.C.DynLIS.CubeOuter.Space.State.R
unseal RangeLIS.Machine.C.DynLIS.CubeOuter.Space.Next.ty RangeLIS.Machine.C.DynLIS.CubeOuter.Space.Next.R

namespace RangeLIS.Machine.CubeRoom

open V State Space Steps
open C.DynLIS.CubeOuter
open DynLIS.CubeOuter (side)
open Final (Heap Op)
open Final.Word
open Sim

variable {σ : Setting} {M : Final.Machine} {h h' : Heap} {d d' : Final.Word} {t T R N q S₀ G m : ℕ} {W : CubeState}

/-- The words of the data: what `serve` reaches, and what the next structure or its job reaches. -/
def wordsP (S Y : ℕ) : Pr := .pair .any (.pair .any (.pair .any (.pair .any (.pair (.reach S) (.pair (.pair .any (.pair (.reach Y) .any)) .any)))))

structure Keep (σ : Setting) (T R N S₀ G : ℕ) (W : CubeState) (h : Heap) (d : Final.Word) : Prop where
  shape : Shape N (T ^ 2) W
  tree : ∃ u, Rep h d u ∧ DataR σ (T, R, W) u
  words : (wordsP (S₀ + (2 * T ^ 2 + W.age) * G) (S₀ + W.age * G)).P h d

theorem Keep.mono (k : Keep σ T R N S₀ G W h d) (e : Ext h h') : Keep σ T R N S₀ G W h' d :=
  ⟨k.shape, let ⟨u, h1, h2⟩ := k.tree; ⟨u, h1.mono e, h2⟩, Pr.mono _ e k.words⟩

/-- The next structure as a tree: in the making or running, and the lists in it are small. -/
def NextTree (N m age : ℕ) (vn : V) : Prop :=
  (age < m ∧ ∃ vj va vb, vn = pair (int 0) (pair vj (pair va vb)) ∧ va.pairs ≤ 2 * N ∧ vb.pairs ≤ 4 * m) ∨ (m ≤ age ∧ ∃ vg va, vn = pair (int 1) (pair vg va) ∧ va.pairs ≤ 2 * N)

theorem state_trees {w : V} (s : Shape N m W) (h : (C.DynLIS.CubeOuter.Space.State.ty σ (slowTy σ) dlK).R 0 W w) :
    ∃ vs vn vl vr, w = pair (int W.B) (pair (int W.budget) (pair vs (pair vn (pair vl (pair vr (int W.age)))))) ∧ vl.pairs ≤ 4 * m ∧ vr.pairs ≤ 8 * m + 2 ∧
      (Ty.array σ (opTy σ)).R 0 W.ring vr ∧ NextTree N m W.age vn := by
  obtain ⟨B, budget, serve, next, log, ring, age⟩ := W
  obtain ⟨s1, s2, s3, s4⟩ := s
  obtain ⟨_, _, vs, vn, vl, vr, _, rfl, ⟨rfl, _⟩, ⟨rfl, _⟩, h2, h3, h4, h5, ⟨rfl, _⟩⟩ := h
  have k4 := pairs_list (k := 1) (fun _ _ => pairs_op _ _) _ _ h4
  have k5 := pairs_array (k := 1) (fun _ _ => pairs_op _ _) _ _ h5
  simp only at s2 s3 s4
  refine ⟨vs, vn, vl, vr, rfl, by omega, by omega, h5, ?_⟩
  cases next with
  | making job a log' =>
    obtain ⟨vj, va, vb, rfl, _, ha, hb⟩ := h3
    obtain ⟨n1, _, n3, n4⟩ := s1
    have k1 := pairs_list (k := 1) (fun _ _ => pairs_opt) _ _ ha
    have k2 := pairs_list (k := 1) (fun _ _ => pairs_op _ _) _ _ hb
    exact .inl ⟨n1, vj, va, vb, rfl, by omega, by omega⟩
  | running g a =>
    obtain ⟨vg, va, rfl, _, ha⟩ := h3
    have k1 := pairs_list (k := 1) (fun _ _ => pairs_opt) _ _ ha
    have := s1.2
    exact .inr ⟨s1.1, vg, va, rfl, by omega⟩

/-- The words of the data, one by one, as `prog_code` wants them. -/
theorem Keep.before (k : Keep σ T R N S₀ G W h d) : ∃ vr, (Ty.array σ (opTy σ)).R 0 W.ring vr ∧ ∀ S Y, S = S₀ + (2 * T ^ 2 + W.age) * G → Y = S₀ + W.age * G →
    (W.age < T ^ 2 ∧ (dataN T R (beforeP S (makingP Y (2 * N + 4 * T ^ 2 + 1)) (4 * T ^ 2) vr (8 * T ^ 2 + 2) W.age)).P h d) ∨
      (T ^ 2 ≤ W.age ∧ (dataN T R (beforeP S (runningP Y (2 * N)) (4 * T ^ 2) vr (8 * T ^ 2 + 2) W.age)).P h d) := by
  obtain ⟨s, ⟨u, rd, _, _, rfl, ⟨rfl, _⟩, _, w, rfl, ⟨rfl, _⟩, hW⟩, i⟩ := k
  obtain ⟨vs, vn, vl, vr, rfl, p1, p2, hr, hn⟩ := state_trees s hW
  refine ⟨vr, hr, ?_⟩
  rintro _ _ rfl rfl
  obtain ⟨a0, w0, _, rfl, e0, ⟨_, r0⟩, i, rd⟩ := open_pair i rd
  obtain ⟨a1, w1, _, rfl, e1, ⟨_, r1⟩, i, rd⟩ := open_pair i rd
  obtain ⟨a2, w2, _, rfl, e2, ⟨_, r2⟩, i, rd⟩ := open_pair i rd
  obtain ⟨a3, w3, _, rfl, e3, ⟨_, r3⟩, i, rd⟩ := open_pair i rd
  obtain ⟨a4, w4, _, rfl, e4, ⟨i4, r4⟩, i, rd⟩ := open_pair i rd
  obtain ⟨a5, w5, _, rfl, e5, ⟨i5, r5⟩, i, a6, w6, _, rfl, e6, r6, a7, w7, w8, rfl, e7, r7, r8⟩ := open_pair i rd
  have fin : ∀ J : Pr, J.P h w5 → (dataN T R (beforeP (S₀ + (2 * T ^ 2 + W.age) * G) J (4 * T ^ 2) vr (8 * T ^ 2 + 2) W.age)).P h (ptr a0) := fun J j =>
    ⟨a0, w0, _, rfl, e0, r0, a1, w1, _, rfl, e1, r1, a2, w2, _, rfl, e2, Rch.tree r2, a3, w3, _, rfl, e3, Rch.tree r3, a4, w4, _, rfl, e4, i4, a5, w5, _, rfl, e5, j, a6, w6, _, rfl, e6,
      (Rch.tree r6).le p1, a7, w7, w8, rfl, e7, ⟨r7, (Rch.tree r7).le p2⟩, r8⟩
  rcases hn with ⟨n1, vj, va, vb, rfl, n2, n3⟩ | ⟨n1, vg, va, rfl, n2⟩
  · refine .inl ⟨n1, fin _ ?_⟩
    obtain ⟨b0, y0, _, rfl, f0, ⟨_, q0⟩, i5, r5⟩ := open_pair i5 r5
    obtain ⟨b1, y1, y2, rfl, f1, ⟨j1, q1⟩, _, q2⟩ := open_pair i5 r5
    exact ⟨b0, y0, _, rfl, f0, q0, b1, y1, y2, rfl, f1, j1, (Rch.tree q2).le (by simp only [V.pairs]; omega)⟩
  · refine .inr ⟨n1, fin _ ?_⟩
    obtain ⟨b0, y0, _, rfl, f0, ⟨_, q0⟩, i5, r5⟩ := open_pair i5 r5
    obtain ⟨b1, y1, y2, rfl, f1, ⟨j1, q1⟩, _, q2⟩ := open_pair i5 r5
    exact ⟨b0, y0, _, rfl, f0, q0, b1, y1, y2, rfl, f1, j1, (Rch.tree q2).le n2⟩

/-- What the data reach. -/
theorem Keep.rch (k : Keep σ T R N S₀ G W h d) : Rch h d (2 * S₀ + 6 * T ^ 2 * G + 2 * N + 16 * T ^ 2 + 20) := by
  obtain ⟨vr, _, k'⟩ := k.before
  have a := k.shape.age
  have g1 : (2 * T ^ 2 + W.age) * G ≤ 4 * T ^ 2 * G := Nat.mul_le_mul_right _ (by omega)
  have g2 : W.age * G ≤ 2 * T ^ 2 * G := Nat.mul_le_mul_right _ (by omega)
  have g3 : 6 * T ^ 2 * G = 4 * T ^ 2 * G + 2 * T ^ 2 * G := by ring
  have fin : ∀ {Y' : ℕ} {J : Pr}, (∀ w, J.P h w → Rch h w Y') → Y' ≤ S₀ + W.age * G + 2 * N + 4 * T ^ 2 + 3 →
      (dataN T R (beforeP (S₀ + (2 * T ^ 2 + W.age) * G) J (4 * T ^ 2) vr (8 * T ^ 2 + 2) W.age)).P h d → Rch h d (2 * S₀ + 6 * T ^ 2 * G + 2 * N + 16 * T ^ 2 + 20) := by
    rintro Y' J hJ hY ⟨a0, w0, _, rfl, e0, rfl, a1, w1, _, rfl, e1, rfl, a2, w2, _, rfl, e2, r2, a3, w3, _, rfl, e3, r3, a4, w4, _, rfl, e4, i4, a5, w5, _, rfl, e5, j, a6, w6, _, rfl, e6,
      r6, a7, w7, w8, rfl, e7, ⟨_, r7⟩, rfl⟩
    refine (Rch.pair e0 (Rch.num _) (Rch.pair e1 (Rch.num _) (Rch.pair e2 r2 (Rch.pair e3 r3 (Rch.pair e4 i4 (Rch.pair e5 (hJ _ j) (Rch.pair e6 r6 (Rch.pair e7 r7 (Rch.num _))))))))).le ?_
    omega
  rcases k' _ _ rfl rfl with ⟨_, i⟩ | ⟨_, i⟩
  · refine fin (Y' := 0 + (S₀ + W.age * G + (2 * N + 4 * T ^ 2 + 1) + 1) + 1) ?_ (by omega) i
    rintro _ ⟨_, _, _, rfl, e, rfl, _, _, _, rfl, e', r, r'⟩
    exact Rch.pair e (Rch.num _) (Rch.pair e' r r')
  · refine fin (Y' := 0 + (S₀ + W.age * G + 2 * N + 1) + 1) ?_ (by omega) i
    rintro _ ⟨_, _, _, rfl, e, rfl, _, _, _, rfl, e', r, r'⟩
    exact Rch.pair e (Rch.num _) (Rch.pair e' r r')

/-- Everything that an assignment makes beside the big structures: constants, and three pairs for each step, some times. -/
noncomputable def extra (t : ℕ) : ℕ := recS t + tabS t + sizes dlK + 12 * t

/-- The bounds are large enough for programs that take at most `t` steps for an assignment. -/
structure Enough (N T t S₀ G : ℕ) : Prop where
  lists : 4 * N + 12 * T ^ 2 + 20 + extra t ≤ S₀
  grow : 2 * extra t + 20 ≤ G

theorem step_state (words : ℕ → ℕ) (T R : ℕ) (W : CubeState) (o : ℕ × ℤ) :
    (stepTop words (T, R, W) o).val.1 = (T, R, (DynLIS.CubeOuter.Space.stepS (DynLIS.CubeOuter.cubeSlow T (T ^ 2) R) (table words T R) W o).val.1) := rfl

/-- **An assignment keeps the bounds.** -/
theorem keep_step (ag : Matches σ M) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room topQ) {words : ℕ → ℕ} (prep : Prep σ N q) (tape : OnTape σ R words)
    (en : Enough N (side (N + 3)) t S₀ G) {x : ℕ} {v z : ℤ} (hx : σ.fits x) (hv : σ.fits v) (safe : StepSafe σ (side (N + 3)) R (table words (side (N + 3)) R) W (x, v))
    (le : (stepTop words (side (N + 3), R, W) (x, v)).cost ≤ σ.lim) {p u : Final.Word} {t' : ℕ} (rp : Rep h p progV) (k : Keep σ (side (N + 3)) R N S₀ G W h d) :
    let (h₁, w) := (Op.assign x (some v)).tree.load h
    let (h₂, y) := Final.cons h₁ d w
    RunsT M t' h₂ p y h' u → t' ≤ t → h'.at u = some (d', num z) →
      Keep σ (side (N + 3)) R N S₀ G (stepTop words (side (N + 3), R, W) (x, v)).val.1.2.2 h' d' ∧ z = (stepTop words (side (N + 3), R, W) (x, v)).val.2 ∧ Ext h h' := by
  intro r ht hu
  have slow1 : σ.Slow 1 := slow.mono rfl
  have T5 : 5 ≤ side (N + 3) := DynLIS.CubeOuter.O8.side_five _
  have T1 : side (N + 3) ^ 2 ≤ 25 * (N + 3) := DynLIS.CubeOuter.O8.side_sq (by omega)
  have T2 : 1 ≤ side (N + 3) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have age := k.shape.age
  obtain ⟨shape', clock⟩ := k.shape.step (O := DynLIS.CubeOuter.cubeSlow (side (N + 3)) (side (N + 3) ^ 2) R) (ω := table words (side (N + 3)) R) T2 (x, v)
  -- what the certificates say
  obtain ⟨u₀, rd, hu₀⟩ := k.tree
  obtain ⟨u', k1, k2⟩ := step_ev whole slow room hu₀ hx hv prep tape safe le
  obtain ⟨r1, e1, _⟩ := load_spec (Op.assign x (some v)).tree h
  have e2 := Ext.cons ((Op.assign x (some v)).tree.load h).1 d ((Op.assign x (some v)).tree.load h).2
  obtain ⟨h'', v', r', k3, e3, _⟩ := k2.heap ag (rp.mono (e1.trans e2)) (Rep.cons (rd.mono e1) r1)
  have r₂ := r
  obtain ⟨c₁, z₁, q₁⟩ := r
  obtain ⟨c₂, z₂, q₂⟩ := r'
  cases steps_det q₁ q₂
  obtain ⟨a', _, _, rfl, k4, k5, k6⟩ := k3
  cases k4.symm.trans hu
  obtain rfl : z = _ := num.inj k6
  obtain ⟨vr, hr, before⟩ := k.before
  obtain ⟨vr', j, hr', hw⟩ := write_ring slow1 hr (prep.fits (a := W.age) (by omega)) hx hv
  have before := before _ _ rfl rfl
  have g1 := en.lists
  have g2 := en.grow
  unfold extra at g1 g2
  have g3 : (2 * side (N + 3) ^ 2 + (W.age + 1)) * G = (2 * side (N + 3) ^ 2 + W.age) * G + G := by ring
  have g4 : (W.age + 1) * G = W.age * G + G := by ring
  generalize hS : S₀ + (2 * side (N + 3) ^ 2 + W.age) * G = Ss at before
  generalize hY : S₀ + W.age * G = Y at before
  -- the program, for the word `J`
  have run : ∀ {J : Pr} {Sa Z : ℕ}, (∀ RO Rω Sr, RO = recS t → Rω = tabS t → HT M t (Space.nextS.code (lK := dlK)) (argN (side (N + 3) ^ 2) RO Rω W.age vr' Sr J) (nextQ (Y + G) Sa)) →
      recS t + tabS t + Sa + 4 * side (N + 3) ^ 2 + 10 + sizes dlK + 3 * t ≤ Z → (dataN (side (N + 3)) R (beforeP Ss J (4 * side (N + 3) ^ 2) vr (8 * side (N + 3) ^ 2 + 2) W.age)).P h d →
      (Pr.pair .any (.pair .any (.or (turnP (Y + G) Z) (stayP (Ss + G) (Y + G) W.age)))).P h' d' := fun {J Sa Z} hn hZ i => by
    have code := prog_code (R := R) (x := x) (v := v) (J := beforeP Ss J (4 * side (N + 3) ^ 2) vr (8 * side (N + 3) ^ 2 + 2) W.age)
      fun RO Rω e e' => stepS_code (Ss := Ss) (X := Ss + G) (Z := Z) ag hw (fun Sr => hn RO Rω Sr e e') (by subst e e'; omega) (by subst e e'; omega)
    have o : (opP x v).P (Final.cons ((Op.assign x (some v)).tree.load h).1 d ((Op.assign x (some v)).tree.load h).2).1 ((Op.assign x (some v)).tree.load h).2 :=
      rep_pair (r1.mono e2) (fun _ r => ⟨_, Rch.tree r⟩) fun _ r => rep_pair r (fun _ r => r) fun _ r => rep_pair r (fun _ r => r) fun _ r => ⟨_, Rch.tree r⟩
    obtain ⟨_, _, _, e, l1, l2, _⟩ := (HT.runs code (rp.mono (e1.trans e2)) ⟨_, _, _, rfl, get_cons _ _ _, Pr.mono _ (e1.trans e2) i, o⟩ r₂ ht).1
    cases e
    cases l1.symm.trans hu
    exact l2
  -- from the words to the new bounds
  have clock' : (stepTop words (side (N + 3), R, W) (x, v)).val.1.2.2.age = if W.age + 1 = 2 * side (N + 3) ^ 2 then 0 else W.age + 1 := clock
  have result : ∀ {Z : ℕ}, (W.age + 1 = 2 * side (N + 3) ^ 2 → Z ≤ S₀) → (Pr.pair .any (.pair .any (.or (turnP (Y + G) Z) (stayP (Ss + G) (Y + G) W.age)))).P h' d' →
      Keep σ (side (N + 3)) R N S₀ G (stepTop words (side (N + 3), R, W) (x, v)).val.1.2.2 h' d' := fun {Z} hZ i => by
    refine ⟨shape', ⟨u', k5, k1⟩, ?_⟩
    rw [clock']
    obtain ⟨_, _, rfl, _, _, w, rfl, _, hW⟩ := id k1
    obtain ⟨vs, vn, vl, vr, rfl, _⟩ := state_trees shape' hW
    have clock₂ : (DynLIS.CubeOuter.Space.stepS (DynLIS.CubeOuter.cubeSlow (side (N + 3)) (side (N + 3) ^ 2) R) (table words (side (N + 3)) R) W (x, v)).val.1.age = _ := clock
    rw [clock₂] at k5
    obtain ⟨a0, w0, w1, rfl, e0, i0, a1, w2, w3, rfl, e1, i1, i⟩ := i
    obtain ⟨_, _, _, e, e0', _, _, _, _, e', e1', _, rd⟩ := k5
    cases e; cases e0.symm.trans e0'; cases e'; cases e1.symm.trans e1'
    rcases i with ⟨b0, y0, _, rfl, f0, j0, b1, y1, _, rfl, f1, j1, b2, y2, _, rfl, f2, j2, b3, y3, _, rfl, f3, j3, b4, y4, _, rfl, f4, j4, b5, y5, y6, rfl, f5, j5, j6⟩ |
      ⟨b0, y0, _, rfl, f0, j0, b1, y1, _, rfl, f1, j1, b2, y2, _, rfl, f2, j2, b3, y3, _, rfl, f3, j3, b4, y4, _, rfl, f4, j4, b5, y5, y6, rfl, f5, j5, j6⟩
    all_goals
      obtain ⟨_, _, _, e, f0', _, _, _, _, e', f1', _, _, _, _, e'', f2', _, _, _, _, e₃, f3', _, _, _, _, e₄, f4', _, _, _, _, e₅, f5', _, r6⟩ := rd
      cases e; cases f0.symm.trans f0'; cases e'; cases f1.symm.trans f1'; cases e''; cases f2.symm.trans f2'; cases e₃; cases f3.symm.trans f3'; cases e₄; cases f4.symm.trans f4'
      cases e₅; cases f5.symm.trans f5'
      have r6 : num _ = num _ := (show y6 = num _ from j6).symm.trans r6
      have r6 := num.inj r6
    · -- the end of a period
      have full : W.age + 1 = 2 * side (N + 3) ^ 2 := by by_contra ne; rw [ite_eq_right ne] at r6; omega
      rw [ite_eq_left full]
      obtain ⟨c0, x0, _, rfl, l0, m0, c1, x1, x2, rfl, l1, m1, m2⟩ := j3
      exact ⟨a0, w0, _, rfl, e0, i0, a1, w2, _, rfl, e1, i1, b0, y0, _, rfl, f0, j0, b1, y1, _, rfl, f1, j1, b2, y2, _, rfl, f2, j2.le (by rw [← hY, Nat.add_zero, ← full]; omega), b3, _, _, rfl, f3,
        ⟨c0, x0, _, rfl, l0, m0, c1, x1, x2, rfl, l1, m1.le ((hZ full).trans (Nat.le_add_right _ _)), m2⟩, to_any (A := .pair .any (.pair .any (.num 0))) ⟨b4, y4, _, rfl, f4, j4, b5, y5, y6, rfl, f5, j5, j6⟩⟩
    · -- in a period
      have full : W.age + 1 ≠ 2 * side (N + 3) ^ 2 := fun full => by rw [ite_eq_left full] at r6; omega
      rw [ite_eq_right full]
      obtain ⟨c0, x0, _, rfl, l0, m0, c1, x1, x2, rfl, l1, m1, m2⟩ := j3
      exact ⟨a0, w0, _, rfl, e0, i0, a1, w2, _, rfl, e1, i1, b0, y0, _, rfl, f0, j0, b1, y1, _, rfl, f1, j1, b2, y2, _, rfl, f2, j2.le (by omega), b3, _, _, rfl, f3,
        ⟨c0, x0, _, rfl, l0, m0, c1, x1, x2, rfl, l1, m1.le (by omega), m2⟩, to_any (A := .pair .any (.pair .any (.num (W.age + 1 : ℕ)))) ⟨b4, y4, _, rfl, f4, j4, b5, y5, y6, rfl, f5, j5, j6⟩⟩
  refine ⟨?_, rfl, (e1.trans e2).trans e3⟩
  rcases before with ⟨young, i⟩ | ⟨old, i⟩
  · -- the next structure is in the making
    exact result (fun full => by omega) (run (Z := _) (fun RO Rω Sr e e' => next_making (Y := Y + G + 2 * (2 * N + 4 * side (N + 3) ^ 2 + 1) + 1) (by omega) (by subst e e'; omega) le_rfl) le_rfl i)
  · -- the next structure is running
    have fits : ∀ {i : ℕ}, i ≤ 4 * side (N + 3) ^ 2 → σ.fits i := fun hi => prep.fits (by omega)
    exact result (fun _ => le_rfl) (run (Z := S₀) (fun RO Rω Sr e e' => next_running ag old (small_ring slow1 hr' (fits (by omega))) (small_ring slow1 hr' (fits (by omega))) (by subst e e'; omega)) (by omega) i)

end RangeLIS.Machine.CubeRoom
