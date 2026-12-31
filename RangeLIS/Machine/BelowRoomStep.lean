import RangeLIS.Machine.BelowRoomProg

/-!
# One operation of a run, with one bound for the memory

`Sw σ s S`: the word stands for the state `s`, and its epoch reaches at most `S` pairs. `assign_step`, `ask_step`: from such a state one operation of `Final.Run`, with the counted result, `opT` steps, and at most
`stepS` pairs in use at every moment. `stepS = stepK · X + 20 S₀`, where `X = (L + D)(Λ + 1)`, `D` = random words, `Λ` = the bound for the counted memory (`Bounds`); `stepK` depends on the programs only.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.BelowRoom

open V Space Sim CubeRoom
open RangeLIS.BelowHalf (Phase File assignS)
open RangeLIS.BelowHalf.Frame (Ledger)
open RangeLIS.BelowHalf.Frame.Layers (GFrame hPush assignG askG)
open Final (Heap Within Op)
open Final.Word

variable {M : Final.Machine} {σ : Setting} {h : Heap} {S S₀ Λ D : ℕ} {F : File × GFrame} {m : Ledger} {K e a c : ℕ}

/-- **A run with a rule for its memory and a certificate for its result and time.** -/
theorem HS.run_at {P Q : Pr} {E N t : ℕ} {q y v : V} {p w : Final.Word} (i : HS M q P Q E) (ag : Matches σ M) (ev : Ev σ q y v t) (rp : Rep h p q) (hy : Rep h w y) (hx : P.P h w) (hN : Within h [p, w] N) :
    ∃ h' r, Final.Runs M (N + E) t h p w h' r ∧ Rep h' r v ∧ Q.P h' r ∧ Ext h h' := by
  obtain ⟨h', r, run, r1, -, -⟩ := ev.heap ag rp hy
  obtain ⟨k1, k2, k3⟩ := i.runs rp hx hN run
  exact ⟨h', r, k1, r1, k2, k3⟩

/-- The word of a state between two operations. -/
def Sw (σ : Setting) (F : File × GFrame) (S : ℕ) : Pr := And (For (Below.stateT σ) F) (.pair .any (Fr σ F.2 S))

noncomputable def stateS (F : File × GFrame) (S : ℕ) : ℕ := (4 * F.1.cells + 10) + (envS F.2 + mirS F.2 + S + 6) + 1

/-- Its tree. -/
theorem Sw.open {d : Final.Word} (i : (Sw σ F S).P h d) : ∃ vF vG, (C.RangeLIS.BelowHalf.File.ty σ).R 0 F.1 vF ∧ (Below.stateT σ).R 0 F (pair vF vG) ∧ (Ws σ vF vG (stateS F S) F.2 S).P h d := by
  obtain ⟨⟨_, ⟨vF, vG, rfl, r1, r2⟩, rep⟩, i2⟩ := i
  obtain ⟨a, u, v, rfl, h1, ⟨-, r3⟩, i3, -⟩ := open_pair i2 rep
  exact ⟨vF, vG, r1, ⟨vF, vG, rfl, r1, r2⟩, ⟨rep, Rch.pair h1 ((Rch.tree r3).le (file_pairs r1)) (fr_upto _ _ i3)⟩, i2⟩

/-- The new state, from the result of a run. -/
theorem Sw.close {r : Final.Word} {w' : V} {z : ℤ} (r1 : (Below.stateT σ).R 0 F w') (r2 : Rep h r (pair w' (int z))) (i : (Pr.pair (.pair .any (Fr σ F.2 S)) (.num z)).P h r) :
    ∃ d, h.at r = some (d, .num z) ∧ (Sw σ F S).P h d := by
  obtain ⟨a, u, v, rfl, h1, ⟨i1, r3⟩, i2, -⟩ := open_pair i r2
  exact ⟨u, by rw [show v = .num z from i2] at h1; exact h1, ⟨_, r1, r3⟩, i1⟩

/-! ### One bound -/

/-- The bounds of the counted theorem that are used. -/
structure Bounds (F : File × GFrame) (m : Ledger) (S₀ D Λ : ℕ) : Prop where
  words : envS F.2 ≤ D
  mirror : mirS F.2 ≤ S₀
  cells : F.1.cells ≤ Λ
  now : m.now ≤ Λ

noncomputable def stepK : ℕ := 100 * (fileK + C.RangeLIS.BelowHalf.assignS.req + codeS + timeS + fileC.pairs + firstC.pairs + phaseC.pairs + V.pairs call + Loop.own +
  C.RangeLIS.BelowHalf.Frame.Layers.assignG.k + C.RangeLIS.BelowHalf.Frame.Layers.askG.k + C.RangeLIS.BelowHalf.Frame.Layers.assignG.req + C.RangeLIS.BelowHalf.Frame.Layers.askG.req + 1000)

/-- **The bound**, without the program itself. `X = (L + D)(Λ + 1)`. -/
noncomputable def stepS (σ : Setting) (S₀ D Λ : ℕ) : ℕ := stepK * ((σ.L + D) * (Λ + 1)) + 20 * S₀

/-- The parts of the bounds, in terms of `X`. -/
theorem parts_le (b : Bounds F m S₀ D Λ) : let X := (σ.L + D) * (Λ + 1)
    1 ≤ X ∧ Λ ≤ X ∧ envS F.2 ≤ X ∧ gain σ (envS F.2) * Λ ≤ X + codeS * X + 6 * (timeS * X) ∧ gain σ (envS F.2) * m.now ≤ X + codeS * X + 6 * (timeS * X) ∧
    ∀ k q n : ℕ, n ≤ Λ → σ.L * (k + q * n) ≤ k * X + q * X := by
  intro X
  have hL : 1 ≤ σ.L := (by norm_num : 1 ≤ 1024).trans σ.pos
  have h1 : σ.L * (Λ + 1) ≤ X := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have h2 : D * (Λ + 1) ≤ X := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have h3 : Λ + 1 ≤ σ.L * (Λ + 1) := Nat.le_mul_of_pos_left _ hL
  have h4 : D ≤ D * (Λ + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h5 : σ.L * Λ ≤ X := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans h1
  have h6 : envS F.2 * Λ ≤ X := (Nat.mul_le_mul b.words (Nat.le_succ _)).trans h2
  have g : gain σ (envS F.2) * Λ ≤ X + codeS * X + 6 * (timeS * X) := by
    have h7 : codeS * Λ ≤ codeS * X := Nat.mul_le_mul_left _ (by omega)
    have h8 : timeS * (σ.L * Λ) ≤ timeS * X := Nat.mul_le_mul_left _ h5
    calc gain σ (envS F.2) * Λ = envS F.2 * Λ + codeS * Λ + 6 * (timeS * (σ.L * Λ)) := by unfold gain; ring
      _ ≤ _ := by omega
  refine ⟨by omega, by omega, b.words.trans (h4.trans h2), g, (Nat.mul_le_mul_left _ b.now).trans g, fun k q n hn => ?_⟩
  have h9 : k * σ.L ≤ k * X := Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans h1)
  have h10 : q * (σ.L * n) ≤ q * X := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hn).trans h5)
  calc σ.L * (k + q * n) = k * σ.L + q * (σ.L * n) := by ring
    _ ≤ _ := by omega

theorem assign_room {N : ℕ} (whole : σ.W = σ.L) (b : Bounds F m S₀ D Λ) {n : ℕ} (hn : n ≤ Λ) (hN : N ≤ stateS F (S₀ + gain σ (envS F.2) * m.now)) :
    N + 4 + assignE σ F.2 S₀ Λ (stateS F (S₀ + gain σ (envS F.2) * m.now) + 6) n + 1000 ≤ stepS σ S₀ D Λ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := parts_le (σ := σ) b
  have h7 := h6 fileK C.RangeLIS.BelowHalf.assignS.req n hn
  have h8 := b.mirror
  have h9 := b.cells
  unfold stepS stepK
  obtain ⟨X, hX⟩ : ∃ X, X = (σ.L + D) * (Λ + 1) := ⟨_, rfl⟩
  rw [← hX] at h1 h2 h3 h4 h5 h7 ⊢
  have c1 : fileC.pairs ≤ fileC.pairs * X := Nat.le_mul_of_pos_right _ h1
  have c2 : firstC.pairs ≤ firstC.pairs * X := Nat.le_mul_of_pos_right _ h1
  have c3 : phaseC.pairs ≤ phaseC.pairs * X := Nat.le_mul_of_pos_right _ h1
  have c4 : V.pairs call ≤ V.pairs call * X := Nat.le_mul_of_pos_right _ h1
  have c5 : Loop.own ≤ Loop.own * X := Nat.le_mul_of_pos_right _ h1
  unfold assignE loopS turnS closeS fileS fileT stateS at *
  rw [whole]
  simp only [Nat.mul_assoc, Nat.add_mul]
  omega

theorem ask_room {N : ℕ} (b : Bounds F m S₀ D Λ) {n : ℕ} (hn : n ≤ Λ) (hN : N ≤ stateS F (S₀ + gain σ (envS F.2) * m.now)) : N + 4 + 3 * opT σ n + 200 ≤ stepS σ S₀ D Λ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := parts_le (σ := σ) b
  have h7 := h6 (C.RangeLIS.BelowHalf.Frame.Layers.assignG.k + C.RangeLIS.BelowHalf.Frame.Layers.askG.k + 200) (C.RangeLIS.BelowHalf.Frame.Layers.assignG.req + C.RangeLIS.BelowHalf.Frame.Layers.askG.req) n hn
  have h8 := b.mirror
  have h9 := b.cells
  unfold stepS stepK
  obtain ⟨X, hX⟩ : ∃ X, X = (σ.L + D) * (Λ + 1) := ⟨_, rfl⟩
  rw [← hX] at h1 h2 h3 h4 h5 h7 ⊢
  unfold opT stateS at *
  simp only [Nat.mul_assoc, Nat.add_mul] at h7 ⊢
  omega

/-! ### The two operations -/

theorem op_in {p d : Final.Word} {q : Op} {N : ℕ} {vp : V} {P Q : Pr} (rp : Rep h p vp) (hd : P.P h d) (up : Upto P N) (hq : ∀ h w, Rep h w q.tree.val → Q.P h w) :
    let (h₁, w) := q.tree.load h
    let (h₂, x) := Final.cons h₁ d w
    Rep h₂ p vp ∧ (Pr.pair P Q).P h₂ x ∧ Within h₂ [p, x] (vp.pairs + N + 4) ∧ (∀ y, Rep h d y → Rep h₂ x (pair y q.tree.val)) ∧ Ext h h₂ := by
  obtain ⟨r1, e1, _⟩ := load_spec q.tree h
  have e2 := Ext.cons (q.tree.load h).1 d (q.tree.load h).2
  refine ⟨rp.mono (e1.trans e2), ⟨_, _, _, rfl, Space.get_cons _ _ _, P.mono (e1.trans e2) hd, Q.mono e2 (hq _ _ r1)⟩, within_op q ((Rch.tree rp).within (up _ _ hd)), fun y hy => Rep.cons (hy.mono e1) r1, e1.trans e2⟩

theorem assign_step (ag : Matches σ M) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room (opQ K e a c)) {x : ℕ} {v : ℤ} (hx : σ.fits x) (hv : σ.fits v) (safe : Below.AssignSafe σ K e a c F x v)
    (le : (assignG K e a c F x v).cost ≤ σ.lim) (b : Bounds F m S₀ D Λ) (small : let zs := (assignS F.1 x v).val.2; ∀ k < zs.length, (st zs F.2 m k).2.now + costAt zs F.2 m k ≤ Λ)
    (file : (assignS F.1 x v).cost ≤ Λ) {p d : Final.Word} (rp : Rep h p (progV K e a c)) (hd : (Sw σ F (S₀ + gain σ (envS F.2) * m.now)).P h d) :
    let (h₁, w) := (Op.assign x (some v)).tree.load h
    let (h₂, x') := Final.cons h₁ d w
    ∃ h' r d', Final.Runs M ((progV K e a c).pairs + stepS σ S₀ D Λ) (opT σ (assignG K e a c F x v).cost) h₂ p x' h' r ∧ h'.at r = some (d', .num 0) ∧ Ext h h' ∧
      (Sw σ (assignG K e a c F x v).val (let zs := (assignS F.1 x v).val.2; S₀ + gain σ (envS F.2) * (st zs F.2 m zs.length).2.now)).P h' d' := by
  obtain ⟨vF, vG, r1, r2, i⟩ := Sw.open hd
  obtain ⟨w', r3, ev⟩ := assign_ev whole slow room r2 hx hv safe le
  have sp := assignC_space (vG := vG) (SZ := stateS F (S₀ + gain σ (envS F.2) * m.now)) (m := m) ag whole slow room r1 hx hv safe le b.mirror b.now small
  obtain ⟨j1, j2, j3, j4, e1⟩ := op_in (q := .assign x (some v)) (Q := .pair (.num 0) (.pair (.num x) (.pair (.num v) (.num 0)))) rp i (fun _ _ i => i.1.2) (fun h w r => by
    obtain ⟨a1, u1, w1, rfl, k1, r1, a2, u2, w2, rfl, k2, r2, a3, u3, w3, rfl, k3, r3, r4⟩ := r
    exact ⟨a1, u1, _, rfl, k1, r1, a2, u2, _, rfl, k2, r2, a3, u3, w3, rfl, k3, r3, r4⟩)
  obtain ⟨h', r, k1, k2, k3, k4⟩ := HS.run_at sp ag ev j1 (j4 _ i.1.1) j2 j3
  obtain ⟨d', k5, k6⟩ := Sw.close r3 k2 k3
  refine ⟨h', r, d', runs_mono k1 ?_, k5, e1.trans k4, k6⟩
  have := assign_room whole b file le_rfl
  omega

theorem ask_step (ag : Matches σ M) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room (opQ K e a c)) {l r : ℕ} (hl : σ.fits l) (hr : σ.fits r) (safe : Below.AskSafe σ K e a c F l r)
    (le : (askG K e a c F l r).cost ≤ σ.lim) (b : Bounds F m S₀ D Λ) (small : (askG K e a c F l r).cost ≤ Λ) {p d : Final.Word} (rp : Rep h p (progV K e a c))
    (hd : (Sw σ F (S₀ + gain σ (envS F.2) * m.now)).P h d) :
    let (h₁, w) := (Op.query l r).tree.load h
    let (h₂, x') := Final.cons h₁ d w
    ∃ h' v d', Final.Runs M ((progV K e a c).pairs + stepS σ S₀ D Λ) (opT σ (askG K e a c F l r).cost) h₂ p x' h' v ∧ h'.at v = some (d', .num (askG K e a c F l r).val) ∧ Ext h h' ∧
      (Sw σ F (S₀ + gain σ (envS F.2) * m.now)).P h' d' := by
  obtain ⟨vF, vG, r1, r2, i⟩ := Sw.open hd
  obtain ⟨ev1, ev⟩ := ask_ev whole slow room r2 hl hr safe le
  have sp := askC_space (SZ := stateS F (S₀ + gain σ (envS F.2) * m.now)) (F := F) (S := S₀ + gain σ (envS F.2) * m.now) ag ev1
  obtain ⟨j1, j2, j3, j4, e1⟩ := op_in (q := .query l r) (Q := .pair (.num 1) (.pair (.num l) (.num r))) rp i (fun _ _ i => i.1.2) (fun h w r => by
    obtain ⟨a1, u1, w1, rfl, k1, r1, a2, u2, w2, rfl, k2, r2, r3⟩ := r
    exact ⟨a1, u1, _, rfl, k1, r1, a2, u2, _, rfl, k2, r2, r3⟩)
  obtain ⟨h', r', k1, k2, k3, k4⟩ := HS.run_at sp ag ev j1 (j4 _ i.1.1) j2 j3
  obtain ⟨d', k5, k6⟩ := Sw.close r2 k2 (pair_mono and_right (fun _ _ => id) k3)
  refine ⟨h', r', d', runs_mono k1 ?_, k5, e1.trans k4, k6⟩
  have := ask_room (σ := σ) b small le_rfl
  omega

end RangeLIS.Machine.BelowRoom
