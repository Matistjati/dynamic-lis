import RangeLIS.Short.LegKeep

/-!
# Short proof, leg calculations, 14: the state of the program, and its time

**Paper:** `lem:prices`, `lem:advance`, `sec:sizes` for one leg calculation.

`playing`: after `k` commands the state of `legOf kit A` consists of the groups `fan k`, a desk with `Keep k`, and the number of events since the last save.
`act_time`: the time of one command; `born_time`: of the birth.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open LegCtx (advTime)

theorem near_empty {S : BelowHalf.Meet.Shape} {k : ℕ} {A B : BelowHalf.Meet.Mat} (e : ∀ i z, ¬ S.Feas i z) : Curve.Low.Near S k A B :=
  (Curve.Path.near (Curve.Low.Path.more (Curve.Path.refl (M := A) fun _ _ _ _ _ _ c _ _ => (e _ _ c).elim) (Nat.zero_le _))).imp fun _ q => ⟨q.1, fun p j f => (e p j f).elim⟩

variable {W : Truth} {r : Life} {E : Env} {A : GMaker} {K h k b a₀ a a' : ℕ} {C : CalcData} {Zs : List (List PaperText.Below.Pt)} {kit : LegKit} {Inv : Calc → Truth → ℕ → (ℕ → GView) → (ℕ → ℕ → Prop) → kit.St → Prop}

/-- The factor of the time of one command. -/
def stepQ (n a a' : ℕ) : ℕ := 1 + L n ^ a + 2 * L n ^ a'

/-- The time that one command may take. -/
noncomputable def actB (A : GMaker) (W : Truth) (r : Life) (C : CalcData) (a a' k : ℕ) : ℕ :=
  2 * C.t + 4 + stepQ W.n a a' * ∑ f ∈ Finset.range C.t, seatPrice A W r (partG W r C true f) (ids A W r C true f) k + L W.n ^ a' * advTime W r C a (ended W r k)

open Classical in
/-- The state after `k` commands. -/
noncomputable def stateAt (kit : LegKit) (A : GMaker) (W : Truth) (r : Life) (C : CalcData) (k : ℕ) (st : kit.St) : LegState kit A := ⟨r.G, C, (fan A W r C true k).toArray, st, unsaved W r k, decide (r.fin k)⟩

/-- **One command.** -/
theorem act_time (Y : LegCtx kit Inv b a₀ a a' W r E A K h C Zs) {c : ℕ × Cmd} (hc : r.cs[k]? = some c) {st : kit.St} (S : Keep kit Inv a₀ W r A C k st) :
    let x := (stateAt kit A W r C k st).act c.1 c.2
    (∃ st', x.val = stateAt kit A W r C (k + 1) st' ∧ Keep kit Inv a₀ W r A C (k + 1) st') ∧ 1 + x.cost ≤ actB A W r C a a' k := by
  classical
  have hk : k < r.cs.length := (List.getElem?_eq_some_iff.1 hc).1
  have sd : r.G.sd = W.seed := Y.X.R.right.seed
  have pay := fan_paid Y.X.A Y.X.I (L W.n ^ a') hc
  obtain ⟨s1, -⟩ := fan_step (A := A) (W := W) (C := C) (leg := true) hc
  obtain ⟨t1, t2, t3⟩ := Y.keep_step hc S
  have fs := Clock.fin_succ hc
  have us := unsaved_succ Y.X.R.right hc
  have ss := Clock.saved_succ hc
  have ds := Clock.date_succ hc
  have ln : ∀ k, (fan A W r C true k).length = C.t := fun k => fan_len
  obtain ⟨D, c⟩ := c
  dsimp only at s1
  unfold actB stepQ
  cases c with
  | event v =>
    have t3 := t3 (by simp)
    have u1 : unsaved W r (k + 1) = unsaved W r k + 1 := by unfold unsaved at us ⊢; rw [ss, ds]; exact us
    have f1 : ¬ r.fin (k + 1) := fun q => by cases fs.1 q
    refine ⟨⟨_, ?_, t3⟩, ?_⟩
    · unfold stateAt LegState.act
      rw [sd]
      simp only [val_bind, val_toArrayL, val_pure, u1, f1, decide_false]
      rw [s1]; rfl
    · unfold stateAt LegState.act
      rw [sd]
      simp only [cost_bind, val_bind, cost_toArrayL, cost_pure]
      rw [s1, ln]
      have t1 : (coldsT (fun s f j τ => kit.cold W.seed.n s C r.G.I f j τ) 1 (fan A W r C true (k + 1)) st).cost ≤ _ := t1
      dsimp only at t1 pay ⊢
      omega
  | finish =>
    obtain ⟨t3, t4⟩ := t2 rfl
    have f1 : r.fin (k + 1) := fs.2 rfl
    have u1 : unsaved W r (k + 1) = unsaved W r k := by unfold unsaved at us ⊢; rw [ss, ds]; exact us
    have e1 : ended W r k = unsaved W r k := by unfold ended; rw [hc]
    refine ⟨⟨_, ?_, t3⟩, ?_⟩
    · unfold stateAt LegState.act
      rw [sd]
      simp only [val_bind, val_toArrayL, val_pure, u1, f1, decide_true]
      rw [s1]; rfl
    · unfold stateAt LegState.act
      rw [sd]
      simp only [cost_bind, val_bind, cost_toArrayL, val_toArrayL, cost_pure]
      rw [s1, ln, e1]
      have t1 : (coldsT (fun s f j τ => kit.cold W.seed.n s C r.G.I f j τ) 1 (fan A W r C true (k + 1)) st).cost ≤ _ := t1
      have t4 : (kit.advance W.seed.n (coldsT (fun s f j τ => kit.cold W.seed.n s C r.G.I f j τ) 1 (fan A W r C true (k + 1)) st).val C r.G.I (partsOf (fan A W r C true (k + 1)).toArray) (unsaved W r k)).cost ≤ _ := t4
      unfold partsOf at t4
      unfold LegState.parts
      dsimp only at t1 t4 pay ⊢
      omega
  | renew =>
    have t3 := t3 (by simp)
    have u1 : unsaved W r (k + 1) = 0 := by unfold unsaved; rw [ss, ds]; exact congrArg List.length (Curve.Ind.Place.own_self _)
    have f1 : ¬ r.fin (k + 1) := fun q => by cases fs.1 q
    refine ⟨⟨_, ?_, t3⟩, ?_⟩
    · unfold stateAt LegState.act
      rw [sd]
      simp only [val_bind, val_toArrayL, val_pure, u1, f1, decide_false]
      rw [s1]; rfl
    · unfold stateAt LegState.act
      rw [sd]
      simp only [cost_bind, val_bind, cost_toArrayL, cost_pure]
      rw [s1, ln]
      have t1 : (coldsT (fun s f j τ => kit.cold W.seed.n s C r.G.I f j τ) 1 (fan A W r C true (k + 1)) st).cost ≤ _ := t1
      dsimp only at t1 pay ⊢
      omega

/-- What the program cuts. -/
noncomputable def cutOf (W : Truth) (r : Life) : CalcData × List (List PaperText.Below.Pt) := (cutT r.G.N.g r.G.I (ptsOf W r.G.I r.G.I.D₀) true r.G.src r.G.i₀ (r.G.i₀ + r.G.src.length - 1)).val

/-- **The birth.** -/
theorem born_time (Y : LegCtx kit Inv b a₀ a a' W r E A K h (cutOf W r).1 (cutOf W r).2) (g1 : 1 ≤ r.G.N.g) :
    (∃ st, (legBirth kit A r.G).val = stateAt kit A W r (cutOf W r).1 0 st ∧ Keep kit Inv a₀ W r A (cutOf W r).1 0 st) ∧
      1 + (legBirth kit A r.G).cost ≤ (35 + 4 * L W.n ^ a + 4 * L W.n ^ a') * (K * (1 + r.G.Z.length + r.G.N.g * (r.G.src.length + 1))) := by
  classical
  have R := Y.X.R.right
  obtain ⟨-, c1⟩ := cut_ok (leg := true) (src := r.G.src) (i₀ := r.G.i₀) (i₁ := r.G.i₀ + r.G.src.length - 1) Y.hW (R.place.slab.2.1) g1 (R.srcs.2.imp fun q => q.2)
  have c2 := fan_born Y.X.A Y.X.K1 Y.X.R Y.X.H Y.X.hi Y.X.I (L W.n ^ a')
  obtain ⟨s1, -⟩ := seats_ok (A := A) Y.X.H
  obtain ⟨k1, k2⟩ := Y.keep_born
  have few := Y.X.H.few
  have f1 : ¬ r.fin 0 := fun ⟨_, q⟩ => by simp at q
  have u1 : unsaved W r 0 = 0 := congrArg List.length (Curve.Ind.Place.own_self _)
  have z := R.list
  have cz : (cutT r.G.N.g r.G.I r.G.Z true r.G.src r.G.i₀ (r.G.i₀ + r.G.src.length - 1)).val = cutOf W r := by unfold cutOf; rw [z]
  constructor
  · refine ⟨_, ?_, k1⟩
    unfold legBirth stateAt
    rw [R.seed]
    simp only [val_bind, val_lenL, val_toArrayL, val_pure, u1, f1, decide_false]
    rw [cz, s1, z]; rfl
  · unfold legBirth
    rw [R.seed]
    simp only [cost_bind, val_bind, val_lenL, cost_lenL, cost_toArrayL, cost_pure]
    rw [cz, s1, fan_len]
    rw [← z] at c1 k2
    obtain ⟨X, hX⟩ : ∃ X, X = 1 + r.G.Z.length + r.G.N.g * (r.G.src.length + 1) := ⟨_, rfl⟩
    rw [← hX] at c1 c2 ⊢
    have p1 : r.G.src.length + r.G.N.g ≤ r.G.N.g * (r.G.src.length + 1) := by nlinarith
    have x1 : 1 + (cutOf W r).1.t + r.G.Z.length + r.G.src.length ≤ X := by omega
    have x2 := Nat.mul_le_mul_left (L W.n ^ a') x1
    have x3 : X ≤ K * X := Nat.le_mul_of_pos_left _ Y.X.K1
    have x4 := Nat.mul_le_mul_left (L W.n ^ a') x3
    have e1 : (35 + 4 * L W.n ^ a + 4 * L W.n ^ a') * (K * X) = 25 * (K * X) + (10 + 4 * L W.n ^ a + 2 * L W.n ^ a') * (K * X) + 2 * (L W.n ^ a' * (K * X)) := by ring
    rw [e1]
    have k2 : (kit.birth W.seed.n false (cutOf W r).1 r.G.I r.G.Z r.G.src r.G.i₀).cost + (coldsT (fun s f j τ => kit.cold W.seed.n s (cutOf W r).1 r.G.I f j τ) 1 (fan A W r (cutOf W r).1 true 0) (kit.birth W.seed.n false (cutOf W r).1 r.G.I r.G.Z r.G.src r.G.i₀).val).cost ≤ _ := k2
    omega

/-- **The state of the program.** -/
theorem playing (Y : LegCtx kit Inv b a₀ a a' W r E A K h (cutOf W r).1 (cutOf W r).2) (g1 : 1 ≤ r.G.N.g) : ∀ {k : ℕ}, k ≤ r.cs.length →
    ∃ st, r.splay (legOf kit A) k = some (stateAt kit A W r (cutOf W r).1 k st) ∧ Keep kit Inv a₀ W r A (cutOf W r).1 k st
  | 0, _ => by
    obtain ⟨⟨st, e, S⟩, -⟩ := born_time Y g1
    refine ⟨st, ?_, S⟩
    show ((legOf kit A).birth r.G).val = _
    rw [← e]
    unfold legOf legWith
    have ne := Y.ne
    dsimp only
    cases q : r.G.src with
    | nil => exact absurd q ne
    | cons v l => rfl
  | k + 1, hk => by
    obtain ⟨st, e, S⟩ := playing Y g1 (k := k) (by omega)
    obtain ⟨c, hc⟩ : ∃ c, r.cs[k]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨⟨st', e', S'⟩, -⟩ := act_time Y hc S
    refine ⟨st', ?_, S'⟩
    rw [← e']
    show (match r.cs[k]? with | some c => ((legOf kit A).act (r.splay (legOf kit A) k) c.1 c.2).val | none => r.splay (legOf kit A) k) = _
    rw [hc, e]; rfl

theorem price_le (Y : LegCtx kit Inv b a₀ a a' W r E A K h (cutOf W r).1 (cutOf W r).2) (g1 : 1 ≤ r.G.N.g) (hk : k < r.cs.length) : r.sprice (legOf kit A) k ≤ actB A W r (cutOf W r).1 a a' k := by
  obtain ⟨st, e, S⟩ := playing Y g1 (k := k) hk.le
  obtain ⟨c, hc⟩ : ∃ c, r.cs[k]? = some c := ⟨_, List.getElem?_eq_getElem hk⟩
  obtain ⟨-, q⟩ := act_time Y hc S
  refine le_trans (le_of_eq ?_) q
  unfold Life.sprice
  rw [hc, e]
  show 1 + (((stateAt kit A W r (cutOf W r).1 k st).act c.1 c.2).cost + 0) = _
  rfl

end RangeLIS.Short
