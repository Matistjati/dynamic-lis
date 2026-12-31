import RangeLIS.Machine.BelowRoomFold

/-!
# The loop over the phases of an assignment: its memory

`push_ok`: the hypothesis of `Loop.loop_space` for the function `push` of the program of the theorem, with the invariant of `BelowRoomFold.lean`. **`phases_space`**: the loop needs at most `loopS` pairs more than are in use when it
begins, and the epoch at the end reaches at most `cap` pairs. `f`: the closure of `push`; it holds the environment, with the state before the assignment.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.BelowRoom

open V Space Sim CubeRoom
open RangeLIS.BelowHalf (Phase)
open RangeLIS.BelowHalf.Frame (Ledger)
open RangeLIS.BelowHalf.Frame.Layers (GFrame hPush)
open Final (Heap)
open Final.Word

variable {M : Final.Machine} {σ : Setting} {h : Heap} {zs : List Phase} {F : GFrame} {m : Ledger} {S₀ M₁ Sf Sz : ℕ} {P : Pr} {f env : V}

theorem runs_mono {N N' t : ℕ} {h h' : Heap} {p x v : Final.Word} (r : Final.Runs M N t h p x h' v) (l : N ≤ N') : Final.Runs M N' t h p x h' v :=
  ⟨r.1, fun i hi s hs => (r.2 i hi s hs).mono (fun _ h => h) l⟩

/-- The function `push`, called with a frame, returns this program and its environment. -/
noncomputable def firstC : V := both (quote phaseC) ident

theorem first_turn (ag : Matches σ M) {W : ℕ} {cw u fw w : Final.Word} (hc : Rep h cw call) (hu : h.at u = some (fw, w)) (hF : (Pr.tree (.pair firstC env) Sf).P h fw) (hw : P.P h w) (up : Upto P W) :
    ∃ h₂ g, Final.Runs M (V.pairs call + (Sf + W + 1) + 18) 6 h cw u h₂ g ∧ (Pr.pair (.tree phaseC phaseC.pairs) (.pair (.tree (.pair firstC env) Sf) P)).P h₂ g := by
  obtain ⟨-, -, y, -, -, -, ry⟩ := P.rch hw
  have ru : Rep h u (.pair (.pair firstC env) y) := Under.pair_rep hu hF.1 ry
  have ev : Ev σ call (.pair (.pair firstC env) y) (.pair phaseC (.pair (.pair firstC env) y)) 6 := Ev.call ((Ev.quote _ _).both Ev.ident)
  obtain ⟨h₂, g, run, -, -, -⟩ := ev.heap ag hc ru
  have hx : (Pr.pair (.tree (.pair firstC env) Sf) P).P h u := by
    cases u with
    | num z => cases hu
    | ptr p => exact ⟨p, _, _, rfl, hu, hF, hw⟩
  refine ⟨h₂, g, (run.within ((Rch.tree hc).within ((upto_tree.pair up) _ _ hx))).1, (HT.runs (T := 6) (HT.call (c := firstC) (S := Sf) (fun h w i => ?_) (HT.both HT.quote HT.ident)) hc hx run le_rfl).1⟩
  obtain ⟨a, u, v, h1, h2, h3, h4⟩ := i
  obtain ⟨b, u', v', k1, k2, k3, k4⟩ := split h3
  exact ⟨a, u, v, h1, h2, ⟨b, u', v', k1, k2, k3, _, k4.2⟩, P.rch h4⟩

/-- Pairs for one turn, with the state before it. -/
noncomputable def turnS (σ : Setting) (Sf : ℕ) (F : GFrame) (S₀ M₁ : ℕ) : ℕ := V.pairs call + phaseC.pairs + Sf + envS F + mirS F + S₀ + 2 * (gain σ (envS F) * M₁) + 29

theorem push_ok (ag : Matches σ M) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room C.RangeLIS.BelowHalf.Frame.Layers.hPush.room)
    (safe : ∀ k < zs.length, C.RangeLIS.BelowHalf.Frame.Layers.hPush.Safe σ (st zs F m k).1 (zAt zs k)) (small : ∀ k < zs.length, (st zs F m k).2.now + costAt zs F m k ≤ M₁)
    (fit : ∀ k < zs.length, costAt zs F m k ≤ σ.lim) (hS : mirS F ≤ S₀) {vzs : List V} (len : vzs.length = zs.length) (hz : ∀ (k : ℕ) (hk : k < vzs.length), (phaseT σ).R 0 (zAt zs k) vzs[k])
    {cw fw : Final.Word} (hc : Rep h cw call) (hF : (Pr.tree (.pair firstC env) Sf).P h fw) :
    Loop.Push M h cw fw vzs (fun k => (Fr σ (st zs F m k).1 (cap σ S₀ zs F m k)).P) (fun k => (Mid σ (.pair firstC env) Sf (st zs F m k).1 (cap σ S₀ zs F m k)).P)
      (costAt zs F m) (fun _ => 6) (fun k => phaseT' σ (costAt zs F m k)) (turnS σ Sf F S₀ M₁) where
  inv_keeps _ _ _ _ k r := fr_stable _ _ _ k r
  mid_keeps _ _ _ _ k r := mid_stable _ _ _ k r
  first k hk h₁ w u e hw hu := by
    rw [len] at hk
    obtain ⟨e1, e2⟩ := envs_at (F := F) (m := m) hk.le
    obtain ⟨h₂, g, r1, r2⟩ := first_turn ag (hc.mono e) hu ((Pr.tree _ _).mono e hF) hw fr_upto
    refine ⟨6, le_rfl, h₂, g, runs_mono r1 ?_, r2⟩
    have := Nat.mul_le_mul_left (gain σ (envS F)) (small k hk)
    rw [e1, e2]
    unfold turnS cap
    rw [Nat.mul_add] at this
    omega
  second k hk h₁ g z u e hg hz' hu := by
    have hk' := len ▸ hk
    obtain ⟨e1, e2⟩ := envs_at (F := F) (m := m) hk'.le
    obtain ⟨h₂, r, w, r1, r2, S', r3, r4⟩ := second_turn ag whole slow room (safe k hk') (fit k hk') (hc.mono e) hu hg hz' (hz k hk)
    refine ⟨_, le_rfl, h₂, r, w, runs_mono r1 ?_, r2, ?_⟩
    · have a := Nat.mul_le_mul_left (gain σ (envS F)) (small k hk')
      have b := gain_le (σ := σ) (D := envS F) (c := costAt zs F m k) (push_cost _ _)
      rw [e1, e2]
      unfold turnS cap
      change _ + 3 * phaseT' σ (costAt zs F m k) ≤ _
      rw [Nat.mul_add] at a
      omega
    · have le := cap_step (σ := σ) (F := F) (m := m) hS hk' r4
      rw [show (st zs F m (k + 1)).1 = (hPush (st zs F m k).1 (zAt zs k)).val by rw [st_next hk']]
      exact fr_le r3 le

/-! ### The whole loop -/

theorem codes_of : ∀ (zs : List Phase) (v : V), (Ty.list (phaseT σ)).R 0 zs v → ∃ vzs : List V, v = Loop.codes vzs ∧ vzs.length = zs.length ∧ ∀ (k : ℕ) (hk : k < vzs.length), (phaseT σ).R 0 (zAt zs k) vzs[k]
  | [], v, h => ⟨[], h, rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | z :: zs, _, ⟨a, b, rfl, h1, h2⟩ => by
    obtain ⟨vzs, rfl, e, i⟩ := codes_of zs b h2
    refine ⟨a :: vzs, rfl, congrArg (· + 1) e, fun k hk => ?_⟩
    cases k with
    | zero => exact h1
    | succ k => exact i k (Nat.lt_of_succ_lt_succ hk)

noncomputable def loopS (σ : Setting) (Sf Sz : ℕ) (F : GFrame) (S₀ M₁ : ℕ) : ℕ := turnS σ Sf F S₀ M₁ + Sf + Sz + Loop.own

theorem phases_space (ag : Matches σ M) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room C.RangeLIS.BelowHalf.Frame.Layers.hPush.room)
    (safe : ∀ k < zs.length, C.RangeLIS.BelowHalf.Frame.Layers.hPush.Safe σ (st zs F m k).1 (zAt zs k)) (small : ∀ k < zs.length, (st zs F m k).2.now + costAt zs F m k ≤ M₁) (start : m.now ≤ M₁)
    (fit : (Loop.foldS hPush F zs).cost ≤ σ.lim) (hS : mirS F ≤ S₀) :
    HS M Loop.prog (.pair (.tree (.pair firstC env) Sf) (.pair (Fr σ F (cap σ S₀ zs F m 0)) (And (For (Ty.list (phaseT σ)) zs) (.reach Sz))))
      (.pair (Fr σ (Loop.foldS hPush F zs).val (cap σ S₀ zs F m zs.length)) .any) (loopS σ Sf Sz F S₀ M₁) := by
  rw [fold_cost zs F m] at fit
  have fit' : ∀ k < zs.length, costAt zs F m k ≤ σ.lim := fun k hk => by
    have := Finset.single_le_sum (f := costAt zs F m) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hk)
    omega
  refine HS.loop upto_tree (fun _ _ i => i.2) fun h fw sw zw cw hc hF hs hz' => ?_
  obtain ⟨⟨v, rv, rep⟩, -⟩ := hz'
  obtain ⟨vzs, rfl, len, hz⟩ := codes_of zs v rv
  refine ⟨vzs, _, _, _, _, _, rep, push_ok ag whole slow room safe small fit' hS len hz hc hF, hs, (fr_upto _ _ hs).le ?_, ?_, fun h' w' i => ?_⟩
  · unfold turnS cap
    have := Nat.mul_le_mul_left (gain σ (envS F)) start
    change _ + _ + (_ + _ * m.now) + _ ≤ _
    omega
  · rw [len]
    refine (fit.trans σ.lim_le).trans_lt ?_
    rw [← ag.word]
    exact Nat.pow_lt_pow_right (by norm_num) (by have := σ.pos; omega)
  · rw [len] at i
    rw [fold_val zs F m]
    exact i

end RangeLIS.Machine.BelowRoom
