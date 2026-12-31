import RangeLIS.Machine.BelowTop
import RangeLIS.BelowHalf.SizeClosed

/-!
# The conditions of an assignment: the frame

An assignment changes the file and gets a list of phases; each phase goes to the frame (`hPush`): the mirror, the epoch as a job with the limit `credit + U`, the clock, and at the end of an epoch a new one
as a job with what is left. **`loop_safe`**: along the whole list the conditions of `hPush` hold.

What the frame needs of the epoch is the structure `Parts`, for some property `P k G` of an epoch `G` after `k` phases:
* `push`: one phase at an epoch (`ePush_safe`, `BelowEvent.lean`), and `P` goes on;
* `renew`: the building of an epoch from any proper slots (`renew_safe`, `BelowSafeRenewEpoch.lean`), and `P` holds for the new one.

What this does NOT say: that `Parts` holds. It is a hypothesis here; `parts_of` (`BelowJoin.lean`) proves it. Nothing of the file (`assignS.Safe`) is in this file.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowTurn

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.BelowHalf.Frame.Layers
open Scale (side)
open WaveLIS (Point)

/-- The parameters of the frame for `n` cells. -/
abbrev env (n Y : ℕ) (ws : List ℕ) : Env := Env.std n (side n) Y ws

/-- **What the frame needs of an epoch.** -/
structure Parts (σ : Setting) (n Y : ℕ) (ws : List ℕ) (P : ℕ → GState → Prop) : Prop where
  push : ∀ (k : ℕ) (z : Point) (up : Bool) (G : GState), k + 1 ≤ (env n Y ws).E → OnGrid (env n Y ws) z → P k G →
    C.RangeLIS.BelowHalf.Frame.Layers.ePush.Safe σ (env n Y ws) G z up (Below.dom σ) (Below.dom σ) ∧ P (k + 1) (ePush (env n Y ws) G z up).val
  renew : ∀ M : Array (Option ℕ), Proper n M.toList → 2 * M.toList.length = Y →
    C.RangeLIS.BelowHalf.Frame.Layers.eRenew.Safe σ (env n Y ws) M (Below.dom σ) (Below.dom σ) ∧ P 0 (eRenew (env n Y ws) M).val

/-- **The frame between two phases**, for the slots `f`. -/
structure Held (n Y : ℕ) (ws : List ℕ) (P : ℕ → GState → Prop) (U : ℕ) (f : Slots) (F : GFrame) : Prop where
  tame : Tame E (env n Y ws) U U F
  mirror : F.mirror.toList = f
  live : ∀ x, F.live = some x → P F.age x

variable {σ : Setting} {n Y U : ℕ} {ws : List ℕ} {P : ℕ → GState → Prop} {f : Slots} {F : GFrame} {z : Phase}

/-! What `hPush` leaves, by `pushWith_out` and not by unfolding `pushF E`: that is too much for two of the other kernels (`scripts/kernels.sh`). -/

theorem gPush_val {k : ℕ} {e : Env} {s : GState} {z : Point} {up : Bool} {y : GState} {u : ℕ} (h : (gPush k e s z up).val = some (y, u)) : y = (ePush e s z up).val := by
  unfold gPush at h
  exact (Guard.meterS_some h).1

theorem gRenew_val {k : ℕ} {e : Env} {M : Array (Option ℕ)} {y : GState} (h : (gRenew k e M).val = some y) : y = (eRenew e M).val := by
  have h' := (Guard.stopS_val k (eRenew e M)).symm.trans h
  split_ifs at h'
  exact (Option.some.inj h').symm

theorem hPush_out (F : GFrame) (z : Phase) : (hPush F z).val.mirror = (mirS F.mirror z).val ∧ ∀ y, (hPush F z).val.live = some y → ∃ x, F.live = some x ∧
    (((hPush F z).val.age = F.age + 1 ∧ ∃ k u, (gPush k F.env x z.head z.fill).val = some (y, u)) ∨ ((hPush F z).val.age = 0 ∧ ∃ k, (gRenew k F.env (mirS F.mirror z).val).val = some y)) :=
  pushWith_out gPush gRenew F z (by rw [hPush_with])

theorem tame_push {en : Env} {q : ℕ} (h : Tame E en U q F) (z : Phase) : Tame E en U q (hPush F z).val := by rw [hPush_eq]; exact h.push z

/-- **One phase keeps this.** -/
theorem Held.next (H : Parts σ n Y ws P) (hf : Proper n f) (hl : 2 * f.length = Y) (h : Held n Y ws P U f F) (hz : z.Ok n f) :
    Held n Y ws P U (Phase.act f z) (hPush F z).val := by
  have m : (mirS F.mirror z).val.toList = Phase.act f z := by rw [(mirS_spec _ _).1, h.mirror]
  have he : F.env = env n Y ws := h.tame.env_eq
  obtain ⟨o1, o2⟩ := hPush_out F z
  refine ⟨tame_push h.tame z, by rw [o1, m], fun y hy => ?_⟩
  obtain ⟨x, hx, ⟨a, k, u, o⟩ | ⟨a, k, o⟩⟩ := o2 y hy
  · rw [a, gPush_val o, he]
    exact (H.push F.age z.head z.fill x h.tame.age (on_grid hf hl hz) (h.live x hx)).2
  · rw [a, gRenew_val o, he]
    exact (H.renew (mirS F.mirror z).val (by rw [m]; exact hf.act hz) (by rw [m]; simpa [Phase.act] using hl)).2

/-- **The conditions of one phase.** -/
theorem push_safe (H : Parts σ n Y ws P) (tight : Tight σ) (small : ∀ m : ℕ, m ≤ σ.lim → σ.fits m = true) (hY : Y ≤ 24 * n) (lim : (env n Y ws).E * U + U + (env n Y ws).E + 60 * n + 60 ≤ σ.lim)
    (hf : Proper n f) (hl : 2 * f.length = Y) (h : Held n Y ws P U f F) (hz : z.Ok n f) : C.RangeLIS.BelowHalf.Frame.Layers.hPush.Safe σ F z := by
  have m : (mirS F.mirror z).val.toList = Phase.act f z := by rw [(mirS_spec _ _).1, h.mirror]
  have g : OnGrid (env n Y ws) z.head := on_grid hf hl hz
  have cr := h.tame.credit_le
  have ag := h.tame.age
  have uu := h.tame.U_eq
  have ee := h.tame.env_eq
  have fc : σ.fits ((F.credit + F.U : ℕ) : ℤ) = true := small _ (by omega)
  have fa : σ.fits ((F.age + 1 : ℕ) : ℤ) = true := small _ (by omega)
  have li : F.credit + F.U + 1 ≤ σ.lim := by omega
  have hd : C.RangeLIS.BelowHalf.Phase.head.Safe σ z := by
    change (0 < 2 * (z.slot : ℤ) + 2 ∧ 2 * (z.slot : ℤ) + 2 ≤ Y) ∧ 0 < 2 * (z.idx : ℤ) + 2 ∧ 2 * (z.idx : ℤ) + 2 ≤ 2 * n at g
    have a := small (2 * z.slot) (by omega); have b := small (2 * z.slot + 2) (by omega); have c := small (2 * z.idx) (by omega); have d := small (2 * z.idx + 2) (by omega)
    push_cast at a b c d
    exact ⟨a, b, c, d⟩
  refine ⟨fun _ _ => tight, fun _ _ => fc, fun _ _ => hd, fun _ _ => li, fun x hx _ => ?_, fun _ _ _ _ _ _ _ _ _ => fa, fun _ _ _ _ _ _ _ _ _ _ => fa, fun _ _ _ _ _ _ _ _ _ _ => fc,
    fun _ _ _ _ _ _ _ _ _ _ => tight, fun _ _ _ _ _ _ _ _ _ _ => fc, fun _ _ _ _ _ _ _ y _ _ => by omega, fun M hM _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
  · rw [ee]; exact (H.push F.age z.head z.fill x ag g (h.live x hx)).1
  · subst hM; rw [ee]; exact (H.renew _ (by rw [m]; exact hf.act hz) (by rw [m]; simpa [Phase.act] using hl)).1

/-- **The conditions of the loop over the phases of an assignment.** -/
theorem loop_safe (H : Parts σ n Y ws P) (tight : Tight σ) (small : ∀ m : ℕ, m ≤ σ.lim → σ.fits m = true) (hY : Y ≤ 24 * n) (lim : (env n Y ws).E * U + U + (env n Y ws).E + 60 * n + 60 ≤ σ.lim) :
    ∀ (zs : List Phase) {f : Slots} {F : GFrame}, Proper n f → 2 * f.length = Y → Legal n f zs → Held n Y ws P U f F →
      Loop.Dom hPush (fun F z => True → C.RangeLIS.BelowHalf.Frame.Layers.hPush.Safe σ F z) F zs
  | [], _, _, _, _, _, _ => trivial
  | _ :: zs, _, _, hf, hl, hz, h =>
    ⟨fun _ => push_safe H tight small hY lim hf hl h hz.1, loop_safe H tight small hY lim zs (hf.act hz.1) (by simpa [Phase.act] using hl) hz.2 (h.next H hf hl hz.1)⟩

end RangeLIS.Machine.BelowTurn
