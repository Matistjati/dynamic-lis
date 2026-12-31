import RangeLIS.Machine.BelowJoinParts
import RangeLIS.Machine.BelowJoinStart
import RangeLIS.Machine.BelowFileBuild
import RangeLIS.Machine.BelowFileWide
import RangeLIS.Machine.BelowRoom

/-!
# The third theorem, assembly 4: `BelowHalfLIS` without hypotheses

* `parts_of`: what the frame needs of an epoch (`BelowTurn.Parts`): one phase at an epoch and the building of an epoch, each with its condition and with what is known of the epoch afterwards.
* **`safe_ok`**: preprocessing, an assignment and a query meet their conditions in every state of a run, on every machine setting that is `Wide` with `G = 2 * roomG K e a c`: every number that they make fits into a word.
* `safe_stmt : SafeStmt`, the hypothesis of `BelowRoom.below_half`, and **`below_lis : BelowHalfLIS`**, the third theorem: range LIS with `n^(4/9)` steps, up to logarithms, for a query and, amortised, for an assignment, on words.

What the theorem says and does not say is in `BelowRoomClaim.lean`. The same on a word RAM: `RamBelowJoin.lean`. Nothing about times or answers is proved here: they come from the counted theorem through `below_half`. Here is only that nothing overflows.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowJoin

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.BelowHalf.Frame.Layers
open BelowRoom (Wide stateAt SafeOk SafeStmt BelowHalfLIS below_half)
open BelowSafe (Place)
open Scale (side)

variable {σ : Setting} {K e a c n B : ℕ} {ω : List Bool} {A : List ℤ}

/-! The bounds of the library speak of `epochS.push` and `renewS epochS`, the frame of `ePush` and `eRenew`. The two are the same by definition; `kept_of` keeps the comparison to one equation between programs, because
two of the other kernels (`scripts/kernels.sh`) do not finish it inside `Kept`. -/

theorem kept_of {env : Env} {k : ℕ} {m : Steps EState} {m' : Steps epochS.State} (h : m = m') (a : EpochSize env k m'.val) (b : EpochLayers env k m'.val) : Kept env k m.val := by subst h; exact ⟨a, b⟩

theorem ePush_eq (env : Env) (G : GState) (z : WaveLIS.Point) (up : Bool) : ePush env G z up = (epochS.push env G z up : Steps EState) := rfl
theorem eRenew_eq (env : Env) (M : Array (Option ℕ)) : eRenew env M = (renewS epochS env M : Steps EState) := rfl

/-- For any name `en` of the parameters: `BelowTurn.env` in the statement and `Env.std` in the bounds are the same only by definition. -/
theorem parts_for {Y : ℕ} {ws : List ℕ} {en : Env} (hs : en = Env.std n (side n) Y ws) (he : en = BelowTurn.env n Y ws) (hn : 1 ≤ n) (hY : Y ≤ 24 * n) (H : Place σ en) : BelowTurn.Parts σ n Y ws (Kept en) := by
  have push : ∀ (k : ℕ) (z : WaveLIS.Point) (up : Bool) (G : GState), k + 1 ≤ en.E → OnGrid en z → Kept en k G →
      C.RangeLIS.BelowHalf.Frame.Layers.ePush.Safe σ en G z up (Below.dom σ) (Below.dom σ) ∧ Kept en (k + 1) (ePush en G z up).val := fun _ _ up _ hk hz hG =>
    ⟨BelowSafe.ePush_safe H hk hz up hG.1 hG.2, kept_of (ePush_eq _ _ _ _) (epoch_push H.large hk hz up hG.1) (epoch_layers_push H.large hk hz up hG.1 hG.2)⟩
  have renew : ∀ M : Array (Option ℕ), Proper n M.toList → 2 * M.toList.length = Y →
      C.RangeLIS.BelowHalf.Frame.Layers.eRenew.Safe σ en M (Below.dom σ) (Below.dom σ) ∧ Kept en 0 (eRenew en M).val := by
    subst hs
    exact fun _ hM hl => ⟨epoch_renew H hY hM hl, kept_of (eRenew_eq _ _) (renew_size hn hY hM hl) (renew_layers hn hY hM hl)⟩
  clear hs
  subst he
  exact ⟨push, renew⟩

/-- **What the frame needs of an epoch.** -/
theorem parts_of {Y : ℕ} {ws : List ℕ} (hn : 1 ≤ n) (hY : Y ≤ 24 * n) (H : Place σ (Env.std n (side n) Y ws)) : BelowTurn.Parts σ n Y ws (Kept (Env.std n (side n) Y ws)) :=
  parts_for rfl rfl hn hY H

/-- **The conditions of the three programs hold in every run.** -/
theorem safe_ok (K e a c : ℕ) : SafeOk K e a c (2 * roomG K e a c) where
  start σ n B ω A w hA hn hy hω := by
    subst hA
    have sz := size_keys A
    refine ⟨file_build w hn hy, fun F hF => ?_⟩
    subst hF
    rw [sz]
    have p := (buildS_spec A).1.holds.proper
    refine start_numbers w hn (cols_le hn).1 fun M hM => ?_
    exact epoch_renew (place_at w hn) (cols_le hn).2 (by rw [hM]; exact p) (by rw [hM, Array.length_toList]; rfl)
  assign σ n B ω A w hA hn hy hω qs has _ x v hx hv := by
    subst hA
    obtain ⟨f, p, l, h⟩ := held_at (K := K) (e := e) (a := a) (c := c) (ω := ω) hn fun x hx => (has x hx).1
    have la := length_arrayRun A qs
    refine ⟨BelowFile.assign_wide (A := arrayRun A qs) (B := B) (by rw [la]; exact w) (by unfold roomG; omega) (by rw [la]; exact hn) f x v, fun r hr => ?_⟩
    subst hr
    obtain ⟨-, lg, -⟩ := assignS_spec f (p := x) (by rw [la]; exact hx) v
    rw [la] at lg
    exact BelowTurn.loop_safe (parts_of hn (cols_le hn).2 (place_at w hn)) w.tight w.small (cols_le hn).2 (w.turn hn) _ p l lg h
  ask σ n B ω A w hA hn hy hω qs has _ l r hl hr := by
    subst hA
    obtain ⟨-, -, -, h⟩ := held_at (K := K) (e := e) (a := a) (c := c) (ω := ω) hn fun x hx => (has x hx).1
    have t := w.turn hn (X := cols A) (ws := wordsOf a c ω A)
    have H := place_at (ω := ω) w hn
    refine ⟨fun _ => w.small _ (by omega), fun _ => w.small _ (by omega), fun _ => w.small _ (by omega), fun lr => ⟨fun _ _ => w.tight, fun _ _ => by rw [h.tame.Q_eq]; have := h.tame.age; change _ < side A.length ^ 5 at this; change side A.length ^ 5 * _ + _ + side A.length ^ 5 + _ + _ ≤ _ at t; omega, fun G hG _ => ?_⟩⟩
    rw [h.tame.env_eq]
    exact epoch_ask H h.tame.age (h.live G hG) (by positivity) (by push_cast; omega) (by change _ ≤ 2 * (A.length : ℤ); push_cast; omega)

theorem safe_stmt : SafeStmt := fun K e a c => ⟨_, safe_ok K e a c⟩

/-- **The third theorem.** -/
theorem below_lis : BelowHalfLIS := below_half safe_stmt

end RangeLIS.Machine.BelowJoin
