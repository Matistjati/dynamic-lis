import RangeLIS.Machine.BelowJoinWide
import RangeLIS.Machine.BelowTurn
import RangeLIS.Machine.BelowSafeRenewEpoch

/-!
# The third theorem, assembly 3: the states of a run, and the parts in the form of the assembly

* `Kept env k G`: what is known of an epoch `G` after `k` of its phases: its numbers (`EpochSize`) and the lengths of its lists of layers (`EpochLayers`).
* **`held_at`**: every state `stateAt K e a c ω A as` of a run, for any random bits `ω`: the file is right for the present array, and the frame holds an epoch that is `Kept`, or none. From `layers_run` (`BelowHalf/SizeLayersRun.lean`).
* `place_at`: the parameters of the run have the room that the parts ask for (`Place`).

The conditions of the parts of the three programs, and where they are proved:

| Part | Theorem | File |
|---|---|---|
| preprocessing builds the file | `file_build` | `BelowFileBuild.lean` |
| preprocessing computes the parameters | `start_numbers` | `BelowJoinStart.lean` |
| a new epoch, from any proper slots | `epoch_renew`, here, from `BelowSafe.renew_safe` | `BelowSafeRenewEpoch.lean`, one term: `BelowStartEpoch.lean` |
| an assignment changes the file | `BelowFile.assign_wide` | `BelowFileWide.lean` |
| one phase at an epoch | `BelowSafe.ePush_safe` | `BelowEvent.lean` |
| a query at an epoch | `epoch_ask`, here, from `Below.Ask.epoch_ask` | `BelowAskTop.lean` |
| the loop over the phases, with the clock and the jobs | `BelowTurn.loop_safe` | `BelowTurn.lean` |
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowJoin

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.BelowHalf.Frame.Layers
open BelowRoom (Wide stateAt ledgerAt frame₀)
open BelowSafe (Place)
open BlocksSafe (Far)
open Scale (side)
open WaveLIS (Point)

/-- What is known of an epoch after `k` phases. -/
def Kept (env : Env) (k : ℕ) (G : GState) : Prop := EpochSize env k G ∧ EpochLayers env k G

/-- The number of columns of the grid: two for every slot of the file. -/
def cols (A : List ℤ) : ℕ := 2 * (buildS A).val.own.size

/-- The random words. -/
abbrev wordsOf (a c : ℕ) (ω : List Bool) (A : List ℤ) : List ℕ := (Odds.drawS a c A.length ω).val

/-- The parameters of the frame of a run. -/
abbrev parsOf (a c : ℕ) (ω : List Bool) (A : List ℤ) : Env := Env.std A.length (side A.length) (cols A) (wordsOf a c ω A)

variable {σ : Setting} {K e a c n B : ℕ} {ω : List Bool} {A : List ℤ}

theorem cols_le (hA : 1 ≤ A.length) : (buildS A).val.own.size ≤ 12 * A.length ∧ cols A ≤ 24 * A.length := by
  have h := (buildS_spec A).1.length_slots
  have e : (buildS A).val.own.size = (buildS A).val.slots.length := (Array.length_toList ..).symm
  have := Gap.slotN_le' hA
  unfold cols
  omega

theorem state_snd (K e a c : ℕ) (ω : List Bool) (A : List ℤ) (qs : List (ℕ × ℤ)) : (stateAt K e a c ω A qs).2 =
    (goF E (filePhases (buildS A).val qs) (startF E K e a c ω A.length (buildS A).val.own).val ⟨(startF E K e a c ω A.length (buildS A).val.own).cost, 0⟩).1 := by
  unfold stateAt ledgerAt frame₀; rfl

/-- The frame of a run, in the words of `layers_run`. By an equation between `E` and `epochS` alone, so that no kernel has to compare two whole runs. -/
theorem state_index (K e a c : ℕ) (ω : List Bool) (A : List ℤ) (qs : List (ℕ × ℤ)) : (stateAt K e a c ω A qs).2 =
    (((index epochS K e a c).pushS (startF epochS K e a c ω A.length (buildS A).val.own).val (filePhases (buildS A).val qs)).val : GFrame) :=
  (state_snd K e a c ω A qs).trans (eq_of_heq (goF_heq (show E = epochS from rfl) K e a c ω A.length (buildS A).val.own (filePhases (buildS A).val qs) _))

/-- **Every state of a run**, on every tape. -/
theorem held_at (hA : 1 ≤ A.length) {qs : List (ℕ × ℤ)} (h : ∀ x ∈ qs, x.1 < A.length) : let s := stateAt K e a c ω A qs
    FileInv (arrayRun A qs) s.1 ∧ Proper A.length s.1.slots ∧ 2 * s.1.slots.length = cols A ∧ BelowTurn.Held A.length (cols A) (wordsOf a c ω A) (Kept (parsOf a c ω A)) (cap K e A.length) s.1.slots s.2 := by
  intro s
  obtain ⟨f1, f2, f3⟩ := file_run A qs h
  have la := length_arrayRun A qs
  have p := f1.holds.proper
  rw [la] at p
  have l1 := f1.length_slots
  have l0 := (buildS_spec A).1.length_slots
  rw [la] at l1
  have e0 : (buildS A).val.own.size = (buildS A).val.slots.length := (Array.length_toList ..).symm
  obtain ⟨g1, g2⟩ := layers_run K e a c ω hA (cols_le hA).1 (buildS_spec A).1.holds.proper f2
  have es := state_index K e a c ω A qs
  rw [← es] at g1 g2
  exact ⟨f1, p, by unfold cols; change 2 * (fileRun (buildS A).val qs).slots.length = _; omega, ⟨g1.tame, g1.mirror.trans f3, fun x hx => ⟨g1.live x hx, g2 x hx⟩⟩⟩

/-- **The place of the run.** -/
theorem place_at (w : Wide σ K e a c (2 * roomG K e a c) A.length B) (hA : 1 ≤ A.length) : Place σ (parsOf a c ω A) := w.place hA ω (cols_le hA).2

/-! ### A new epoch and a query, in the form of the assembly -/

/-- **A new epoch**, from any proper slots, at any moment. -/
theorem epoch_renew {Y : ℕ} {ws : List ℕ} (H : Place σ (Env.std n (side n) Y ws)) (hY : Y ≤ 24 * n) {M : Array (Option ℕ)} (hM : Proper n M.toList) (hl : 2 * M.toList.length = Y) :
    C.RangeLIS.BelowHalf.Frame.Layers.eRenew.Safe σ (Env.std n (side n) Y ws) M (Below.dom σ) (Below.dom σ) :=
  BelowSafe.renew_safe H hY hM hl

/-- **A query at an epoch**, `i` and `j` are even heights of the grid. -/
theorem epoch_ask {env : Env} (H : Place σ env) {k : ℕ} (hk : k < env.E) {G : GState} (hG : Kept env k G) {i j : ℤ} (hi : 0 ≤ i) (hij : i ≤ j) (hj : j ≤ 2 * env.n) :
    C.RangeLIS.BelowHalf.Frame.Layers.eAsk.Safe σ env G i j (Below.dom σ) (Below.dom σ) :=
  Below.Ask.epoch_ask H hk hG hi hij hj

end RangeLIS.Machine.BelowJoin
