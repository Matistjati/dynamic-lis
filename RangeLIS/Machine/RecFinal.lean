import RangeLIS.Machine.RecWorst
import RangeLIS.Machine.HeapMatch

/-!
# Build, assign and query of the deterministic structure, as programs of the machine

One theorem per operation of `RangeLIS.Corridor.Worst` at the instance `corridor`: `build_machine`, `assign_machine`, `query_machine`. Each says: there are
one program and constants `k`, `K`, `Q` such that for every machine setting with `W = L` (`L` the word length), every array and every state, if the numbers
fit (`Safe`) and the operation makes `c` counted steps, `c ≤ lim`, the program returns the code of what the Lean program returns, and `c`, within
`L (k + K c)` steps. The programs do not depend on the array, its length, the height of the blocks, the period or the machine. `StateR` says how a state is
stored; it is the same relation in the three theorems, so the operations can follow each other.

`setting_exists`: every machine of `Statement.lean` with long enough words satisfies the hypotheses about the setting, for every `lim ≤ 2 ^ (L / 2)`.

NOT said here: that `Safe` holds (this needs bounds for the numbers; it is false for a sequence of assignments that is too long for the word, because the
structure counts its periods); that `c ≤ lim`; anything about space (`lim` bounds one operation).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

namespace RangeLIS.Machine

open V RangeLIS.Corridor

/-- The constant for the unpaid work of a job. The programs of the three operations agree on it. -/
noncomputable def stateK : ℕ := max C.RangeLIS.Machine.buildT.req_1 (max C.RangeLIS.Machine.assignT.req_1 C.RangeLIS.Machine.queryT.req_1)

/-- `v` is the code of the state `W`. All numbers in it fit in a word. -/
def StateR (σ : Setting) (W : Worst.State corridor) (v : V) : Prop := (C.RangeLIS.Machine.WState.ty σ stateK).R 0 (WState.of W) v

/-- `v` is the code of the array `a`; of the array and the period, or `none` for the period `⌊√n⌋ + 1`. -/
def ArrR (σ : Setting) (a : _root_.RangeLIS.Arr) (v : V) : Prop := (Ty.list (Ty.opt (Ty.int σ))).R 0 a v

/-- **The conditions of the three operations**: a list of numbers that must fit in a word, and of costs that must be at most `lim`. -/
def BuildSafe (σ : Setting) (o : Option ℕ) (a : _root_.RangeLIS.Arr) : Prop := C.RangeLIS.Machine.buildT.Safe σ o a
def AssignSafe (σ : Setting) (W : Worst.State corridor) (x : ℕ) (v : Option ℤ) : Prop := C.RangeLIS.Machine.assignT.Safe σ (WState.of W) x v
def QuerySafe (σ : Setting) (W : Worst.State corridor) (l r : ℕ) : Prop := C.RangeLIS.Machine.queryT.Safe σ (WState.of W) l r

variable {α β : Type}

/-- From a certificate to a run of the machine. -/
theorem Cert.run {σ : Setting} {K k : ℕ} {u c : V} {e : Steps α} {A : Ty α} [Flat A] (h : Cert σ e.cost K u e c (Ty.steps A) k) (le : e.cost ≤ σ.lim) :
    ∃ v, A.R 0 e.val v ∧ Ev σ c u (V.pair v (V.int e.cost)) (σ.W * (k + K * e.cost)) := by
  obtain ⟨_, ⟨v, rfl, hv⟩, ev⟩ := h le le_rfl
  exact ⟨v, Flat.flat hv, ev⟩

/-- A part of the input. -/
theorem Cert.input {σ : Setting} {n K : ℕ} {u : V} {x : α} {A : Ty α} [Free A] [Flat A] (p : List Bool) (hp : V.has p u = true) (h : A.R 0 x (V.at p u)) :
    Cert σ n K u x (RangeLIS.Machine.path p) A (3 * p.length + 3) :=
  Cert.of_free fun _ => ⟨_, Flat.flat h, (Ev.path p u hp).mono (tm0 σ.one (Nat.add_le_add_left (by decide) _))⟩

theorem build_machine : ∃ (p : V) (k K Q : ℕ), ∀ (σ : Setting), σ.W = σ.L → σ.Slow 1 → σ.Room Q →
    ∀ (o : Option ℕ) (a : _root_.RangeLIS.Arr) (uo ua : V), (Ty.opt (Ty.nat σ)).R 0 o uo → ArrR σ a ua → BuildSafe σ o a →
      let r := Worst.build corridor (perOf o) (Worst.phiS 149) a
      r.cost ≤ σ.lim → ∃ v, StateR σ r.val v ∧ Ev σ p (pair uo ua) (pair v (int r.cost)) (σ.L * (k + K * r.cost)) := by
  refine ⟨seq (both (path [false]) (path [true])) (C.RangeLIS.Machine.buildT.code (lK := stateK)), 6 + 6 + 3 + C.RangeLIS.Machine.buildT.k + 2,
    C.RangeLIS.Machine.buildT.req (lK := stateK), C.RangeLIS.Machine.buildT.room (lK := stateK), ?_⟩
  intro σ whole slow room o a uo ua ho ha safe r le 
  have h := C.RangeLIS.Machine.buildT.cert whole slow o a (lK := stateK) room (n := (buildT o a).cost)
    (Cert.input (u := pair uo ua) [false] rfl ho) (Cert.input [true] rfl ha) le_rfl (le_max_left _ _) safe
  rw [← whole]
  exact h.run le

theorem assign_machine : ∃ (p : V) (k K Q : ℕ), ∀ (σ : Setting), σ.W = σ.L → σ.Slow 1 → σ.Room Q →
    ∀ (W : Worst.State corridor) (x : ℕ) (v : Option ℤ) (w uv : V), StateR σ W w → σ.fits x → (Ty.opt (Ty.int σ)).R 0 v uv → AssignSafe σ W x v →
      let r := Worst.assign corridor W x v
      r.cost ≤ σ.lim → ∃ w', StateR σ r.val w' ∧ Ev σ p (pair w (pair (int x) uv)) (pair w' (int r.cost)) (σ.L * (k + K * r.cost)) := by
  refine ⟨seq (both (path [false]) (both (path [true, false]) (path [true, true]))) (C.RangeLIS.Machine.assignT.code (lK := stateK)),
    6 + (9 + 9 + 3) + 3 + C.RangeLIS.Machine.assignT.k + 2, C.RangeLIS.Machine.assignT.req (lK := stateK), C.RangeLIS.Machine.assignT.room (lK := stateK), ?_⟩
  intro σ whole slow room W x v w uv hw hx hv safe r le 
  have h := C.RangeLIS.Machine.assignT.cert whole slow (WState.of W) x v (lK := stateK) room (n := (assignT (WState.of W) x v).cost)
    (Cert.input (u := pair w (pair (int x) uv)) [false] rfl hw) (Cert.input [true, false] rfl ⟨rfl, hx⟩) (Cert.input [true, true] rfl hv)
    le_rfl ((le_max_left _ _).trans (le_max_right _ _)) safe
  have e : r = ⟨(assignT (WState.of W) x v).val.to, (assignT (WState.of W) x v).cost⟩ := assign_eq (WState.of W) x v
  rw [e] at le ⊢
  rw [← whole]
  exact h.run le

theorem query_machine : ∃ (p : V) (k K : ℕ), ∀ (σ : Setting), σ.W = σ.L → σ.Slow 1 →
    ∀ (W : Worst.State corridor) (l r : ℕ) (w : V), StateR σ W w → σ.fits l → σ.fits r → QuerySafe σ W l r →
      let q := Worst.query corridor W l r
      q.cost ≤ σ.lim → Ev σ p (pair w (pair (int l) (int r))) (pair (int q.val) (int q.cost)) (σ.L * (k + K * q.cost)) := by
  refine ⟨seq (both (path [false]) (both (path [true, false]) (path [true, true]))) C.RangeLIS.Machine.queryT.code,
    6 + (9 + 9 + 3) + 3 + C.RangeLIS.Machine.queryT.k + 2, C.RangeLIS.Machine.queryT.req, ?_⟩
  intro σ whole slow W l r w hw hl hr safe q le 
  have h := C.RangeLIS.Machine.queryT.cert slow (WState.of W) l r (lK := stateK) (n := (queryT (WState.of W) l r).cost)
    (Cert.input (u := pair w (pair (int l) (int r))) [false] rfl hw) (Cert.input [true, false] rfl ⟨rfl, hl⟩) (Cert.input [true, true] rfl ⟨rfl, hr⟩)
    le_rfl ((le_max_right _ _).trans (le_max_right _ _)) safe
  rw [← whole]
  obtain ⟨_, ⟨rfl, _⟩, ev⟩ := h.run le
  exact ev

/-- **The hypotheses about the setting are satisfied** by every machine of `Statement.lean` whose words are long enough, for every bound `lim ≤ 2 ^ (L / 2)` for the
number of steps of one operation. -/
theorem setting_exists (Q : ℕ) : ∃ L₀ : ℕ, ∀ (M : Final.Machine), L₀ ≤ M.L → ∀ lim : ℕ, 1 ≤ lim → lim ≤ 2 ^ (M.L / 2) →
    ∃ σ : Setting, Sim.Matches σ M ∧ σ.W = σ.L ∧ σ.lim = lim ∧ σ.Slow 1 ∧ σ.Room Q := by
  refine ⟨8 * (Q + 1) + 1024, fun M hM lim h1 h2 => Sim.exists_matches M (by omega) lim 1 Q h1 h2 (by omega) ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = M.L / 8 := ⟨_, rfl⟩
  have h3 : m < 2 ^ m := Nat.lt_two_pow_self
  calc (Q + 1) * M.L ≤ 2 ^ m * 2 ^ (m + 3) := Nat.mul_le_mul (by omega) (by rw [pow_add]; omega)
    _ = 2 ^ (2 * m + 3) := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ (M.L / 2 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

end RangeLIS.Machine
