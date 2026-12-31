import RangeLIS.Machine.BelowTape
import RangeLIS.Machine.BelowSetting

/-!
# Start, assign and ask of the n^(4/9) structure, as programs of the machine

One theorem per operation of `RangeLIS.BelowHalf.Frame.rangeLisS K e a c` (the program of `RangeLIS.Headline.BelowHalf`): `start_machine`, `assign_machine`, `ask_machine`. Each says: for the
literals `K e a c` there are one program and constants `k`, `Kc`, `Q` such that for every setting with `W = L` (`L` the word length), `Slow 2` and `Room Q`, every tape, every array and every state, if `Safe`
holds and the operation makes `c` counted steps, `c ≤ lim`, the program returns the code of what the Lean program returns, and `c`, within `L (k + Kc c)` steps. The programs do not depend on
the array, its length, the tape or the setting. `StateR` says how a state is stored; it is the same relation in the three theorems, so the operations can follow each other.

* **An assignment keeps no old states**: the loop over its phases is the program of `HandPush.lean`, which has at most the state before, the present and the next one.
* **Stopped jobs are exact**: a phase, a query and the construction of an epoch are stopped if and only if the Lean program stops them, for every tape, and no bound for their cost is assumed. (`BelowStop.lean`.)
* `start_machine` reads the bits from the tape of the machine and computes how many it needs. It returns what `rangeLisS` returns for these bits.
* `Room Q` and `Slow 2` hold if `L` is a little more than the logarithm of `Q` and `lim`; so the constants of the programs are in the word size only with their logarithm.

NOT said here:
* that `Safe` holds (`safe_ok`, `BelowJoin.lean`). It is a list of "this number fits in a word", of `Tight σ`, of "this limit is at most `lim`", and for the start "the tape is long enough";
* anything about space: see `BelowRoom*.lean`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

namespace RangeLIS.Machine.Below

open V RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.BelowHalf.Frame.Layers

/-- How a state is stored: the file, and the frame with an epoch or without one. -/
abbrev stateT (σ : Setting) : Ty (File × GFrame) := (C.RangeLIS.BelowHalf.File.ty σ).prod (C.RangeLIS.BelowHalf.Frame.Frame.ty σ (GState.ty σ))

/-- `v` is the code of the state `s`. All numbers in it fit in a word. The functions in an epoch give right answers for numbers of at most half a word. -/
def StateR (σ : Setting) (s : File × GFrame) (v : V) : Prop := (stateT σ).R 0 s v

/-- **The conditions of the three operations.** -/
def StartSafe (σ : Setting) (K e a c : ℕ) (T : Tape) (A : List ℤ) : Prop := C.RangeLIS.BelowHalf.Frame.Layers.tapeG.Safe σ K e a c T A
def AssignSafe (σ : Setting) (K e a c : ℕ) (s : File × GFrame) (p : ℕ) (v : ℤ) : Prop := C.RangeLIS.BelowHalf.Frame.Layers.assignG.Safe σ K e a c s p v
def AskSafe (σ : Setting) (K e a c : ℕ) (s : File × GFrame) (l r : ℕ) : Prop := C.RangeLIS.BelowHalf.Frame.Layers.askG.Safe σ K e a c s l r

/-- A setting with room for `Q` has words for all numbers up to `Q`. -/
theorem fits_of_room {σ : Setting} {Q z : ℕ} (h : σ.Room Q) (hz : z ≤ Q) : σ.fits z = true := by
  refine σ.small _ ?_
  have h1 := h.le
  have h2 : (Q + 1) * 1 * 1 ≤ (Q + 1) * σ.L * σ.lim := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by have := σ.pos; omega)) σ.lim_pos
  simp only [Int.natAbs_natCast]
  omega

/-- A literal of the program. -/
theorem lit {σ : Setting} {n Kc : ℕ} {u : V} {Q : ℕ} (h : σ.Room Q) (z : ℕ) (hz : z ≤ Q) : Cert σ n Kc u z (quote (int z)) (Ty.nat σ) 1 :=
  Cert.of_free fun _ => ⟨_, ⟨rfl, fits_of_room h hz⟩, (Ev.quote _ _).mono (tm0 σ.one le_rfl)⟩

/-- The literals of the program, before the arguments `args`. -/
def withLits (K e a c : ℕ) (args code : V) : V := seq (both (quote (int K)) (both (quote (int e)) (both (quote (int a)) (both (quote (int c)) args)))) code

noncomputable def startProg (K e a c : ℕ) : V := withLits K e a c (both (quote (int 0)) (path [])) C.RangeLIS.BelowHalf.Frame.Layers.tapeG.code
noncomputable def assignProg (K e a c : ℕ) : V := withLits K e a c (both (path [false]) (both (path [true, false]) (path [true, true]))) C.RangeLIS.BelowHalf.Frame.Layers.assignG.code
noncomputable def askProg (K e a c : ℕ) : V := withLits K e a c (both (path [false]) (both (path [true, false]) (path [true, true]))) C.RangeLIS.BelowHalf.Frame.Layers.askG.code

/-- **Start**: the input is the array; the bits are on the tape. -/
theorem start_machine (K e a c : ℕ) : ∃ (p : V) (k Kc Q : ℕ), ∀ (σ : Setting), σ.W = σ.L → σ.Slow 2 → σ.Room Q →
    ∀ (bits : List Bool) (A : List ℤ) (ua : V), (∀ i (h : i < bits.length), σ.tape i = some (if bits[i] then 1 else 0)) → Odds.numBits a c A.length ≤ bits.length →
      (Ty.int σ).list.R 0 A ua → StartSafe σ K e a c ⟨bits⟩ A →
      let r := (rangeLisS K e a c).start (bits.take (Odds.numBits a c A.length)) A
      let steps := (tapeG K e a c ⟨bits⟩ A).cost
      steps ≤ σ.lim → ∃ v, StateR σ r.val v ∧ Ev σ p ua (pair v (int steps)) (σ.L * (k + Kc * steps)) := by
  refine ⟨startProg K e a c, 1 + (1 + (1 + (1 + (1 + (3 * ([] : List Bool).length + 3) + 3) + 3) + 3) + 3) + 3 + C.RangeLIS.BelowHalf.Frame.Layers.tapeG.k + 2, C.RangeLIS.BelowHalf.Frame.Layers.tapeG.req,
    max C.RangeLIS.BelowHalf.Frame.Layers.tapeG.room (K + e + a + c), ?_⟩
  intro σ whole slow room bits A ua tape long ha safe r steps le
  have t : Cert σ steps C.RangeLIS.BelowHalf.Frame.Layers.tapeG.req ua (⟨bits⟩ : Tape) (quote (int 0)) (Tape.ty σ) 1 :=
    Cert.of_free fun _ => ⟨_, ⟨rfl, tape⟩, (Ev.quote _ _).mono (tm0 σ.one le_rfl)⟩
  have h := C.RangeLIS.BelowHalf.Frame.Layers.tapeG.cert whole slow K e a c ⟨bits⟩ A (room.mono (le_max_left _ _)) (n := steps) (ρ := ua)
    (lit room K (by omega)) (lit room e (by omega)) (lit room a (by omega)) (lit room c (by omega)) t (input [] rfl ha) le_rfl safe
  obtain ⟨v, hv, ev⟩ := run_of h le
  rw [← whole]
  exact ⟨v, by rw [tapeG_val K e a c ⟨bits⟩ A long] at hv; exact hv, ev⟩

/-- **Assignment**: the input is the pair of the state and `(p, v)`. -/
theorem assign_machine (K e a c : ℕ) : ∃ (p : V) (k Kc Q : ℕ), ∀ (σ : Setting), σ.W = σ.L → σ.Slow 2 → σ.Room Q →
    ∀ (s : File × GFrame) (x : ℕ) (v : ℤ) (w : V), StateR σ s w → σ.fits x → σ.fits v → AssignSafe σ K e a c s x v →
      let r := (rangeLisS K e a c).assign s x v
      r.cost ≤ σ.lim → ∃ w', StateR σ r.val w' ∧ Ev σ p (pair w (pair (int x) (int v))) (pair w' (int r.cost)) (σ.L * (k + Kc * r.cost)) := by
  refine ⟨assignProg K e a c, 1 + (1 + (1 + (1 + (6 + (9 + 9 + 3) + 3) + 3) + 3) + 3) + 3 + C.RangeLIS.BelowHalf.Frame.Layers.assignG.k + 2,
    C.RangeLIS.BelowHalf.Frame.Layers.assignG.req, max C.RangeLIS.BelowHalf.Frame.Layers.assignG.room (K + e + a + c), ?_⟩
  intro σ whole slow room s x v w hs hx hv safe
  change (((rangeLisS K e a c).assign s x v : Steps (File × GFrame)).cost ≤ σ.lim) → ∃ w', StateR σ ((rangeLisS K e a c).assign s x v : Steps (File × GFrame)).val w' ∧
    Ev σ _ _ (pair w' (int ((rangeLisS K e a c).assign s x v : Steps (File × GFrame)).cost)) (σ.L * (_ + _ * ((rangeLisS K e a c).assign s x v : Steps (File × GFrame)).cost))
  rw [← assignG_eq]
  intro le
  have h := C.RangeLIS.BelowHalf.Frame.Layers.assignG.cert whole slow K e a c s x v (room.mono (le_max_left _ _))
    (n := (assignG K e a c s x v).cost) (ρ := pair w (pair (int x) (int v))) (lit room K (by omega)) (lit room e (by omega)) (lit room a (by omega)) (lit room c (by omega))
    (input [false] rfl hs) (input [true, false] rfl ⟨rfl, hx⟩) (input [true, true] rfl ⟨rfl, hv⟩) le_rfl safe
  rw [← whole]
  exact run_of h le

/-- **Query**: the input is the pair of the state and `(l, r)`. -/
theorem ask_machine (K e a c : ℕ) : ∃ (p : V) (k Kc Q : ℕ), ∀ (σ : Setting), σ.W = σ.L → σ.Slow 2 → σ.Room Q →
    ∀ (s : File × GFrame) (l r : ℕ) (w : V), StateR σ s w → σ.fits l → σ.fits r → AskSafe σ K e a c s l r →
      let q := (rangeLisS K e a c).ask s l r
      q.cost ≤ σ.lim → Ev σ p (pair w (pair (int l) (int r))) (pair (int q.val) (int q.cost)) (σ.L * (k + Kc * q.cost)) := by
  refine ⟨askProg K e a c, 1 + (1 + (1 + (1 + (6 + (9 + 9 + 3) + 3) + 3) + 3) + 3) + 3 + C.RangeLIS.BelowHalf.Frame.Layers.askG.k + 2,
    C.RangeLIS.BelowHalf.Frame.Layers.askG.req, max C.RangeLIS.BelowHalf.Frame.Layers.askG.room (K + e + a + c), ?_⟩
  intro σ whole slow room s l r w hs hl hr safe
  change (((rangeLisS K e a c).ask s l r : Steps ℕ).cost ≤ σ.lim) → Ev σ _ _ (pair (int ((rangeLisS K e a c).ask s l r : Steps ℕ).val) (int ((rangeLisS K e a c).ask s l r : Steps ℕ).cost))
    (σ.L * (_ + _ * ((rangeLisS K e a c).ask s l r : Steps ℕ).cost))
  rw [← askG_eq]
  intro le
  have h := C.RangeLIS.BelowHalf.Frame.Layers.askG.cert whole slow K e a c s l r (room.mono (le_max_left _ _))
    (n := (askG K e a c s l r).cost) (ρ := pair w (pair (int l) (int r))) (lit room K (by omega)) (lit room e (by omega)) (lit room a (by omega)) (lit room c (by omega))
    (input [false] rfl hs) (input [true, false] rfl ⟨rfl, hl⟩) (input [true, true] rfl ⟨rfl, hr⟩) le_rfl safe
  rw [← whole]
  obtain ⟨_, ⟨rfl, _⟩, ev⟩ := run_of h le
  exact ev

end RangeLIS.Machine.Below
