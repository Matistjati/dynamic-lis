import RangeLIS.Machine.BelowRoomHead
import RangeLIS.Machine.BelowRoomRun

/-!
# The first program: time, result and memory

`initV K e a c`: reads the array and the bits (`BelowRoomHead.lean`), then builds the state with the program `startG` (`BelowTop.lean`). `init_ev`: its result, right for the setting `σ` without a tape, and its time. `init_run`: the same on
the heap machine that has the bits on its tape, with the memory: input, program, and three pairs for each step. This is enough here, since preprocessing is allowed `n` steps up to logarithms.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Frame.Frame.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Frame.Frame.R

namespace RangeLIS.Machine.BelowRoom

open V Space Sim CubeRoom
open RangeLIS.BelowHalf (Phase File assignS buildS fileRun filePhases)
open RangeLIS.BelowHalf.Frame (rangeLisS)
open RangeLIS.BelowHalf.Frame.Layers (GFrame startG headG headG_spec)
open RangeLIS.BelowHalf.Odds (numBits wordBits size_eq)
open Final (Heap Within listOf cell)
open Final.Word

variable {σ : Setting} {h : Heap} {K e a c B L : ℕ} {bits : List Bool} {A : List ℤ}

noncomputable def headC (a c : ℕ) : V := seq (both (quote (int a)) (both (quote (int c)) (both (quote (int 0)) (path [false])))) C.RangeLIS.BelowHalf.Frame.Layers.headG.code
noncomputable def startC (K e a c : ℕ) : V := seq (lits K e a c (both (path [false, false]) (path [false, true]))) C.RangeLIS.BelowHalf.Frame.Layers.startG.code
/-- **The first program.** -/
noncomputable def initV (K e a c : ℕ) : V := seq (headC a c) (seq (startC K e a c) (path [false]))

/-- The steps of the machine for preprocessing. -/
noncomputable def initT (σ : Setting) (n₁ n₂ : ℕ) : ℕ := σ.L * (C.RangeLIS.BelowHalf.Frame.Layers.headG.k + 100 + C.RangeLIS.BelowHalf.Frame.Layers.headG.req * n₁) +
  σ.L * (C.RangeLIS.BelowHalf.Frame.Layers.startG.k + 100 + C.RangeLIS.BelowHalf.Frame.Layers.startG.req * n₂) + 20

/-- **What is left to prove about sizes**, for preprocessing; and the numbers that must be countable. -/
structure StartFit (σ : Setting) (K e a c : ℕ) (bits : List Bool) (A : List ℤ) : Prop where
  long : numBits a c A.length ≤ bits.length
  count : 3 * numBits a c A.length + 64 * A.length + 200 ≤ σ.lim
  safe : C.RangeLIS.BelowHalf.Frame.Layers.startG.Safe σ K e a c (bits.take (numBits a c A.length)) A
  cost : (startG K e a c (bits.take (numBits a c A.length)) A).cost ≤ σ.lim

theorem input_code : ∀ A : List ℤ, (∀ y ∈ A, σ.fits y) → (Ty.list (Ty.opt (Ty.int σ))).R 0 (A.map some) (listOf ((A.map some).map cell)).val
  | [], _ => rfl
  | y :: A, h => ⟨_, _, rfl, ⟨_, rfl, rfl, h y List.mem_cons_self⟩, input_code A fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem list_change {τ : Setting} : ∀ (l : List ℤ) {v : V}, (∀ y ∈ l, σ.fits y) → (Ty.list (Ty.int τ)).R 0 l v → (Ty.list (Ty.int σ)).R 0 l v
  | [], _, _, r => r
  | y :: l, _, h, ⟨u, v, e, r1, r2⟩ => ⟨u, v, e, ⟨r1.1, h y List.mem_cons_self⟩, list_change l (fun y hy => h y (List.mem_cons_of_mem _ hy)) r2⟩

/-- The steps for the head. -/
noncomputable def headN (a c : ℕ) (A : List ℤ) : ℕ := 2 * A.length + numBits a c A.length + (SqrtIndel.digitsS (64 * A.length + 127)).cost + 4

theorem headN_le {a c : ℕ} {A : List ℤ} : headN a c A ≤ 2 * numBits a c A.length + 2 * A.length + 5 := by
  unfold headN
  rw [(SqrtIndel.digitsS_spec _).2, size_eq]
  have w1 : 1 ≤ 8 * ((2 * a + c + 12) * wordBits A.length) := by
    have : 1 ≤ wordBits A.length := by rw [← size_eq]; exact Nat.size_pos.2 (by omega)
    have := Nat.mul_pos (show 0 < 2 * a + c + 12 by omega) this
    omega
  have : wordBits A.length ≤ numBits a c A.length := Nat.le_mul_of_pos_left _ w1
  omega

theorem init_ev (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room (opQ K e a c + C.RangeLIS.BelowHalf.Frame.Layers.startG.room)) (none : ∀ i, σ.tape i = none)
    (hA : ∀ y ∈ A, σ.fits y) (fit : StartFit σ K e a c bits A) : ∃ w, (Below.stateT σ).R 0 (startG K e a c (bits.take (numBits a c A.length)) A).val w ∧
      Ev (withTape σ bits) (initV K e a c) (pair (listOf ((A.map some).map cell)).val (int B)) w (initT σ (headN a c A) (startG K e a c (bits.take (numBits a c A.length)) A).cost) := by
  obtain ⟨long, count, safe, cost⟩ := fit
  let σ' := withTape σ bits
  have room' : σ'.Room (opQ K e a c + C.RangeLIS.BelowHalf.Frame.Layers.startG.room) := ⟨room.le, room.word⟩
  unfold opQ at room room'
  -- the head, with the tape
  obtain ⟨s1, s2⟩ := headG_spec a c ⟨bits⟩ A long
  have tape : Cert σ' (headG a c ⟨bits⟩ (A.map some)).cost C.RangeLIS.BelowHalf.Frame.Layers.headG.req (pair (listOf ((A.map some).map cell)).val (int B)) (⟨bits⟩ : BelowHalf.Frame.Layers.Tape) (quote (int 0)) (Below.Tape.ty σ') 1 :=
    Cert.of_free fun _ => ⟨_, ⟨rfl, fun i hi => by change ((bits[i]?).map _) = _; rw [List.getElem?_eq_getElem hi]; rfl⟩, (Ev.quote _ _).mono (tm0 σ'.one le_rfl)⟩
  have hn := headN_le (a := a) (c := c) (A := A)
  have cost1 : (headG a c ⟨bits⟩ (A.map some)).cost = headN a c A := s2
  have crt := C.RangeLIS.BelowHalf.Frame.Layers.headG.cert (σ := σ') a c ⟨bits⟩ (A.map some) (Below.lit room' a (by omega)) (Below.lit room' c (by omega)) tape (Below.input [false] rfl (input_code (σ := σ') A hA)) le_rfl
    (head_safe (σ := σ') long (by change _ ≤ σ.lim; omega))
  obtain ⟨_, ⟨vb, vl, rfl, r1, r2⟩, ev1⟩ := Below.run_of (crt.mono (k' := C.RangeLIS.BelowHalf.Frame.Layers.headG.k + 100) (by simp only [List.length_cons, List.length_nil]; omega) le_rfl) (by change _ ≤ σ.lim; omega)
  rw [s1] at r1 r2
  have r2' := list_change (σ := σ) A hA r2
  -- the structure, without
  have crt2 := C.RangeLIS.BelowHalf.Frame.Layers.startG.cert whole slow K e a c (bits.take (numBits a c A.length)) A (room.mono (by omega)) (n := (startG K e a c (bits.take (numBits a c A.length)) A).cost)
    (ρ := pair (pair vb vl) (int (headG a c ⟨bits⟩ (A.map some)).cost)) (Below.lit room K (by omega)) (Below.lit room e (by omega)) (Below.lit room a (by omega)) (Below.lit room c (by omega))
    (Below.input [false, false] rfl r1) (Below.input [false, true] rfl r2') le_rfl safe
  obtain ⟨w, r3, ev2⟩ := Below.run_of (crt2.mono (k' := C.RangeLIS.BelowHalf.Frame.Layers.startG.k + 100) (by simp only [List.length_cons, List.length_nil]; omega) le_rfl) cost
  refine ⟨w, r3, (ev1.seq ((ev2.wider (withTape_wider bits none)).seq (Ev.path [false] _ rfl))).mono ?_⟩
  rw [cost1]
  change σ.W * _ + _ + 2 ≤ _
  rw [whole]
  unfold initT
  simp only [List.length_cons, List.length_nil]
  omega

theorem start_state : (startG K e a c bits A).val = stateAt K e a c bits A [] := by
  unfold startG BelowHalf.Frame.Layers.J
  simp only [BelowHalf.service, Steps.val_bind, Steps.val_pure, BelowHalf.size_keys]
  rfl

/-- **Preprocessing on the heap machine.** -/
theorem init_run (ag : Matches σ ⟨L, []⟩) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room (opQ K e a c + C.RangeLIS.BelowHalf.Frame.Layers.startG.room)) (hA : ∀ y ∈ A, σ.fits y) (fit : StartFit σ K e a c bits A)
    {p x : Final.Word} {N : ℕ} (rp : Rep h p (initV K e a c)) (rx : Rep h x (pair (listOf ((A.map some).map cell)).val (int B))) (hN : Within h [p, x] N) :
    let bits₀ := bits.take (numBits a c A.length); let t₀ := initT σ (headN a c A) (startG K e a c bits₀ A).cost
    ∃ h' d, Final.Runs ⟨L, bits.map Bool.toNat⟩ (N + 3 * t₀) t₀ h p x h' d ∧ Ext h h' ∧ (Sw σ (stateAt K e a c bits₀ A []) (N + 3 * t₀)).P h' d := by
  intro bits₀ t₀
  obtain ⟨w, r1, ev⟩ := init_ev (B := B) whole slow room (no_tape ag) hA fit
  rw [start_state] at r1
  obtain ⟨h', d, run, r2, ex, -⟩ := ev.heap (withTape_matches bits ag) rp rx
  obtain ⟨k1, k2⟩ := run.within hN
  refine ⟨h', d, k1, ex, ⟨w, r1, r2⟩, ?_⟩
  have r3 := Rch.of_within k2 (by simp) r2
  obtain ⟨vF, vG, rfl, i1, i2⟩ := r1
  obtain ⟨b, u, v, rfl, h1, j1, j2⟩ := r2
  obtain ⟨-, r4⟩ := Rch.parts h1 r3
  refine ⟨b, u, v, rfl, h1, ⟨_, Rch.tree j1⟩, ⟨vG, i2, j2⟩, (fr_of (A := .any) ⟨vG, i2, j2⟩ ?_).1⟩
  -- the parts of the word of the frame
  obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := id i2
  obtain ⟨b1, u1, w1, rfl, g1, -, j2⟩ := j2
  obtain ⟨s1, r4⟩ := Rch.parts g1 r4
  obtain ⟨b2, u2, w2, rfl, g2, -, j2⟩ := j2
  obtain ⟨s2, r4⟩ := Rch.parts g2 r4
  obtain ⟨b3, u3, w3, rfl, g3, -, j2⟩ := j2
  obtain ⟨s3, r4⟩ := Rch.parts g3 r4
  obtain ⟨b4, u4, w4, rfl, g4, -, j2⟩ := j2
  obtain ⟨s4, r4⟩ := Rch.parts g4 r4
  obtain ⟨b5, u5, w5, rfl, g5, -, j2⟩ := j2
  obtain ⟨s5, r4⟩ := Rch.parts g5 r4
  obtain ⟨b6, u6, w6, rfl, g6, -, j2⟩ := j2
  obtain ⟨s6, r4⟩ := Rch.parts g6 r4
  exact ⟨b1, _, _, rfl, g1, ⟨_, s1⟩, b2, _, _, rfl, g2, ⟨_, s2⟩, b3, _, _, rfl, g3, ⟨_, s3⟩, b4, _, _, rfl, g4, ⟨_, s4⟩, b5, _, _, rfl, g5, ⟨_, s5⟩, b6, _, _, rfl, g6, ⟨_, s6⟩, r4⟩

end RangeLIS.Machine.BelowRoom
