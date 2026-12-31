import RangeLIS.Machine.BelowRoomAssign

/-!
# The program for one operation: time, result and memory

`progV K e a c`, on `(state, operation)` as in `Statement.lean`: an assignment returns `(new state, 0)`, a query `(state, answer)`, and the state is the same word. `assign_ev`, `ask_ev`: result and time (`opT`), from the
certificates. `Ws`: what is known of the word of a state. **`assign_step`**, **`ask_step`**: a run on the heap machine, with all that is in use at any moment, and what is known of the new state.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.BelowRoom

open V Space Sim CubeRoom
open RangeLIS.BelowHalf (Phase File assignS)
open RangeLIS.BelowHalf.Frame (Ledger)
open RangeLIS.BelowHalf.Frame.Layers (GFrame hPush assignG askG)
open Final (Heap Within)
open Final.Word

variable {M : Final.Machine} {σ : Setting} {h : Heap} {S S₀ M₁ SZ : ℕ} {F : File × GFrame} {m : Ledger} {K e a c : ℕ} {vF vG : V}

/-! ### The program -/

/-- The numbers that the program knows, before its arguments. -/
def lits (K e a c : ℕ) (args : V) : V := both (quote (int K)) (both (quote (int e)) (both (quote (int a)) (both (quote (int c)) args)))

noncomputable def assignC (K e a c : ℕ) : V := seq (seq (lits K e a c (both (path [false]) (both (path [true, true, false]) (path [true, true, true, false])))) C.RangeLIS.BelowHalf.Frame.Layers.assignG.code)
  (both (path [false]) (quote (int 0)))
noncomputable def askC (K e a c : ℕ) : V := seq (seq (lits K e a c (both (path [false]) (both (path [true, true, false]) (path [true, true, true])))) C.RangeLIS.BelowHalf.Frame.Layers.askG.code) (path [false])
/-- **The program for an operation.** -/
noncomputable def progV (K e a c : ℕ) : V := seq (both (path [true, false]) ident) (branch (both (path [false]) (askC K e a c)) (assignC K e a c))

/-- The steps of the machine for an operation of `n` counted steps. -/
noncomputable def opT (σ : Setting) (n : ℕ) : ℕ := σ.L * (C.RangeLIS.BelowHalf.Frame.Layers.assignG.k + C.RangeLIS.BelowHalf.Frame.Layers.askG.k + 200 +
  (C.RangeLIS.BelowHalf.Frame.Layers.assignG.req + C.RangeLIS.BelowHalf.Frame.Layers.askG.req) * n)
/-- What the setting must have room for. -/
noncomputable def opQ (K e a c : ℕ) : ℕ := C.RangeLIS.BelowHalf.Frame.Layers.assignG.room + C.RangeLIS.BelowHalf.Frame.Layers.askG.room + C.RangeLIS.BelowHalf.Frame.Layers.hPush.room + (K + e + a + c)

def assignOp (x : ℕ) (v : ℤ) : V := pair (int 0) (pair (int x) (pair (int v) (int 0)))
def askOp (l r : ℕ) : V := pair (int 1) (pair (int l) (int r))

theorem time_le {k₁ k₂ q₁ q₂ i j n : ℕ} (hk : k₁ + j ≤ k₂) (hq : q₁ ≤ q₂) (hi : i ≤ j) : σ.L * (k₁ + q₁ * n) + i ≤ σ.L * (k₂ + q₂ * n) := by
  have hL : 1 ≤ σ.L := (by norm_num : 1 ≤ 1024).trans σ.pos
  have h1 : i ≤ σ.L * j := hi.trans (Nat.le_mul_of_pos_left _ hL)
  have h2 : σ.L * (k₁ + j + q₂ * n) ≤ σ.L * (k₂ + q₂ * n) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hk _)
  have h3 : σ.L * (k₁ + q₁ * n) ≤ σ.L * (k₁ + q₂ * n) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hq) _)
  have h4 : σ.L * (k₁ + j + q₂ * n) = σ.L * (k₁ + q₂ * n) + σ.L * j := by ring
  omega

theorem assign_ev (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room (opQ K e a c)) {x : ℕ} {v : ℤ} {w : V} (hs : (Below.stateT σ).R 0 F w) (hx : σ.fits x) (hv : σ.fits v)
    (safe : Below.AssignSafe σ K e a c F x v) (le : (assignG K e a c F x v).cost ≤ σ.lim) :
    ∃ w', (Below.stateT σ).R 0 (assignG K e a c F x v).val w' ∧ Ev σ (progV K e a c) (pair w (assignOp x v)) (pair w' (int 0)) (opT σ (assignG K e a c F x v).cost) := by
  unfold opQ at room
  have crt := C.RangeLIS.BelowHalf.Frame.Layers.assignG.cert whole slow K e a c F x v (room.mono (by omega)) (n := (assignG K e a c F x v).cost) (ρ := pair w (assignOp x v)) (Below.lit room K (by omega)) (Below.lit room e (by omega))
    (Below.lit room a (by omega)) (Below.lit room c (by omega)) (Below.input [false] rfl hs) (Below.input [true, true, false] rfl ⟨rfl, hx⟩) (Below.input [true, true, true, false] rfl ⟨rfl, hv⟩) le_rfl safe
  obtain ⟨w', h1, ev⟩ := Below.run_of (crt.mono (k' := C.RangeLIS.BelowHalf.Frame.Layers.assignG.k + 100) (by simp only [List.length_cons, List.length_nil]; omega) le_rfl) le
  refine ⟨w', h1, ((((Ev.path [true, false] _ rfl).both Ev.ident).seq (Ev.branch_false (ev.seq ((Ev.path [false] _ rfl).both (Ev.quote _ _)))))).mono ?_⟩
  rw [whole]
  have t := time_le (σ := σ) (i := 40) (j := 40) (n := (assignG K e a c F x v).cost) (k₁ := C.RangeLIS.BelowHalf.Frame.Layers.assignG.k + 100) (q₁ := C.RangeLIS.BelowHalf.Frame.Layers.assignG.req)
    (k₂ := C.RangeLIS.BelowHalf.Frame.Layers.assignG.k + C.RangeLIS.BelowHalf.Frame.Layers.askG.k + 200) (by omega) (Nat.le_add_right _ C.RangeLIS.BelowHalf.Frame.Layers.askG.req) le_rfl
  unfold opT
  simp only [List.length_cons, List.length_nil]
  omega

theorem ask_ev (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room (opQ K e a c)) {l r : ℕ} {w : V} (hs : (Below.stateT σ).R 0 F w) (hl : σ.fits l) (hr : σ.fits r)
    (safe : Below.AskSafe σ K e a c F l r) (le : (askG K e a c F l r).cost ≤ σ.lim) :
    Ev σ (askC K e a c) (pair w (askOp l r)) (int (askG K e a c F l r).val) (opT σ (askG K e a c F l r).cost) ∧
    Ev σ (progV K e a c) (pair w (askOp l r)) (pair w (int (askG K e a c F l r).val)) (opT σ (askG K e a c F l r).cost) := by
  unfold opQ at room
  have crt := C.RangeLIS.BelowHalf.Frame.Layers.askG.cert whole slow K e a c F l r (room.mono (by omega)) (n := (askG K e a c F l r).cost) (ρ := pair w (askOp l r)) (Below.lit room K (by omega)) (Below.lit room e (by omega))
    (Below.lit room a (by omega)) (Below.lit room c (by omega)) (Below.input [false] rfl hs) (Below.input [true, true, false] rfl ⟨rfl, hl⟩) (Below.input [true, true, true] rfl ⟨rfl, hr⟩) le_rfl safe
  obtain ⟨_, ⟨rfl, -⟩, ev⟩ := Below.run_of (crt.mono (k' := C.RangeLIS.BelowHalf.Frame.Layers.askG.k + 100) (by simp only [List.length_cons, List.length_nil]; omega) le_rfl) le
  have ev1 := ev.seq (Ev.path [false] _ rfl)
  have t := time_le (σ := σ) (i := 40) (j := 40) (n := (askG K e a c F l r).cost) (k₁ := C.RangeLIS.BelowHalf.Frame.Layers.askG.k + 100) (q₁ := C.RangeLIS.BelowHalf.Frame.Layers.askG.req)
    (k₂ := C.RangeLIS.BelowHalf.Frame.Layers.assignG.k + C.RangeLIS.BelowHalf.Frame.Layers.askG.k + 200) (by omega) (Nat.le_add_left _ C.RangeLIS.BelowHalf.Frame.Layers.assignG.req) le_rfl
  rw [whole] at ev1
  refine ⟨ev1.mono ?_, (((Ev.path [true, false] _ rfl).both Ev.ident).seq (Ev.branch_true (u := int 1) (by decide) ((Ev.path [false] _ rfl).both ev1))).mono ?_⟩ <;>
  · unfold opT
    simp only [List.length_cons, List.length_nil]
    omega

/-! ### Memory -/

/-- The word of a state: its tree, and the frame. -/
def Ws (σ : Setting) (vF vG : V) (SZ : ℕ) (F : GFrame) (S : ℕ) : Pr := And (.tree (pair vF vG) SZ) (.pair .any (Fr σ F S))

theorem assignC_space (ag : Matches σ M) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room (opQ K e a c)) {x : ℕ} {v : ℤ}
    (hF : (C.RangeLIS.BelowHalf.File.ty σ).R 0 F.1 vF) (hx : σ.fits x) (hv : σ.fits v) (safe : Below.AssignSafe σ K e a c F x v) (le : (assignG K e a c F x v).cost ≤ σ.lim)
    (hS : mirS F.2 ≤ S₀) (start : m.now ≤ M₁) (small : let zs := (assignS F.1 x v).val.2; ∀ k < zs.length, (st zs F.2 m k).2.now + costAt zs F.2 m k ≤ M₁) : let zs := (assignS F.1 x v).val.2
    HS M (progV K e a c) (.pair (Ws σ vF vG SZ F.2 (cap σ S₀ zs F.2 m 0)) (.pair (.num 0) (.pair (.num x) (.pair (.num v) (.num 0)))))
      (.pair (.pair .any (Fr σ (assignG K e a c F x v).val.2 (cap σ S₀ zs F.2 m zs.length))) (.num 0)) (assignE σ F.2 S₀ M₁ (SZ + 6) (assignS F.1 x v).cost + 1000) := by
  intro zs
  unfold opQ at room
  have main := assignG_space (vG := vG) (Sy := SZ + 6) ag whole slow (room.mono (by omega)) hF hx hv safe le hS start small
  have args : HS M (lits K e a c (both (path [false]) (both (path [true, true, false]) (path [true, true, true, false]))))
      (.pair (Ws σ vF vG SZ F.2 (cap σ S₀ zs F.2 m 0)) (.pair (.num 0) (.pair (.num x) (.pair (.num v) (.num 0)))))
      (.pair (.num K) (.pair (.num e) (.pair (.num a) (.pair (.num c) (.pair (Ws σ vF vG SZ F.2 (cap σ S₀ zs F.2 m 0)) (.pair (.num x) (.num v))))))) 200 :=
    (HS.const.both (HS.const.both (HS.const.both (HS.const.both (HS.path_fst.both ((HS.path_true (HS.path_true HS.path_fst)).both (HS.path_true (HS.path_true (HS.path_true HS.path_fst))))))))).le (by omega)
  have toArg : ∀ h w, (Pr.pair (.num K) (.pair (.num e) (.pair (.num a) (.pair (.num c) (.pair (Ws σ vF vG SZ F.2 (cap σ S₀ zs F.2 m 0)) (.pair (.num x) (.num v))))))).P h w →
      (argP σ (argV K e a c vF vG x v) (SZ + 6) F.2 (cap σ S₀ zs F.2 m 0)).P h w := by
    rintro h w ⟨a1, u1, w1, rfl, k1, i1, a2, u2, w2, rfl, k2, i2, a3, u3, w3, rfl, k3, i3, a4, u4, w4, rfl, k4, i4, a5, u5, w5, rfl, k5, ⟨i5, i5'⟩, i6⟩
    have j6 := join (pair_mono (fun _ _ => of_num) (fun _ _ => of_num) i6)
    have j5 := join ⟨a5, u5, _, rfl, k5, i5, j6⟩
    have j4 := join ⟨a4, u4, _, rfl, k4, of_num i4, j5⟩
    have j3 := join ⟨a3, u3, _, rfl, k3, of_num i3, j4⟩
    have j2 := join ⟨a2, u2, _, rfl, k2, of_num i2, j3⟩
    have j1 := join ⟨a1, u1, _, rfl, k1, of_num i1, j2⟩
    exact ⟨⟨j1.1, j1.2.le (by omega)⟩, a1, u1, _, rfl, k1, to_any i1, a2, u2, _, rfl, k2, to_any i2, a3, u3, _, rfl, k3, to_any i3, a4, u4, _, rfl, k4, to_any i4, a5, u5, _, rfl, k5, i5', to_any i6⟩
  have body : HS M (assignC K e a c) (.pair (Ws σ vF vG SZ F.2 (cap σ S₀ zs F.2 m 0)) (.pair (.num 0) (.pair (.num x) (.pair (.num v) (.num 0)))))
      (.pair (.pair .any (Fr σ (assignG K e a c F x v).val.2 (cap σ S₀ zs F.2 m zs.length))) (.num 0)) (assignE σ F.2 S₀ M₁ (SZ + 6) (assignS F.1 x v).cost + 300) :=
    (((args.weaken (fun _ _ => id) toArg le_rfl).seq main).seq (HS.path_fst.both HS.const)).le (by omega)
  exact ((((HS.path_true HS.path_fst).both HS.ident).seq (HS.branch_zero body))).le (by omega)

theorem askC_space (ag : Matches σ M) {l r : ℕ} {z : ℤ} {t : ℕ} (ev : Ev σ (askC K e a c) (pair (pair vF vG) (askOp l r)) (int z) t) :
    HS M (progV K e a c) (.pair (Ws σ vF vG SZ F.2 S) (.pair (.num 1) (.pair (.num l) (.num r)))) (.pair (Ws σ vF vG SZ F.2 S) (.num z)) (3 * t + 200) := by
  have body : HS M (askC K e a c) (.pair (Ws σ vF vG SZ F.2 S) (.pair (.num 1) (.pair (.num l) (.num r)))) (.num z) (3 * t) := by
    refine (HS.ev (S := SZ + 3) ag ev).weaken ?_ (fun _ _ i => i.1) le_rfl
    rintro h w ⟨a1, u1, w1, rfl, k1, ⟨i1, -⟩, a2, u2, w2, rfl, k2, i2, i3⟩
    have j3 := join (pair_mono (fun _ _ => of_num) (fun _ _ => of_num) i3)
    have j2 := join ⟨a2, u2, _, rfl, k2, of_num i2, j3⟩
    have j1 := join ⟨a1, u1, _, rfl, k1, i1, j2⟩
    exact ⟨j1.1, j1.2.le (by omega)⟩
  exact ((((HS.path_true HS.path_fst).both HS.ident).seq (HS.branch_ne (by decide) (HS.path_fst.both body)))).le (by omega)

end RangeLIS.Machine.BelowRoom
