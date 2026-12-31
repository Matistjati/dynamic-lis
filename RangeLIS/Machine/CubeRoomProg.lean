import RangeLIS.Machine.CubeRoomStep

/-!
# The whole program of an assignment, and what the certificates say

`prog_code`: `stepS_code` for the program `progV`: its environment is `((T, (R, state)), operation)`, and it makes the arguments of `stepS` itself. `step_ev`, `start_ev`: the certificates of `CubeMachine.lean` for
the two programs. `small_ring`, `write_ring`: the certificates of the array rules for the ring: what is read is one pair.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.CubeRoom

open V State Space Steps
open C.DynLIS.CubeOuter
open DynLIS.CubeOuter (side)
open DirectLIS (repetitions)

variable {σ : Setting} {M : Final.Machine} {t : ℕ} {Ss Sg Sa Sr X Y Z T R N q age x : ℕ} {v z : ℤ} {J P : Pr} {vr vr' : V}

/-- What the two records of programs reach that an assignment makes for itself. -/
noncomputable def recS (t : ℕ) : ℕ := (C.DynLIS.CubeOuter.cubeSlow.code (lK := clK)).pairs + 2 + 3 * t
noncomputable def tabS (t : ℕ) : ℕ := tableC.pairs + 3 * t

section
attribute [local irreducible] C.DynLIS.CubeOuter.cubeSlow.code tableC Space.stepS.code

/-- The data, and the operation. -/
def dataN (T R : ℕ) (St : Pr) : Pr := .pair (.num T) (.pair (.num R) St)
def opP (x : ℕ) (v : ℤ) : Pr := .pair .any (.pair (.num x) (.pair (.num v) .any))

theorem prog_code (h : ∀ RO Rω, RO = recS t → Rω = tabS t → HT M t (Space.stepS.code (lK := dlK)) (argS (T ^ 2) RO Rω J (pair (int x) (int v))) (.pair (.pair P .any) .any)) :
    HT M t progV (.pair (dataN T R J) (opP x v)) (.pair (.pair .any (.pair .any P)) .any) := by
  unfold progV stepCode
  refine HT.seq (HT.bind (HT.seq (Q := argS (T ^ 2) (recS t) (tabS t) J (pair (int x) (int v))) ?_ (h _ _ rfl rfl))
    (HT.both (B := .any) (HT.both (HT.both HT.any (HT.both HT.any ?_)) HT.any) HT.any)) HT.fst
  · have sq : HT M t (Rule.bin 5 (path [false, false]) (path [false, false])) (.pair (dataN T R J) (opP x v)) (.num ((T ^ 2 : ℕ) : ℤ)) := by
      refine HT.bin (o := 5) (p := T) (q := T) (by omega) ?_ ?_ ?_
      · change some ((T : ℤ) * T) = _
        rw [sq]; push_cast; rfl
      all_goals unfold dataN; go
    refine HT.both sq (HT.both (num_reach (m := R) (by unfold dataN; go)) (HT.both (HT.up (HT.on (HT.pr (num_reach (m := T) (by unfold dataN; go)) (HT.pr (num_reach sq)
      (num_reach (m := R) (by unfold dataN; go))))) (by unfold recS; omega)) (HT.both (HT.up (HT.on (num_reach (m := T) (by unfold dataN; go))) (by unfold tabS; omega)) (HT.both ?_ ?_))))
    · unfold dataN; go
    · refine (HT.both (A := .num x) (B := .num v) ?_ ?_).weaken (fun _ _ => id) fun _ _ i => join (pair_mono (fun _ _ => of_num) (fun _ _ => of_num) i)
      all_goals unfold opP; go
  · go

end

/-! ### Certificates -/

/-- The steps of the machine for `c` counted steps: an assignment, and preprocessing. -/
def timeOf (σ : Setting) (c : ℕ) : ℕ := σ.L * (topK + topK * c) + 3
def startTime (σ : Setting) (c : ℕ) : ℕ := σ.L * (topK + topK * c) + 102

theorem step_ev (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room topQ) {words : ℕ → ℕ} {W : CubeState} {u : V} (hu : DataR σ (side (N + 3), R, W) u)
    (hx : σ.fits x) (hv : σ.fits v) (prep : Prep σ N q) (tape : OnTape σ R words) (safe : StepSafe σ (side (N + 3)) R (table words (side (N + 3)) R) W (x, v))
    (le : (stepTop words (side (N + 3), R, W) (x, v)).cost ≤ σ.lim) :
    let r := stepTop words (side (N + 3), R, W) (x, v)
    ∃ u', DataR σ r.val.1 u' ∧ Ev σ progV (pair u (pair (int 0) (pair (int x) (pair (int v) (int 0))))) (pair u' (int r.val.2)) (timeOf σ r.cost) := by
  intro r
  obtain ⟨wT, _, rfl, hT, wR, wW, rfl, hR, hW⟩ := hu
  have hW' : (C.DynLIS.CubeOuter.Space.State.ty σ (slowTy σ) dlK).R r.cost W wW := Flat.flat hW
  have h := (step_cert (N := N) (q := q) whole slow room words r.cost W x v wT wR wW (fun _ => hT) (fun _ => hR) hW' hx hv prep tape safe).run' le
  obtain ⟨_, ⟨u', z, rfl, h1, h2⟩, ev⟩ := h
  obtain ⟨rfl, _⟩ := h2
  rw [whole] at ev
  exact ⟨u', h1, (ev.seq Ev.fst).mono (by unfold timeOf; omega)⟩

theorem start_ev (q : ℕ) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room topQ) {a₀ : DynLIS.Arr} {B : ℕ} {words : ℕ → ℕ} {ua : V} (ha : ArrayR σ a₀ ua) (hB : σ.fits B)
    (prep : Prep σ a₀.length q) (tape : OnTape σ (repetitions (a₀.length + 3) q) words)
    (safe : StartSafe σ (side (a₀.length + 3)) (repetitions (a₀.length + 3) q) B (table words (side (a₀.length + 3)) (repetitions (a₀.length + 3) q)) a₀)
    (le : (startTop q words a₀ B).cost ≤ σ.lim) : ∃ u, DataR σ (startTop q words a₀ B).val u ∧ Ev σ initU (pair ua (pair (int B) (int q))) u (startTime σ (startTop q words a₀ B).cost) := by
  obtain ⟨u, h1, ev⟩ := (start_cert q whole slow room a₀ B words _ ua ha hB prep tape safe).run' le
  rw [whole] at ev
  exact ⟨u, h1, (init_ev (ev.seq Ev.fst)).mono (by unfold startTime; omega)⟩

/-- How an entry of the ring is stored. -/
abbrev opTy (σ : Setting) : Ty (ℕ × ℤ) := (Ty.nat σ).prod (Ty.int σ)

theorem zero_fits (σ : Setting) : σ.fits ((0 : ℕ) : ℤ) := σ.lim_fits (Nat.zero_le _)

theorem small_ring (slow : σ.Slow 1) {ring : Array (ℕ × ℤ)} (h : (Ty.array σ (opTy σ)).R 0 ring vr) {i : ℕ} (hi : σ.fits i) : Small σ vr i := by
  have h1 : Cert σ 0 0 (pair vr (pair (int i) (pair (int ((0 : ℕ) : ℤ)) (int 0)))) ring (path [false]) (Ty.array σ (opTy σ)) _ := Cert.var h [false] rfl rfl rfl
  have h2 : Cert σ 0 0 (pair vr (pair (int i) (pair (int ((0 : ℕ) : ℤ)) (int 0)))) i (path [true, false]) (Ty.nat σ) _ := Cert.var (A := Ty.nat σ) (v := int i) ⟨rfl, hi⟩ [true, false] rfl rfl rfl
  have h3 : Cert σ 0 0 (pair vr (pair (int i) (pair (int ((0 : ℕ) : ℤ)) (int 0)))) ((0, 0) : ℕ × ℤ) (path [true, true]) (opTy σ) _ :=
    Cert.var (A := opTy σ) (v := pair (int ((0 : ℕ) : ℤ)) (int 0)) ⟨_, _, rfl, ⟨rfl, zero_fits σ⟩, rfl, zero_fits σ⟩ [true, true] rfl rfl rfl
  obtain ⟨w, h4, e⟩ := (ArrRule.getD slow h1 h2 h3).free (Nat.zero_le _)
  obtain ⟨j, hj⟩ := ev_of_seq ((Ev.path [false] _ rfl).both ((Ev.path [true, false] _ rfl).both (Ev.path [true, true] _ rfl))) e
  exact ⟨w, j, pairs_op _ _ h4, hj⟩

theorem write_ring (slow : σ.Slow 1) {ring : Array (ℕ × ℤ)} (h : (Ty.array σ (opTy σ)).R 0 ring vr) {i : ℕ} (hi : σ.fits i) (hx : σ.fits x) (hv : σ.fits v) :
    ∃ vr' j, (Ty.array σ (opTy σ)).R 0 (ring.setIfInBounds i (x, v)) vr' ∧
      (step σ)^[j] (run writeC (pair vr (pair (int i) (pair (int x) (int v)))) (int 0)) = ret (pair vr' (int 1)) (int 0) := by
  have h' : (Ty.array σ (opTy σ)).R 1 ring vr := Flat.flat h
  have h1 : Cert σ 1 0 (pair vr (pair (int i) (pair (int x) (int v)))) ring (path [false]) (Ty.array σ (opTy σ)) _ := Cert.var h' [false] rfl rfl rfl
  have h2 : Cert σ 1 0 (pair vr (pair (int i) (pair (int x) (int v)))) i (path [true, false]) (Ty.nat σ) _ := Cert.var (A := Ty.nat σ) (v := int i) ⟨rfl, hi⟩ [true, false] rfl rfl rfl
  have h3 : Cert σ 1 0 (pair vr (pair (int i) (pair (int x) (int v)))) ((x, v) : ℕ × ℤ) (path [true, true]) (opTy σ) _ :=
    Cert.var (A := opTy σ) (v := pair (int x) (int v)) ⟨_, _, rfl, ⟨rfl, hx⟩, rfl, hv⟩ [true, true] rfl rfl rfl
  obtain ⟨_, ⟨w, rfl, h4⟩, e⟩ := ArrRule.writeA slow h1 h2 h3 σ.lim_pos le_rfl
  obtain ⟨j, hj⟩ := ev_of_seq ((Ev.path [false] _ rfl).both ((Ev.path [true, false] _ rfl).both (Ev.path [true, true] _ rfl))) e
  exact ⟨w, j, Flat.flat h4, hj⟩

end RangeLIS.Machine.CubeRoom
