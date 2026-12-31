import RangeLIS.Machine.CubeTop

/-!
# `start_machine` and `step_machine`: the two operations of `cubeSpace` on the machine

The statements are explained in `CubeTop.lean`. Input of preprocessing: `(a₀, B)`; the number `q` (it is `2 a + 8 + e` in the theorem with counted steps) is a part of the program. Input of an
assignment: `(data, op)`, where `op` is the operation as `Statement.lean` writes it, `(0, (x, (v, 0)))`. Output of an assignment: the new data, the length, and the number of counted steps.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine

open Steps V DirectLIS
open DynLIS.CubeOuter (cubeSlow cubeSpace startPrice side)
open C.DynLIS.CubeOuter C.RangeLIS.Machine
open LaterRule (const one_fits)

variable {σ : Setting}

/-- `v` is the code of the array `a`. -/
def ArrayR (σ : Setting) (a : DynLIS.Arr) (v : V) : Prop := (Ty.list (Ty.opt (Ty.int σ))).R 0 a v

/-- The constant for all steps, and the one for the room in a word. They are not tuned. -/
abbrev topK : ℕ := 10 ^ 70
abbrev topQ : ℕ := 10 ^ 70

theorem square_fits {N q : ℕ} (h : Prep σ N q) : σ.fits ((side (N + 3) ^ 2 : ℕ) : ℤ) :=
  h.fits (by have := DynLIS.CubeOuter.O8.side_sq (n := N + 3) (by omega); omega)

/-- `T` from its place `p` in the environment; also `M`, and the two operations of `cubeSlow`. -/
noncomputable abbrev slowC (p r : List Bool) : V := seq (both (path p) (both (Rule.bin 5 (path p) (path p)) (path r))) (C.DynLIS.CubeOuter.cubeSlow.code (lK := clK))

/-- The program of preprocessing. -/
noncomputable def startCode (q : ℕ) : V :=
  (seq (both (seq (both (quote (int q)) (path [false])) prepS.code) ident) (seq (both
        (seq (both (seq (both (Rule.bin 5 (path [false, false, false]) (path [false, false, false])) (both (path [false, false, true]) (both (slowC [false, false, false] [false, false, true])
          (both (seq (quote (int 0)) startPrice.code) (both (quote (int (1 : ℕ))) (both (path [true, true]) (both (seq (path [false, false, false]) tableC) (path [true, false]))))))))
            (Space.startS.code (lK := dlK))) ident)
          (seq (both (both (both (path [true, false, false, false]) (both (path [true, false, false, true]) (path [false, false]))) (quote (int 0))) (path [false, true])) Rule.addCost))
        (path [false, true])) Rule.addCost))

/-- The program of an assignment. -/
noncomputable def stepCode : V :=
  (seq (both (seq (both (Rule.bin 5 (path [false, false]) (path [false, false])) (both (path [false, true, false]) (both (slowC [false, false] [false, true, false])
          (both (seq (path [false, false]) tableC) (both (path [false, true, true]) (both (path [true, true, false]) (path [true, true, true, false])))))))
            (Space.stepS.code (lK := dlK))) ident)
        (seq (both (both (both (both (path [true, false, false]) (both (path [true, false, true, false]) (path [false, false, false]))) (path [false, false, true])) (quote (int 0)))
          (path [false, true])) Rule.addCost))

theorem start_cert (q : ℕ) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room topQ) (a : DynLIS.Arr) (B : ℕ) (words : ℕ → ℕ) (n : ℕ) (ua : V)
    (ha : ArrayR σ a ua) (hB : σ.fits B) (prep : Prep σ a.length q) (tape : OnTape σ (repetitions (a.length + 3) q) words)
    (safe : StartSafe σ (side (a.length + 3)) (repetitions (a.length + 3) q) B (ofWords words (side (a.length + 3)) (side (a.length + 3) ^ 2) (repetitions (a.length + 3) q)) a) :
    Cert σ n topK (pair ua (int B)) (startTop q words a B)
      (startCode q) (Ty.steps (dataTy σ)) topK := by
  have slow1 : σ.Slow 1 := slow.mono rfl
  have fq : σ.fits q := σ.lim_fits (by
    have h : 2 ^ 17 * ((a.length + 3) * (q + 1)) ≤ σ.lim := prep
    have := Nat.le_mul_of_pos_left (q + 1) (show 0 < a.length + 3 by omega)
    omega)
  unfold startTop startCode
  apply Cert.mono (K := topK) (hK := le_rfl)
  apply Rule.bind (A := (Ty.nat σ).prod (Ty.nat σ)) (prepS.cert slow1 q a (const fq) (Cert.var (v := ua) (Flat.flat ha) [false] rfl rfl rfl) (by decide +kernel) (prep_safe prep))
  · intro x w c hx hw
    rw [prepS_val] at hx
    subst hx
    obtain ⟨wT, wR, rfl, hT, hR⟩ := hw
    have hT' : ∀ N, (Ty.nat σ).R N (side (a.length + 3)) wT := fun _ => hT
    have hR' : ∀ N, (Ty.nat σ).R N (repetitions (a.length + 3) q) wR := fun _ => hR
    dsimp only
    have T0 : ∀ N K, Cert σ N K (pair (pair (pair wT wR) c) (pair ua (int B))) (side (a.length + 3)) (path [false, false, false]) (Ty.nat σ) 10 :=
      fun N K => Cert.var (A := Ty.nat σ) (v := wT) (hT' _) _ rfl rfl rfl
    have R0 : ∀ N K, Cert σ N K (pair (pair (pair wT wR) c) (pair ua (int B))) (repetitions (a.length + 3) q) (path [false, false, true]) (Ty.nat σ) 10 :=
      fun N K => Cert.var (A := Ty.nat σ) (v := wR) (hR' _) _ rfl rfl rfl
    have M0 := fun N K => square_cert (T0 N K) (square_fits prep)
    have O0 := fun n K => slow_cert (n := n) (K := K) whole slow (room.mono (by decide +kernel)) T0 M0 R0
    have ω0 := fun n K => tape_cert (n := n) (K := K) slow1 prep tape.read tape.fit (T0 n K)
    have start := C.DynLIS.CubeOuter.Space.startS.cert (K := topK) (n := n) (lK := dlK) whole slow1 (cubeSlow _ _ _) startPrice 1 B _ a (room.mono (by decide +kernel)) (M0 _ _) (R0 _ _) (O0 _ _)
      (startPrice.cert (by decide +kernel)) (const (one_fits σ)) (Cert.var (A := Ty.nat σ) (v := int B) ⟨rfl, hB⟩ [true, true] rfl rfl rfl) (ω0 _ _)
      (Cert.var (v := ua) (Flat.flat ha) [true, false] rfl rfl rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) safe
    apply Rule.bind start
    intro s ws c' hs hws
    exact Rule.pure (Cert.pair (Cert.var (A := Ty.nat σ) (v := wT) (hT' _) _ rfl rfl rfl) (Cert.pair (Cert.var (A := Ty.nat σ) (v := wR) (hR' _) _ rfl rfl rfl) (Cert.var (v := ws) hws _ rfl rfl rfl)))
  · decide +kernel

/-- The environment of an assignment: the data, and the operation as in `Statement.lean`. -/
abbrev stepEnv (wT wR wW : V) (x : ℕ) (v : ℤ) : V := pair (pair wT (pair wR wW)) (pair (int 0) (pair (int x) (pair (int v) (int 0))))

theorem step_cert {N q R : ℕ} (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room topQ) (words : ℕ → ℕ) (n : ℕ) (W : CubeState) (x : ℕ) (v : ℤ) (wT wR wW : V)
    (hT' : ∀ N', (Ty.nat σ).R N' (side (N + 3)) wT) (hR' : ∀ N', (Ty.nat σ).R N' R wR) (hW : (C.DynLIS.CubeOuter.Space.State.ty σ (slowTy σ) dlK).R n W wW)
    (hx : σ.fits x) (hv : σ.fits v) (prep : Prep σ N q) (tape : OnTape σ R words)
    (safe : StepSafe σ (side (N + 3)) R (ofWords words (side (N + 3)) (side (N + 3) ^ 2) R) W (x, v)) :
    Cert σ n topK (stepEnv wT wR wW x v) (stepTop words (side (N + 3), R, W) (x, v))
      stepCode (Ty.steps ((dataTy σ).prod (Ty.nat σ))) topK := by
  have slow1 : σ.Slow 1 := slow.mono rfl
  unfold stepTop stepCode
  apply Cert.mono (K := topK) (hK := le_rfl)
  dsimp only
  have T0 : ∀ N' K, Cert σ N' K (stepEnv wT wR wW x v) (side (N + 3)) (path [false, false]) (Ty.nat σ) 7 := fun N' K => Cert.var (A := Ty.nat σ) (v := wT) (hT' _) _ rfl rfl rfl
  have R0 : ∀ N' K, Cert σ N' K (stepEnv wT wR wW x v) R (path [false, true, false]) (Ty.nat σ) 10 := fun N' K => Cert.var (A := Ty.nat σ) (v := wR) (hR' _) _ rfl rfl rfl
  have M0 := fun N' K => square_cert (T0 N' K) (square_fits prep)
  have O0 := fun n K => slow_cert (n := n) (K := K) whole slow (room.mono (by decide +kernel)) T0 M0 R0
  have ω0 := fun n K => tape_cert (n := n) (K := K) slow1 prep tape.read tape.fit (T0 n K)
  have step := C.DynLIS.CubeOuter.Space.stepS.cert (K := topK) (n := n) (lK := dlK) whole slow1 (cubeSlow _ _ _) _ W (x, v) (room.mono (by decide +kernel)) (M0 _ _) (R0 _ _) (O0 _ _)
    (ω0 _ _) (Cert.var hW [false, true, true] rfl rfl rfl)
    (Cert.pair (Cert.var (A := Ty.nat σ) (v := int x) ⟨rfl, hx⟩ [true, true, false] rfl rfl rfl) (Cert.var (A := Ty.int σ) (v := int v) ⟨rfl, hv⟩ [true, true, true, false] rfl rfl rfl))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) safe
  apply Rule.bind step
  · rintro ⟨s, l⟩ w c' hs ⟨ws, wl, rfl, hws, hl⟩
    exact Rule.pure (Cert.pair (Cert.pair (Cert.var (A := Ty.nat σ) (v := wT) (hT' _) _ rfl rfl rfl) (Cert.pair (Cert.var (A := Ty.nat σ) (v := wR) (hR' _) _ rfl rfl rfl)
      (Cert.var (v := ws) hws _ rfl rfl rfl))) (Cert.var (A := Ty.nat σ) (v := wl) hl _ rfl rfl rfl))
  · decide +kernel

/-- From a certificate to a run of the machine: `Cert.run` of `RecFinal.lean`, which imports the program of the first theorem. -/
theorem Cert.run' {α : Type} {K k : ℕ} {u c : V} {e : Steps α} {A : Ty α} [Flat A] (h : Cert σ e.cost K u e c (Ty.steps A) k) (le : e.cost ≤ σ.lim) :
    ∃ v, A.R 0 e.val v ∧ Ev σ c u (V.pair v (V.int e.cost)) (σ.W * (k + K * e.cost)) := by
  obtain ⟨_, ⟨v, rfl, hv⟩, ev⟩ := h le le_rfl
  exact ⟨v, Flat.flat hv, ev⟩

/-- **Preprocessing on the machine.** -/
theorem start_machine (q : ℕ) : ∃ p : V, ∀ σ : Setting, σ.W = σ.L → σ.Slow 2 → σ.Room topQ →
    ∀ (a₀ : DynLIS.Arr) (N B : ℕ) (words : ℕ → ℕ) (ua : V), a₀.length = N → ArrayR σ a₀ ua → σ.fits B → Prep σ N q →
      let T := side (N + 3); let R := repetitions (N + 3) q; let ω := ofWords words T (T ^ 2) R
      OnTape σ R words → StartSafe σ T R B ω a₀ →
      let r := startTop q words a₀ B
      r.cost ≤ σ.lim → ∃ v, DataR σ r.val v ∧ Ev σ p (pair ua (int B)) (pair v (int r.cost)) (σ.L * (topK + topK * r.cost)) := by
  refine ⟨startCode q, ?_⟩
  rintro σ whole slow room a₀ _ B words ua rfl ha hB prep T R ω tape safe r le
  have h := (start_cert q whole slow room a₀ B words r.cost ua ha hB prep tape safe).run' le
  rwa [whole] at h

/-- What preprocessing returns, and how many steps it counts: those of `(cubeSpace T (T ^ 2) R).start` and `2 N + 8` more. -/
theorem startTop_val (q : ℕ) (words : ℕ → ℕ) (a₀ : DynLIS.Arr) (B : ℕ) :
    let T := side (a₀.length + 3); let R := repetitions (a₀.length + 3) q
    let s := (cubeSpace T (T ^ 2) R).start B (ofWords words T (T ^ 2) R) a₀
    (startTop q words a₀ B).val = (T, R, s.val) ∧ (startTop q words a₀ B).cost ≤ s.cost + 2 * a₀.length + 8 := by
  have key : ∀ p : Steps (ℕ × ℕ), p.val = (side (a₀.length + 3), repetitions (a₀.length + 3) q) → p.cost ≤ 2 * a₀.length + 8 → ∀ f : ℕ × ℕ → Steps CubeState,
      ((do let p ← p; let s ← f p; return (p.1, p.2, s) : Steps CubeData)).val = (side (a₀.length + 3), repetitions (a₀.length + 3) q, (f p.val).val) ∧
      ((do let p ← p; let s ← f p; return (p.1, p.2, s) : Steps CubeData)).cost ≤ (f p.val).cost + 2 * a₀.length + 8 := by
    rintro ⟨_, c⟩ rfl h f
    refine ⟨rfl, ?_⟩
    simp only [cost_bind, cost_pure] at h ⊢
    omega
  have h := key (prepS q a₀) (prepS_val q a₀) (prepS_cost q a₀) fun p => (cubeSpace p.1 (p.1 ^ 2) p.2).start B (ofWords words p.1 (p.1 ^ 2) p.2) a₀
  rw [prepS_val] at h
  exact h

/-- **One assignment on the machine**: one program for all `N`, `q`, `B`, tapes and states. -/
theorem step_machine : ∃ p : V, ∀ σ : Setting, σ.W = σ.L → σ.Slow 2 → σ.Room topQ →
    ∀ (N q R : ℕ) (words : ℕ → ℕ) (W : CubeState) (x : ℕ) (v : ℤ) (u : V), Prep σ N q →
      let T := side (N + 3); let ω := ofWords words T (T ^ 2) R
      OnTape σ R words → DataR σ (T, R, W) u → σ.fits x → σ.fits v → StepSafe σ T R ω W (x, v) →
      let r := stepTop words (T, R, W) (x, v)
      r.cost ≤ σ.lim → ∃ u', DataR σ r.val.1 u' ∧
        Ev σ p (pair u (pair (int 0) (pair (int x) (pair (int v) (int 0))))) (pair (pair u' (int r.val.2)) (int r.cost)) (σ.L * (topK + topK * r.cost)) := by
  refine ⟨stepCode, ?_⟩
  rintro σ whole slow room N q R words W x v u prep T ω tape ⟨wT, _, rfl, hT, wR, wW, rfl, hR, hW⟩ hx hv safe r le
  have hW' : (C.DynLIS.CubeOuter.Space.State.ty σ (slowTy σ) dlK).R (stepTop words (T, R, W) (x, v)).cost W wW := Flat.flat hW
  have h := (step_cert (N := N) (q := q) whole slow room words r.cost W x v wT wR wW (fun _ => hT) (fun _ => hR) hW' hx hv prep tape safe).run' le
  obtain ⟨_, ⟨u', z, rfl, h1, h2⟩, ev⟩ := h
  obtain ⟨rfl, _⟩ := h2
  rw [whole] at ev
  exact ⟨u', h1, ev⟩

/-- What an assignment returns: `T` and `R` stay, and the steps are those of `(cubeSpace T (T ^ 2) R).step`. -/
theorem stepTop_val (words : ℕ → ℕ) (T R : ℕ) (W : CubeState) (op : Op) :
    let s := (cubeSpace T (T ^ 2) R).step (ofWords words T (T ^ 2) R) W op
    (stepTop words (T, R, W) op).val = ((T, R, s.val.1), s.val.2) ∧ (stepTop words (T, R, W) op).cost = s.cost := ⟨rfl, by simp [stepTop]⟩

/-- **A word of 1872 bits is long enough for the setting of the two theorems**, for every `lim ≤ 2 ^ (L / 2)`. The constant `topQ` of the programs enters only through its logarithm: `topQ < 2 ^ 234` and `234 = 1872 / 8`.
(A condition that is linear in it, as `8 (Q + 1) ≤ L`, would make the word size a number with 70 digits, and with it every bound that has a power of the word size.) -/
theorem cube_setting_exists (M : Final.Machine) (hM : 1872 ≤ M.L) (lim : ℕ) (h1 : 1 ≤ lim) (h2 : lim ≤ 2 ^ (M.L / 2)) :
    ∃ σ : Setting, Sim.Matches σ M ∧ σ.W = σ.L ∧ σ.lim = lim ∧ σ.Slow 2 ∧ σ.Room topQ := by
  refine Sim.exists_matches M (by omega) lim 2 topQ h1 h2 (by omega) ?_
  obtain ⟨m, hm⟩ : ∃ m, m = M.L / 8 := ⟨_, rfl⟩
  have h3 : m < 2 ^ m := Nat.lt_two_pow_self
  have hQ : topQ + 1 ≤ 2 ^ m := (by norm_num [topQ] : topQ + 1 ≤ 2 ^ 234).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  calc (topQ + 1) * M.L ≤ 2 ^ m * 2 ^ (m + 3) := Nat.mul_le_mul hQ (by rw [pow_add]; omega)
    _ = 2 ^ (2 * m + 3) := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ (M.L / 2 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

end RangeLIS.Machine
