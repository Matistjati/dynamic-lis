import RangeLIS.PaperText.FSmallHigh

/-!
# The size of the numbers in a low rectangle of `textS`: the saved states and the log

`DataS`: the numbers that never change.  **`LowS env m k s`**: the state `s` of `lowW` after at most `k ≤ m` events: both routes, the saved states (a wave for each drop of `q`, so at most `2 m + twinN n` changes), the log with its tickets, the counter.
**`save_small`**: `Save`.  **`low_push`**: one event, at any point of the grid.  **`low_new`**: the birth, for any random numbers.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame
open RangeLIS.BelowHalf.Route (Wave InBox turn_box turnS turnS_spec none_near)
open RangeLIS.BelowHalf.Odds (gridN)

variable {env : Env} {m k : ℕ}

/-- The numbers of a low rectangle, and its paths. -/
structure DataS (env : Env) (D : LowData) : Prop where
  X : D.X = env.X
  n : D.n = 2 * env.n
  x₁ : 0 ≤ D.x₁ ∧ D.x₁ ≤ 2 * env.n
  μ : 0 ≤ D.μ ∧ D.μ ≤ 2 * env.n
  z₂ : 0 ≤ D.z₂ ∧ D.z₂ ≤ 2 * env.n
  S : D.S = Route.four env.R
  G : D.G = env.R * env.R * env.R
  pathF : ∀ L ∈ D.pathF, SlabIn env.X L
  pathB : ∀ L ∈ D.pathB, SlabIn env.X L

/-! The proofs are for any kit `K` that keeps the sizes (`M`), as in `two_small`. -/

section Runs
variable {ρ γ τ ν σ : Type} {K : Route.Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : ℕ → γ → Prop} {T : ℕ → τ → Prop}

/-- One event in the log. -/
def NoteG (env : Env) (G : ℕ → γ → Prop) (T : ℕ → τ → Prop) (m k : ℕ) (e : TNote γ τ) : Prop := (e.dq.Near (backN env.n m + 2 * gridN env.n) ∧ |e.slot| ≤ gridN env.n) ∧ ∀ t ∈ e.tkts, TickS G T (gridN env.n) k t

/-- **Both routes, the saved states, the log** after at most `k` events. -/
structure RunsG (env : Env) (P : ℕ → ρ → Prop) (N : ℕ → ν → Prop) (G : ℕ → γ → Prop) (T : ℕ → τ → Prop) (m k : ℕ) (L : TLow ρ γ τ ν) : Prop where
  fwd : RouteS P N G (gridN env.n) (gridN env.n) k L.fwd
  bwd : RouteS P N G (gridN env.n) (gridN env.n) k L.bwd
  saved : ∀ p ∈ L.saved, |p.1| ≤ gridN env.n ∧ StateS P N G (gridN env.n) (2 * m + twinN env.n) p.2
  log : ∀ e ∈ L.log, NoteG env G T m k e
  count : L.count ≤ k

theorem back_pos (n m : ℕ) : 1 ≤ backN n m := by
  have r := readN_pos n
  unfold backN waveN BelowHalf.Piece.cap Sel.Seed.bound coordN; omega

variable (M : Route.Meter K P N G T (gridN env.n) (gridN env.n) m) (top : ∀ {k : ℕ} {r : ρ}, k ≤ m → P k r → ∀ t, (K.rd r t).val.toNat ≤ twinN env.n + m)
include M

theorem RunsG.more {k' : ℕ} (h : k ≤ k') {L : TLow ρ γ τ ν} (hL : RunsG env P N G T m k L) : RunsG env P N G T m k' L :=
  ⟨hL.fwd.more M h, hL.bwd.more M h, hL.saved, fun e he => ⟨(hL.log e he).1, fun t ht => ((hL.log e he).2 t ht).more M h⟩, hL.count.trans h⟩

include top

/-- **`Save`.** -/
theorem save_small {D : LowData} (hD : DataS env D) (hk : k ≤ m) {L : TLow ρ γ τ ν} (h : RunsG env P N G T m k L) : RunsG env P N G T m k (saveT K D L).val := by
  have g := grid_two env.n
  have x1 := hD.x₁; have mu := hD.μ; have z2 := hD.z₂
  have a1 : |D.x₁| ≤ (gridN env.n : ℤ) := by rw [abs_le]; omega
  have a2 : |D.μ| ≤ (gridN env.n : ℤ) := by rw [abs_le]; omega
  obtain ⟨r1, r2, r3⟩ := renew_small M hk a1 (show |D.z₂| ≤ (gridN env.n : ℤ) by rw [abs_le]; omega) D.S L.fwd.pieces L.fwd.lines h.fwd.pieces h.fwd.few h.fwd.lines
  simp only [saveT, val_bind]
  split
  · rename_i F Fs B Bs e1 e2
    have hF := r3 F (by rw [e1]; exact List.mem_cons_self)
    have hB := h.bwd.lines B (by rw [e2]; exact List.mem_cons_self)
    have top := top hk hB.2.2.2 (D.n - D.x₁)
    have st : StateS P N G (gridN env.n) k ⟨F.cells, F.out⟩ := ⟨hF.2.2.1, hF.2.2.2⟩
    simp only [val_bind, val_toArrayL, val_pure]
    refine ⟨⟨r1, r3, r2.trans_le h.fwd.few⟩, h.bwd, fun p hp => ?_, by simp, Nat.zero_le _⟩
    rcases List.mem_cons.1 (List.mem_toArray.1 hp) with rfl | hp
    · exact ⟨a1, st.more M (by omega)⟩
    · obtain ⟨b1, b2⟩ := drops_small M _ a1 a2 _ k D.x₁ _ le_rfl st p hp
      exact ⟨b1, b2.more M (by omega)⟩
  · exact h

omit M top in
/-- The change of `q` in the log. -/
theorem note_near {D : LowData} (hD : DataS env D) : ∀ ws : List Wave, (∀ w ∈ ws, w.Near (backN env.n m)) → (noteT D ws).Near (backN env.n m + 2 * gridN env.n)
  | [], _ => none_near (by have := back_pos env.n m; omega)
  | w :: ws, h => by
    have g := grid_two env.n
    have x1 := hD.x₁; have mu := hD.μ; have n := hD.n
    obtain ⟨a, b⟩ := h w List.mem_cons_self
    rw [abs_le] at a b
    simp only [noteT, Wave.Near, abs_le]
    omega

/-- The low rectangle after an event in the span, before `Save`. -/
def stepL (K : Route.Kit ρ γ τ ν) (D : LowData) (L : TLow ρ γ τ ν) (z : Pt) (up : Bool) : TLow ρ γ τ ν :=
  let b := (eventT K D.S (D.n - D.μ) (D.n - D.x₁) L.bwd (turnPt D.X D.n z) up).val
  let t := (ticketsT K z up L.fwd.pieces).val
  ⟨⟨t.1, (passesT K z.1 t.2 L.fwd.lines).val.1⟩, b.1, L.saved, ⟨noteT D b.2.1, z.1, t.2⟩ :: L.log, L.count + 1⟩

omit M top in
theorem eventL_val (K : Route.Kit ρ γ τ ν) (D : LowData) (L : TLow ρ γ τ ν) (z : Pt) (up : Bool) :
    (eventL K D L ⟨z, up⟩).val = if D.x₁ < z.2 ∧ z.2 ≤ D.z₂ then if L.count + 1 = D.G then (saveT K D (stepL K D L z up)).val else stepL K D L z up else L := by
  simp only [eventL, stepL, val_bind, val_ite, val_pure]

omit top in
theorem step_small {D : LowData} (hD : DataS env D) {L : TLow ρ γ τ ν} (hL : RunsG env P N G T m k L) (A : Route.Waves K N G T (backN env.n m) k) (hk : k + 1 ≤ m) {z : Pt} (hx : |z.1| ≤ gridN env.n) (hz : 0 < z.2 ∧ z.2 ≤ 2 * env.n) (up : Bool) : RunsG env P N G T m (k + 1) (stepL K D L z up) := by
  have g := grid_two env.n
  have x1 := hD.x₁; have mu := hD.μ; have n := hD.n
  have z0 : |z.2| ≤ (gridN env.n : ℤ) := by rw [abs_le]; omega
  have zb : |(turnPt D.X D.n z).2| ≤ (gridN env.n : ℤ) := by simp only [turnPt]; rw [abs_le]; omega
  have b1 := event_small M hk (lo := D.n - D.μ) (hi := D.n - D.x₁) (by rw [abs_le]; omega) (by rw [abs_le]; omega) D.S hL.bwd zb up
  have b2 := event_waves M A (lo := D.n - D.μ) (hi := D.n - D.x₁) D.S hL.bwd zb up
  obtain ⟨t1, t2⟩ := tickets_small M z0 up L.fwd.pieces hL.fwd.pieces
  obtain ⟨p1, p2⟩ := passes_small M z.1 t2 L.fwd.lines hL.fwd.lines
  have old := hL.more M (Nat.le_succ k)
  refine ⟨⟨t1, p2, p1.trans_le hL.fwd.few⟩, b1, hL.saved, fun e he => ?_, Nat.succ_le_succ hL.count⟩
  rcases List.mem_cons.1 he with rfl | he
  · exact ⟨⟨note_near hD _ b2, hx⟩, t2⟩
  · exact old.log e he

theorem event_low {D : LowData} (hD : DataS env D) {L : TLow ρ γ τ ν} (hL : RunsG env P N G T m k L) (A : Route.Waves K N G T (backN env.n m) k) (hk : k + 1 ≤ m) {z : Pt} (hx : |z.1| ≤ gridN env.n) (hz : 0 < z.2 ∧ z.2 ≤ 2 * env.n) (up : Bool) :
    RunsG env P N G T m (k + 1) (eventL K D L ⟨z, up⟩).val := by
  have new := step_small M hD hL A hk hx hz up
  rw [eventL_val]
  split_ifs
  · exact save_small M top hD hk new
  · exact new
  · exact hL.more M (Nat.le_succ k)

/-- **The start of a low rectangle**: both routes and `Save`. -/
theorem start_small {W : Route.Start σ ρ} (hW : StartS P (gridN env.n) (gridN env.n) W) (hX : (env.X : ℤ) + 1 ≤ gridN env.n) {D : LowData} (hD : DataS env D) {Z : List Pt} (box : InBox (gridN env.n) 0 env.X Z) (few : Z.length ≤ gridN env.n) (turned : ∀ z ∈ Z, |D.n + 1 - z.2| ≤ (gridN env.n : ℤ)) :
    RunsG env P N G T m 0 (startT K W D Z).val := by
  have g := grid_two env.n
  have x1 := hD.x₁; have mu := hD.μ; have z2 := hD.z₂; have n := hD.n; have X := hD.X
  have X0 : 0 ≤ D.X ∧ D.X ≤ (gridN env.n : ℤ) := by rw [X]; omega
  have a1 : |D.x₁| ≤ (gridN env.n : ℤ) := by rw [abs_le]; omega
  have a2 : |D.z₂| ≤ (gridN env.n : ℤ) := by rw [abs_le]; omega
  have a3 : |D.n - D.x₁| ≤ (gridN env.n : ℤ) := by rw [abs_le]; omega
  have a4 : |D.n - D.μ| ≤ (gridN env.n : ℤ) := by rw [abs_le]; omega
  have zero : |(0 : ℤ)| ≤ (gridN env.n : ℤ) := by simp
  have one : 1 ≤ gridN env.n := by omega
  have sub : InBox (gridN env.n) 0 D.X (Z.filter fun z => decide (z.2 ≤ D.μ)) := by rw [X]; exact box.sub List.filter_sublist
  have tb := turn_box (X := D.X) (Y := D.n) sub fun z hz => turned z (List.mem_filter.1 hz).1
  have tl : (turnS D.X D.n (Z.filter fun z => decide (z.2 ≤ D.μ))).val.length ≤ gridN env.n := by
    rw [(turnS_spec _ _ _).1]
    simp only [BelowHalf.turn, List.length_reverse, List.length_map]
    exact (List.length_filter_le _ _).trans few
  have b1 := build_small M hW always X0 a1 a2 (Ps := D.pathF) (fun L hL => X ▸ hD.pathF L hL) (vs := [(0, (0, D.x₁))]) ⟨one, fun v hv => by obtain rfl := List.mem_singleton.1 hv; exact ⟨one, zero, a1⟩⟩ box (by omega) few
  have b2 := build_small M hW always X0 a4 a3 (Ps := D.pathB) (fun L hL => X ▸ hD.pathB L hL) (vs := [(0, turnV D.X D.n (D.X, D.μ))])
    ⟨one, fun v hv => by obtain rfl := List.mem_singleton.1 hv; exact ⟨one, by simp [turnV], a4⟩⟩ tb (by omega) tl
  simp only [startT, val_bind, val_filterL, val_toArrayL]
  exact save_small M top hD (Nat.zero_le m) ⟨b1, b2, by simp, by simp, le_rfl⟩

end Runs

/-- A low rectangle of the program after at most `k` events. -/
def LowS (env : Env) (m k : ℕ) (s : lowW.State) : Prop := DataS env s.1 ∧ RunsG env (ProfS env.n) (NameS env.n m) (VerS env m) (TktS env m) m k s.2

/-- `q` has at most as many drops as its first value. -/
theorem rd_top {r : Twin} (hk : k ≤ m) (h : ProfS env.n k r) (t : ℤ) : ((kitW env).rd r t).val.toNat ≤ twinN env.n + m := by
  have := (abs_le.1 (profs_rd h t)).2
  change (r.rd t).val.toNat ≤ _
  omega

/-- **One event at a low rectangle.** -/
theorem low_push {s : lowW.State} (h : LowS env m k s) (hk : k + 1 ≤ m) {z : Pt} (hx : |z.1| ≤ gridN env.n) (hz : 0 < z.2 ∧ z.2 ≤ 2 * env.n) (up : Bool) : LowS env m (k + 1) (lowW.edit env s z up).val := by
  have := event_low (text_meter env m) (fun hk h t => rd_top hk h t) h.1 h.2 (text_waves env (by omega)) hk hx hz up
  simp only [lowW, val_bind, val_pure]
  exact ⟨h.1, this⟩

theorem lowT_val {ρ γ τ ν σ : Type} (K : Route.Kit ρ γ τ ν) (W : Route.Start σ ρ) (R S G : ℕ) (X Y x₁ μ z₂ : ℤ) (Z : List Pt) :
    let D : LowData := ⟨X, Y, x₁, μ, z₂, S, G, (singleT R S X).val, (singleT R S X).val⟩; (lowT K W R S G X Y x₁ μ z₂ Z).val = (D, (startT K W D Z).val) := by simp only [lowT, val_bind, val_pure]

theorem data_first (hW : env.Wide) {l v w : ℤ} (h1 : 0 ≤ l ∧ l ≤ 2 * env.n) (h2 : 0 ≤ v ∧ v ≤ 2 * env.n) (h3 : 0 ≤ w ∧ w ≤ 2 * env.n) (R : ℕ) :
    DataS env ⟨(env.X : ℕ), ((2 * env.n : ℕ) : ℤ), l, v, w, Route.four env.R, env.R * env.R * env.R, (singleT R (Route.four env.R) (env.X : ℕ)).val, (singleT R (Route.four env.R) (env.X : ℕ)).val⟩ := by
  have path := single_in (R := R) (four_pos hW.R : 1 ≤ Route.four env.R) (show (0 : ℤ) ≤ (env.X : ℕ) by positivity)
  exact { X := rfl, n := by push_cast; rfl, x₁ := h1, μ := h2, z₂ := h3, S := rfl, G := rfl, pathF := path, pathB := path }

/-- **The birth of a low rectangle**, for any random numbers. -/
theorem low_new (hW : env.Wide) {e : Entry} (he : Within env e) (hv : 0 ≤ e.term.v ∧ e.term.v ≤ 2 * env.n) (m : ℕ) : LowS env m 0 (lowW.build env e).val := by
  have x := hW.X
  obtain ⟨box, few, turned, -, -, -⟩ := box_of hW he
  obtain ⟨s1, s2, s3⟩ := he.span
  have hD := data_first hW ⟨s1, s2.trans s3⟩ hv ⟨s1.trans s2, s3⟩ (2 * env.R)
  have := start_small (text_meter env m) (fun hk h t => rd_top hk h t) (starts_small env.n) (by exact_mod_cast x) hD box few turned
  have e1 : lowW.build env e = lowT (kitW env) (staticT (gridN env.n)) (2 * env.R) (Route.four env.R) (env.R * env.R * env.R) ((env.X : ℕ) : ℤ) ((2 * env.n : ℕ) : ℤ) e.term.l e.term.v e.term.w e.pts := rfl
  rw [e1, lowT_val]
  exact ⟨hD, this⟩

end RangeLIS.PaperText.Below
