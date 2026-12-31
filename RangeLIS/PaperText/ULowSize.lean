import RangeLIS.PaperText.USizeSpec
import RangeLIS.PaperText.ULowText
import RangeLIS.PaperText.LSmallTerm

/-!
# The numbers in a low rectangle with free sizes: the saved states and the log

As `FSmallLow.lean` of the library and `LSmallTerm.lean`, for `D.S = S` and `G = min(⌊S/2⌋, R³)` in place of `R⁴` and `R³`.  The proofs of the library are for any small piece with `Meter` and `Waves` and do not use the form of `S` and `G`; so only `DataU` (the numbers that never change) is new, and the first five
theorems are the library's with `DataU`.

* **`saveU_size`**, `stepU_size`, `eventU_size`, `startU_size`: `Save`, an event before `Save`, an event, the start of both routes.
* **`LowSized`**: a low rectangle after at most `k` events.  **`lowU_new_size`**, **`lowU_push_size`**: birth and event, for any small piece `O` with `Meter` and `Waves` for `kitU O env`; any points, any tape.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.PaperText.Below.All
open RangeLIS.BelowHalf.Route (Wave InBox turn_box turnS turnS_spec none_near)
open RangeLIS.BelowHalf.Piece (PieceOps)
open RangeLIS.BelowHalf.Odds (gridN)

variable {env : Env} {m k : ℕ}

/-- The numbers of a low rectangle that never change, and its paths; `env.R` is the number `S`. -/
structure DataU (env : Env) (D : LowData) : Prop where
  X : D.X = env.X
  n : D.n = 2 * env.n
  x₁ : 0 ≤ D.x₁ ∧ D.x₁ ≤ 2 * env.n
  μ : 0 ≤ D.μ ∧ D.μ ≤ 2 * env.n
  z₂ : 0 ≤ D.z₂ ∧ D.z₂ ≤ 2 * env.n
  S : D.S = env.R
  G : D.G ≤ env.R
  pathF : ∀ L ∈ D.pathF, SlabIn env.X L
  pathB : ∀ L ∈ D.pathB, SlabIn env.X L

section Runs
variable {ρ γ τ ν σ : Type} {K : Route.Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : ℕ → γ → Prop} {T : ℕ → τ → Prop}
variable (M : Route.Meter K P N G T (gridN env.n) (gridN env.n) m) (top : ∀ {k : ℕ} {r : ρ}, k ≤ m → P k r → ∀ t, (K.rd r t).val.toNat ≤ twinN env.n + m)
include M

include top

/-- **`Save`.** -/
theorem saveU_size {D : LowData} (hD : DataU env D) (hk : k ≤ m) {L : TLow ρ γ τ ν} (h : RunsG env P N G T m k L) : RunsG env P N G T m k (saveT K D L).val := by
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
theorem noteU_near {D : LowData} (hD : DataU env D) : ∀ ws : List Wave, (∀ w ∈ ws, w.Near (backN env.n m)) → (noteT D ws).Near (backN env.n m + 2 * gridN env.n)
  | [], _ => none_near (by have := back_pos env.n m; omega)
  | w :: ws, h => by
    have g := grid_two env.n
    have x1 := hD.x₁; have mu := hD.μ; have n := hD.n
    obtain ⟨a, b⟩ := h w List.mem_cons_self
    rw [abs_le] at a b
    simp only [noteT, Wave.Near, abs_le]
    omega

omit top in
theorem stepU_size {D : LowData} (hD : DataU env D) {L : TLow ρ γ τ ν} (hL : RunsG env P N G T m k L) (A : Route.Waves K N G T (backN env.n m) k) (hk : k + 1 ≤ m) {z : Pt} (hx : |z.1| ≤ gridN env.n) (hz : 0 < z.2 ∧ z.2 ≤ 2 * env.n) (up : Bool) : RunsG env P N G T m (k + 1) (stepL K D L z up) := by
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
  · exact ⟨⟨noteU_near hD _ b2, hx⟩, t2⟩
  · exact old.log e he

theorem eventU_size {D : LowData} (hD : DataU env D) {L : TLow ρ γ τ ν} (hL : RunsG env P N G T m k L) (A : Route.Waves K N G T (backN env.n m) k) (hk : k + 1 ≤ m) {z : Pt} (hx : |z.1| ≤ gridN env.n) (hz : 0 < z.2 ∧ z.2 ≤ 2 * env.n) (up : Bool) :
    RunsG env P N G T m (k + 1) (eventL K D L ⟨z, up⟩).val := by
  have new := stepU_size M hD hL A hk hx hz up
  rw [eventL_val]
  split_ifs
  · exact saveU_size M top hD hk new
  · exact new
  · exact hL.more M (Nat.le_succ k)

/-- **The start of a low rectangle**: both routes and `Save`. -/
theorem startU_size {W : Route.Start σ ρ} (hW : StartS P (gridN env.n) (gridN env.n) W) (hX : (env.X : ℤ) + 1 ≤ gridN env.n) {D : LowData} (hD : DataU env D) {Z : List Pt} (box : InBox (gridN env.n) 0 env.X Z) (few : Z.length ≤ gridN env.n) (turned : ∀ z ∈ Z, |D.n + 1 - z.2| ≤ (gridN env.n : ℤ)) :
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
  exact saveU_size M top hD (Nat.zero_le m) ⟨b1, b2, by simp, by simp, le_rfl⟩

end Runs

/-! ### The low rectangle -/

variable {ι γ τ ν : Type} {O : PieceOps ι γ τ ν} {N : ℕ → NmO ν → Prop} {G : ℕ → VerO ι γ → Prop} {T : ℕ → TktO ι γ τ → Prop}

/-- **A low rectangle after at most `k` of at most `m` events**: its numbers, both routes, the saved states, the log. -/
def LowSized (O : PieceOps ι γ τ ν) (env : Env) (m : ℕ) (N : ℕ → NmO ν → Prop) (G : ℕ → VerO ι γ → Prop) (T : ℕ → TktO ι γ τ → Prop) (k : ℕ) (s : (lowU O).State) : Prop :=
  DataU (halfE env) s.1 ∧ RunsG (halfE env) (ProfS env.n) N G T m k s.2

/-- `q` has at most as many drops as its first value. -/
theorem topU {r : Twin} (hk : k ≤ m) (h : ProfS env.n k r) (t : ℤ) : ((kitU O env).rd r t).val.toNat ≤ twinN env.n + m := by
  have := (abs_le.1 (profs_rd h t)).2
  change (r.rd t).val.toNat ≤ _
  omega

/-- **One event.** -/
theorem lowU_push_size (M : Route.Meter (kitU O env) (ProfS env.n) N G T (gridN env.n) (gridN env.n) m) (W : ∀ k ≤ m, Route.Waves (kitU O env) N G T (backN env.n m) k) {s : (lowU O).State} (h : LowSized O env m N G T k s) (hk : k + 1 ≤ m)
    {z : Pt} (hx : |z.1| ≤ gridN env.n) (hz : 0 < z.2 ∧ z.2 ≤ 2 * env.n) (up : Bool) : LowSized O env m N G T (k + 1) ((lowU O).edit env s z up).val := by
  have half1 : |(half z).1| ≤ (gridN env.n : ℤ) := by rw [abs_le] at *; change _ ≤ z.1 / 2 ∧ z.1 / 2 ≤ _; omega
  have := eventU_size (env := halfE env) M (fun hk h t => topU hk h t) h.1 h.2 (W k (by omega)) hk half1 (z := half z) hz up
  simp only [lowU, val_bind, val_pure]
  exact ⟨h.1, this⟩

/-- **The birth**, for any random numbers. -/
theorem lowU_new_size (M : Route.Meter (kitU O env) (ProfS env.n) N G T (gridN env.n) (gridN env.n) m) (hW : env.Wide) {e : Entry} (he : Within env e) (even : ∀ z ∈ e.pts, 2 ∣ z.1) (hv : 0 ≤ e.term.v ∧ e.term.v ≤ 2 * env.n) :
    LowSized O env m N G T 0 ((lowU O).build env e).val := by
  have x := hW.X
  obtain ⟨box, few, turned⟩ := box_half hW he even
  obtain ⟨s1, s2, s3⟩ := he.span
  have path := single_in (R := sizeR env.n env.R) (hW.R : 1 ≤ env.R) (show (0 : ℤ) ≤ ((halfE env).X : ℕ) by positivity)
  have hD : DataU (halfE env) ⟨((halfE env).X : ℕ), ((2 * env.n : ℕ) : ℤ), e.term.l, e.term.v, e.term.w, env.R, sizeG env.n env.R, (singleT (sizeR env.n env.R) env.R ((halfE env).X : ℕ)).val, (singleT (sizeR env.n env.R) env.R ((halfE env).X : ℕ)).val⟩ :=
    { X := rfl, n := by push_cast; rfl, x₁ := ⟨s1, s2.trans s3⟩, μ := hv, z₂ := ⟨s1.trans s2, s3⟩, S := rfl, G := (min_le_left _ _).trans (Nat.div_le_self _ _), pathF := path, pathB := path }
  have := startU_size (env := halfE env) M (fun hk h t => topU hk h t) (starts_small env.n) (by change ((env.X / 2 : ℕ) : ℤ) + 1 ≤ (gridN env.n : ℤ); push_cast; omega) hD box few turned
  have e1 : ((lowU O).build env e).val = (lowT (kitU O env) (staticT (gridN env.n)) (sizeR env.n env.R) env.R (sizeG env.n env.R) (lastS env) ((2 * env.n : ℕ) : ℤ) e.term.l e.term.v e.term.w (e.pts.map half)).val := by
    simp only [lowU, val_bind, val_mapL]
  rw [e1, lowT_val]
  exact ⟨hD, this⟩

end RangeLIS.PaperText.Below.Trade
