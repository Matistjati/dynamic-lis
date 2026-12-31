import RangeLIS.Machine.CubeRoomPlay

/-!
# The run of the two programs of `cubeSpace`, with its space

`cube_play`: under the conditions of `start_machine` and `step_machine`, for the assignments that are really made (`StartSafe`, `Along`), the two programs run on the heap machine of `Statement.lean`: `Final.Play`, with
at most `need c N t₀ t` pairs at every moment. `Trace` says what the events of this run are: each answer is the one of `cubeSpace` with counted steps, and each time is `timeOf` of the counted steps.
So no run is assumed here, as it is in `room_play`.

What is left for `WholeLIS`: that on the good tapes the conditions hold and the counted steps are few; that the answers of `cubeSpace` are the lengths; and the choice of `C` (`need_le` for the space).
What it does NOT say: that the conditions can hold (this is open in the files `CubeS*.lean`).
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.CubeRoom

open V
open DynLIS.CubeOuter (side)
open DirectLIS (repetitions)
open Final (Event Play)
open Sim

variable {σ : Setting} {N q R : ℕ}

/-- The events of a run of `m` assignments from the state `W`. -/
def Trace (σ : Setting) (words : ℕ → ℕ) (T R : ℕ) (policy : List ℤ → Final.Op) : ℕ → CubeState → List ℤ → List Event → Prop
  | 0, _, _, es => es = []
  | m + 1, W, seen, es => ∃ (x : ℕ) (v : ℤ) (es' : List Event), policy seen = .assign x (some v) ∧
      es = ⟨policy seen, (stepTop words (T, R, W) (x, v)).val.2, timeOf σ (stepTop words (T, R, W) (x, v)).cost⟩ :: es' ∧
      Trace σ words T R policy m (stepTop words (T, R, W) (x, v)).val.1.2.2 (((stepTop words (T, R, W) (x, v)).val.2 : ℤ) :: seen) es'

theorem run_along (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room topQ) {words : ℕ → ℕ} (prep : Prep σ N q) (tape : OnTape σ R words) {policy : List ℤ → Final.Op} :
    ∀ (m : ℕ) {W : CubeState} {seen : List ℤ} {u : V}, Along σ words (side (N + 3)) R policy m W seen → DataR σ (side (N + 3), R, W) u →
      ∃ es, EvRun σ progV policy m u seen es ∧ Trace σ words (side (N + 3)) R policy m W seen es
  | 0, _, _, _, _, _ => ⟨[], rfl, rfl⟩
  | m + 1, W, seen, u, ⟨x, v, e, hx, hv, safe, le, rest⟩, hu => by
    obtain ⟨u', h1, h2⟩ := step_ev whole slow room hu hx hv prep tape safe le
    obtain ⟨es, h3, h4⟩ := run_along whole slow room prep tape m rest h1
    refine ⟨_ :: es, ⟨_, u', _, es, ?_, rfl, h3⟩, x, v, es, e, rfl, h4⟩
    rw [e]
    exact h2

theorem prep_q (prep : Prep σ N q) : σ.fits q := σ.lim_fits (by
  have h : 2 ^ 17 * ((N + 3) * (q + 1)) ≤ σ.lim := prep
  have := Nat.le_mul_of_pos_left (q + 1) (show 0 < N + 3 by omega)
  omega)

/-- **The run, with its space.** -/
theorem cube_play : ∀ I P : Final.Tree, I.val = initU → P.val = progV → ∃ c : ℕ, ∀ (q : ℕ) (σ : Setting) (L : ℕ) (tape : List ℕ), Matches σ ⟨L, tape⟩ → σ.W = σ.L → σ.Slow 2 → σ.Room topQ →
    I.Fits L → P.Fits L → ∀ (A : List (Option ℤ)) (N B s t S : ℕ) (words : ℕ → ℕ) (policy : List ℤ → Final.Op), A.length = N → (∀ y, some y ∈ A → σ.fits y) → σ.fits B → Prep σ N q →
      let T := side (N + 3); let R := repetitions (N + 3) q; let t₀ := startTime σ (startTop q words A B).cost
      OnTape σ R words → StartSafe σ T R B (table words T R) A → (startTop q words A B).cost ≤ σ.lim → Along σ words T R policy s (startTop q words A B).val.2.2 [] →
      (∀ es, Trace σ words T R policy s (startTop q words A B).val.2.2 [] es → ∀ e ∈ es, e.time ≤ t) → need c N t₀ t ≤ S →
      ∃ es, Play L tape tape I P (.pair (.num B) (.num q)) A policy t₀ S s es ∧ Trace σ words T R policy s (startTop q words A B).val.2.2 [] es := by
  intro I P hI hP
  obtain ⟨c, hc⟩ := room_play I P hI hP
  refine ⟨c, ?_⟩
  intro q σ L tape ag whole slow room f1 f2 A N B s t S words policy hN hA hB prep T R t₀ onTape safe le along ht hS
  obtain ⟨u, h1, h2⟩ := start_ev q whole slow room (input_code (σ := σ) A hA) hB (hN ▸ prep) (hN ▸ onTape) (by rw [hN]; exact safe) le
  rw [start_params q words A B hN] at h1
  obtain ⟨es, h3, h4⟩ := run_along whole slow room prep onTape s along h1
  refine ⟨es, hc q σ L tape ag whole slow room A N B s t₀ t S words policy es hN hA hB prep onTape safe le along ⟨f1, f2, ?_, u, ?_, ?_⟩ (ht es h4) hS, h4⟩
  · exact ⟨ag.fits _ hB, ag.fits _ (prep_q prep)⟩
  · rw [hI]; exact h2
  · rw [hP]; exact h3

end RangeLIS.Machine.CubeRoom
