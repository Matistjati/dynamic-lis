import RangeLIS.Machine.BelowAskKit
import RangeLIS.Machine.BelowAskLeaf
import RangeLIS.Machine.BelowSafeTicket
import RangeLIS.Machine.BelowSafeSetup

/-!
# A query of the n^(4/9) structure fits into words (9): a query at an epoch

**`epoch_ask`**: in every state of an epoch (`EpochSize`, `EpochLayers`; every state of a run has them, `layers_run`) a query between two heights of the grid makes only numbers that fit, on a machine with `Place σ env`.

Below it, one theorem for each kind of term: `leaf_ask` (a small piece), `low_ask` (the replay of the log), `high_ask` (the lines of the layers). The low and the high terms take what they need of the small pieces from
`kit_safe`: the four operations `kit_rd`, `kit_fix` (`BelowAskRoot.lean`), `kit_apply`, `kit_shift` (`BelowSafeTicket.lean`) for `kitS env`.

It is not said that the answer is right, and nothing about the time.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Below.Ask

open RangeLIS RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.BelowHalf.Route RangeLIS.Steps
open BlocksSafe (Far Top far_top far_pos)
open BelowSafe (Place Lam)
open Odds (gridN)

variable {σ : Setting} {env : Env}

/-- The changes that a small piece can have before it is asked. -/
def many (env : Env) : ℕ := 4 * env.E + highN env.n

/-- The ends of all waves. -/
def waveB (env : Env) : ℤ := Piece.cap (highN env.n + env.E) (readN env.n) (coordN env.n) + 5 * many env + 3

/-- A ticket for a name. -/
theorem kit_apply (H : Place σ env) {j k : ℕ} (hj : j ≤ many env) (hk : k ≤ many env) {t : TicketI} (ht : TktL env env.E j t) {v : NameI} (hv : NameK env env.E k v) : Own.kitApply σ env t v :=
  BelowTicket.kit_apply H hj hk ht hv

/-- A wave enters a name. -/
theorem kit_shift (H : Place σ env) {j k : ℕ} (hj : j ≤ many env) (hk : k ≤ many env) {g : PieceI} (hg : VerL env env.E j g) {v : NameI} (hv : NameK env env.E k v) {e : Wave} (he : e.Near (waveB env)) :
    Own.kitShift σ env g v e :=
  BelowTicket.kit_shift H hj hk hg hv he

/-- The waves of the small pieces, for all changes that a strand can have. -/
theorem kit_waves (env : Env) {k : ℕ} (hk : k ≤ many env) : Waves (kitS env) (NameK env env.E) (VerL env env.E) (TktL env env.E) (waveB env) k := by
  have r := readN_pos env.n
  have c : (gridN env.n : ℤ) + 1 ≤ waveB env ∧ 1 ≤ waveB env := by unfold waveB Piece.cap Sel.Seed.bound coordN; omega
  rw [show kitS env = Route.OfPiece.kitR Piece.innerK (gridN env.n) (four env.R) env.ws from rfl]
  refine ⟨c.2, fun e hg hv => ?_, fun ht hv => ?_⟩
  · obtain ⟨a, b⟩ := Route.OfPiece.shift_wave hg.1.1 hv e
    exact ⟨a.trans c.1, b.trans c.1⟩
  · obtain ⟨a, b⟩ := Route.OfPiece.apply_wave (n := gridN env.n) (S := four env.R) (ws := env.ws) r ht.1.1 hv
    exact ⟨a.trans (by unfold waveB; omega), b.trans (by unfold waveB; omega)⟩

/-- The ends of the waves are far below the largest number. -/
theorem wave_room (H : Place σ env) : 2 ^ 50 * waveB env ≤ Far σ ∧ 2 ^ 50 * ((highN env.n : ℤ) + many env) ≤ Far σ ∧ 0 ≤ (highN env.n : ℤ) := by
  obtain ⟨l, l1⟩ := H.lin
  have b := H.words.big
  have c := b.cell
  have ro := readN_pos env.n
  have e : ((4 * env.E + highN env.n : ℕ) : ℤ) = 4 * env.E + highN env.n := by push_cast; ring
  have co := Words.coord_ge env.n
  unfold waveB many
  unfold Piece.cap Sel.Seed.bound at *
  exact ⟨by omega, by omega, by omega⟩

/-- **The small pieces of the program have what a route needs for a query.** -/
theorem kit_safe (H : Place σ env) : KitSafe σ (kitS env) (VecK env.n) (NameK env env.E) (VerL env env.E) (TktL env env.E) (waveB env) (highN env.n + many env) (many env) (Own.kitRd σ env) (Own.kitFix σ env)
    (Own.kitApply σ env) (Own.kitShift σ env) where
  rd hk h ht := kit_rd H hk h (by have := far_pos (σ := σ); omega)
  rdN t hk h := (root_rd h.1 t).trans (by omega)
  fix hk h he := kit_fix H hk h (by have := (wave_room H).1; have := he.2; have := far_pos (σ := σ); omega)
  apply hj hk ht hv := kit_apply H hj hk ht hv
  shift hj hk hg hv he := kit_shift H hj hk hg hv he
  waves hk := kit_waves env hk
  room := by obtain ⟨a, b, c⟩ := wave_room H; have := far_pos (σ := σ); have := BlocksSafe.far_big σ; exact ⟨by omega, by omega⟩

/-! ### The three kinds of terms -/

/-- **A query at a leaf.** -/
theorem leaf_ask (H : Place σ env) {k : ℕ} (hk : k < env.E) {x : leafTerms.State} (h : TermSize env k (.leaf x)) (hl : TermLayers env k (.leaf x)) (i j : ℤ) :
    C.RangeLIS.BelowHalf.Frame.Layers.tAsk.Safe σ env (.leaf x) i j (Below.dom σ) (Below.dom σ) := by
  have V := leaf_views H hk h
  obtain ⟨n, -, s⟩ := h
  have R : Space σ (2 * leafH env.n + 2) (bigV env) := space H (by omega) H.words.leaf.2
  have d : (env.ws.length : ℤ) ≤ bigV env := by
    have : 0 ≤ Lam env.n ^ 3 := pow_nonneg (by have := H.lin.2; omega) 3
    unfold bigV; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟩; exact raw_ok R s.near hl.1.layers d V s.table i j
  · rintro _ ⟨⟩
  · rintro _ ⟨⟩
  · rintro _ ⟨⟩

/-- Heights of the grid are far below the ends of the waves. -/
theorem grid_near (env : Env) : 2 * (env.n : ℤ) ≤ gridN env.n ∧ waveN env.n env.E + 2 * gridN env.n ≤ waveB env - 1 ∧ (gridN env.n : ℤ) ≤ waveB env - 1 := by
  have r := readN_pos env.n
  have g : gridN env.n ≤ highN env.n := by
    unfold highN
    have : 1 ≤ DynLIS.CubeOuter.lg (2 * gridN env.n) := by
      by_contra c
      have z : DynLIS.CubeOuter.lg (2 * gridN env.n) = 0 := by omega
      have := (DynLIS.CubeBlock.K3.lg_mono (show 2 ≤ 2 * gridN env.n by unfold gridN; omega))
      rw [z] at this; exact absurd this (by decide)
    calc gridN env.n ≤ 3 * gridN env.n * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ this
  have g1 : 1 ≤ gridN env.n := by unfold gridN; omega
  refine ⟨by unfold gridN; push_cast; omega, ?_, ?_⟩
  · unfold waveN waveB many; push_cast; omega
  · unfold waveB many Piece.cap Sel.Seed.bound coordN; push_cast; omega

theorem grid_pos (env : Env) : (0 : ℤ) ≤ 2 * env.n := by omega

/-- **A query at a low term.** -/
theorem low_ask (H : Place σ env) {k : ℕ} (hk : k < env.E) {L : lowTerms.State} (h : TermSize env k (.low L)) (hl : TermLayers env k (.low L)) {i j : ℤ} (hi : 0 ≤ i) (hij : i ≤ j) (hj : j ≤ 2 * env.n) :
    C.RangeLIS.BelowHalf.Frame.Layers.tAsk.Safe σ env (.low L) i j (Below.dom σ) (Below.dom σ) := by
  obtain ⟨_, _, s⟩ := h
  obtain ⟨m, mk, r, -, -⟩ := hl
  obtain ⟨g1, g2, g3⟩ := grid_near env
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟩
  · rintro _ ⟨⟩
    exact ⟨setup_safe H, low_ask_safe (kit_safe H) (layer_meter env env.E) r (by omega) (by unfold many; omega) (s.l.trans (by omega)) (by rw [s.Y, abs_of_nonneg (show (0 : ℤ) ≤ 2 * env.n from grid_pos env)]; omega)
      (fun E e => ⟨(s.log E e).2.1.trans g2, (s.log E e).2.2.trans g2⟩) (by rw [abs_le]; omega) (by rw [abs_le]; omega)⟩
  · rintro _ ⟨⟩
  · rintro _ ⟨⟩

/-- **A query at a high term.** -/
theorem high_ask (H : Place σ env) {k : ℕ} (hk : k < env.E) {A : highTerms.State} (h : TermSize env k (.high A)) (hl : TermLayers env k (.high A)) {i j : ℤ} (hi : 0 ≤ i) (hij : i ≤ j) (hj : j ≤ 2 * env.n) :
    C.RangeLIS.BelowHalf.Frame.Layers.tAsk.Safe σ env (.high A) i j (Below.dom σ) (Below.dom σ) := by
  obtain ⟨m, mk, r⟩ := hl
  have g1 := (grid_near env).1
  have w := (wave_room H).1; have g3 := (grid_near env).2.2; have p := far_pos (σ := σ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟩
  · rintro _ ⟨⟩
  · rintro _ ⟨⟩; exact setup_safe H
  · rintro _ ⟨⟩
    exact high_ask_safe (kit_safe H) (by unfold many; omega) r (by rw [abs_of_nonneg (show (0 : ℤ) ≤ 2 * env.n from grid_pos env)]; omega) (by rw [abs_of_nonneg hi]; omega) (by rw [abs_of_nonneg (by omega)]; omega)

/-- **A query at an epoch.** -/
theorem epoch_ask (H : Place σ env) {k : ℕ} (hk : k < env.E) {G : Layers.GState} (hG : EpochSize env k G ∧ EpochLayers env k G) {i j : ℤ} (hi : 0 ≤ i) (hij : i ≤ j) (hj : j ≤ 2 * env.n) :
    C.RangeLIS.BelowHalf.Frame.Layers.eAsk.Safe σ env G i j (Below.dom σ) (Below.dom σ) := by
  refine ⟨fun _ _ => filterL_safe σ fun _ _ => trivial, ?_⟩
  rintro _ - e - s hs
  have a := hG.1.terms _ s hs; have b := hG.2 _ s hs
  match s, a, b with
  | .leaf x, a, b => exact leaf_ask H hk a b i j
  | .low x, a, b => exact low_ask H hk a b hi hij hj
  | .high x, a, b => exact high_ask H hk a b hi hij hj

end RangeLIS.Machine.Below.Ask
