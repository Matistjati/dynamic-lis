import RangeLIS.Machine.BelowRouteTop
import RangeLIS.Machine.BelowSafeLowKit
import RangeLIS.Machine.BelowStartKit
import RangeLIS.Machine.BelowAskTop

/-!
# The conditions of an assignment, 5: one phase at an epoch

`ePush_safe`: a point comes to an epoch or goes, and every number of `ePush` fits. This is the theorem for the frame (clock, jobs, switch of an epoch).
Hypotheses: the place (`BelowPlace.lean`), and that the epoch has the numbers of the size theorems (`EpochSize`, `EpochLayers`) after `k` of its `env.E` phases; both hold for every tape (`SizeMain.lean`, `SizeLayersRun.lean`).
It uses `kit_event`, `leaf_term` (`BelowSafeLowKit.lean`), `kit_build` (`BelowStartKit.lean`) and `kit_safe` (`BelowAskTop.lean`).

* `kit_ready`: the small pieces of the program keep what a route needs. `term_edit_safe`: one phase at one term of the partition.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowSafe

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.BelowHalf.Route WaveLIS
open BlocksSafe (Far far_pos)
open BelowStart (wd_fit)
open Below.Ask (many waveB)
open Odds (gridN)
open Scale (side)

variable {σ : Setting} {env : Env} {k : ℕ}

/-- The span of the routes of the program. -/
theorem Place.span (H : Place σ env) : Span σ (gridN env.n) (waveB env) env.E := by
  have l := H.lin; have w := H.words
  have g := w.big.grid; have c := w.big.cell; have p := w.big.par
  have r := readN_pos env.n
  have co := Words.coord_ge env.n
  have cp : coordN env.n ≤ Piece.cap (highN env.n + env.E) (readN env.n) (coordN env.n) := by unfold Piece.cap Sel.Seed.bound; omega
  have e : ((4 * env.E + highN env.n : ℕ) : ℤ) = many env := rfl
  rw [e] at c
  exact ⟨by omega, by unfold waveB; omega, by unfold waveB; omega, by omega⟩

/-- **The small pieces of the program keep what a route needs.** -/
theorem kit_ready (H : Place σ env) : Ready σ (kitS env) (VecK env.n) (NameK env env.E) (VerL env env.E) (TktL env env.E) (gridN env.n) (waveB env) (gridN env.n) env.E (many env)
    (Own.kitRd σ env) (Own.kitFix σ env) (Own.kitBuild σ env) (Own.kitEdit σ env) (Own.kitApply σ env) (Own.kitShift σ env) where
  meter := layer_meter env env.E
  le := by unfold many; omega
  kit := ⟨_, Below.Ask.kit_safe H⟩
  build hF hl hi := BelowStart.kit_build H hF hl hi
  edit up hk hg h1 h2 := kit_event H.start hk hg h1 h2 up

/-- **One phase at one term of the partition.** -/
theorem term_edit_safe (H : Place σ env) (hk : k + 1 ≤ env.E) {z : Point} (hz : OnGrid env z) (up : Bool) {s : Layers.TState} (h : TermSize env k s) (hl : TermLayers env k s) :
    C.RangeLIS.BelowHalf.Frame.Layers.tEdit.Safe σ env s z up σ.Half σ.Half := by
  have R := kit_ready H
  have S := H.span
  have setup := Below.Ask.setup_safe H
  have g := grid_two env.n
  have L := H.large
  have l := H.lin; have big := H.words.big.par
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := id hz
  have hX : |(env.X : ℤ)| ≤ gridN env.n := by have := L.wide.X; rw [abs_le]; omega
  have hY : |2 * (env.n : ℤ)| ≤ gridN env.n := by rw [abs_le]; omega
  have seen : Seen (gridN env.n) env.X (2 * env.n) z := by
    have := L.wide.X
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> (try simp only [turnP]) <;> rw [abs_le] <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro x rfl; exact leaf_term H.start hk h hl hz up
  · rintro x rfl
    obtain ⟨i, hi, a⟩ := h
    obtain ⟨j, hj, r, eX, eY⟩ := hl
    have ages : ∀ {F : Route.Family Root PieceI NameI}, F.Ages i → Old σ F.slabs := fun q s hs => by have := q s hs; have := big.2; omega
    have at' : LowAt σ (VecK env.n) (NameK env env.E) (VerL env env.E) (TktL env env.E) (gridN env.n) (gridN env.n) (highN env.n + env.E) env.E j x :=
      ⟨r, by rw [eX]; exact hX, by rw [eY]; exact hY, a.l, a.c, by have := a.count; omega, ages a.ages.1, ages a.ages.2⟩
    exact ⟨setup, setup.2, ⟨setup.2.1, setup.2.2.1⟩,
      low_push_safe R S (by omega) (fun t h => vec_top t h) (by unfold many; omega) (by have := H.words.four; omega) _ at' (by rw [eX, eY]; exact seen) up⟩
  · intro x _; exact setup
  · intro x _; exact setup.2
  · rintro x rfl
    obtain ⟨j, hj, r⟩ := hl
    exact high_push_safe R S (by omega) (by have := H.words.four; omega) hX hY r seen up

/-- **One phase at an epoch.** -/
theorem ePush_safe (H : Place σ env) (hk : k + 1 ≤ env.E) {z : Point} (hz : OnGrid env z) (up : Bool) {G : Layers.EState} (h : EpochSize env k G) (hl : EpochLayers env k G) :
    C.RangeLIS.BelowHalf.Frame.Layers.ePush.Safe σ env G z up (Below.dom σ) (Below.dom σ) := by
  obtain ⟨Z, Q, sp⟩ := h.part.shape
  have i := (incidentS_spec sp z.2 (Account.heights_lt env.n)).1
  have nd : ((incidentS z.2 G.part).val.map Entry.id).Nodup := by
    rw [i]
    exact (List.filter_sublist.map Entry.id).nodup (by rw [h.part.nums]; exact List.nodup_range')
  refine ⟨?_, ?_⟩
  · rintro x -
    exact ⟨fun _ => True, trivial, fun _ _ => by repeat' first | constructor | (intros; trivial)⟩
  · rintro x rfl
    refine ⟨fun e z' _ es A => e = env ∧ z' = z ∧ (es.map Entry.id).Nodup ∧ ∀ i s, i ∈ es.map Entry.id → A.getD i none = some s → TermSize env k s ∧ TermLayers env k s,
      ⟨rfl, rfl, nd, fun i s _ q => ⟨h.terms i s q, hl i s q⟩⟩, ?_⟩
    rintro e z' up es A ⟨rfl, rfl, nd, hA⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro x xs rfl -
      exact ⟨rfl, rfl, (List.nodup_cons.1 nd).2, fun i s m => hA i s (List.mem_cons_of_mem _ m)⟩
    · rintro x xs rfl s q
      obtain ⟨a, b⟩ := hA x.id s (by simp) q
      exact fun _ _ _ => term_edit_safe H hk hz up a b
    · rintro x xs rfl s q s' rfl A' rfl
      obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
      refine ⟨rfl, rfl, n2, fun i s' m q' => hA i s' (List.mem_cons_of_mem _ m) ?_⟩
      have hi : x.id ≠ i := fun e => n1 (e ▸ m)
      rw [val_writeA, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, if_neg hi, ← Array.getD_eq_getD_getElem?] at q'
      exact q'

end RangeLIS.Machine.BelowSafe
