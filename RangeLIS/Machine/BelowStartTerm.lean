import RangeLIS.Machine.BelowStartHigh
import RangeLIS.Machine.BelowStartKit

/-!
# A new term of the partition fits into words

`term_build_of`: `tBuild` for a leaf, a low and a high term, in any state of the epoch (`Seated`: the term lies in the grid and has at most `n` points).

* leaf: `leaf_build`. High: the layers (`layers_safe`), then two routes for each (`high_safe`). Low: two routes and a capture (`low_safe`).
* `start_ok`: the oracles and first vectors. `Place.numbers`: the numbers `gridN n`, `R ^ 4`.

The capture of a low term moves the vectors, so it needs `KitSafe` (`BelowAskKit.lean`): tickets and waves at the names of the small pieces are safe. That is a hypothesis here; `BelowStartEpoch.lean` puts it in.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1100

namespace RangeLIS.Machine.BelowStart

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.BelowHalf.Route WaveLIS
open BlocksSafe (Far far_pos)
open BelowSafe (Span Ready)
open Odds (gridN)

variable {σ : Setting} {env : Env}

/-- The numbers of the small pieces. -/
theorem Place.numbers (P : Place σ env) : C.RangeLIS.BelowHalf.Odds.gridN.Safe σ env.n ∧ C.RangeLIS.BelowHalf.Route.four.Safe σ env.R ∧ ((env.R * env.R : ℕ) : ℤ) ≤ Far σ ∧ ((four env.R : ℕ) : ℤ) ≤ Far σ := by
  have s := P.side
  have p := far_pos (σ := σ)
  have e : RangeLIS.BelowHalf.Scale.powT env.R = four env.R := by unfold RangeLIS.BelowHalf.Scale.powT four; ring
  have sm : ∀ {a : ℕ}, a ≤ 2 ^ 9 * (128 * (env.n + 2)) → (a : ℤ) ≤ Far σ := fun h => P.small (h.trans (by omega))
  have f : ∀ {a : ℕ}, a ≤ 2 ^ 9 * (128 * (env.n + 2)) → σ.fits (a : ℤ) = true := fun h => nat_fit (by have := sm h; omega)
  have t : env.R * env.R * env.R ≤ four env.R := Nat.le_mul_of_pos_right _ s.2.2.2
  rw [e] at s
  have four' : env.R * env.R * env.R * env.R ≤ 2 ^ 9 * env.n := s.1
  exact ⟨⟨f (by omega), f (by omega)⟩, ⟨f (by omega), f (by omega), f (by omega)⟩, sm (by omega), sm (by omega)⟩

/-- A room for the oracle of a term. -/
theorem snap_room (P : Place σ env) : ∃ B : ℤ, BlocksSafe.Room σ B 0 ∧ 2 * (gridN env.n : ℤ) + 2 ≤ B ∧ ((gridN env.n + 2 * gridN env.n : ℕ) : ℤ) * (gridN env.n + 2) ≤ B := by
  have g : (gridN env.n : ℤ) = 64 * ((env.n : ℤ) + 2) := by unfold gridN; push_cast; ring
  have x0 : 0 ≤ (env.n : ℤ) := Int.natCast_nonneg _
  refine ⟨2 ^ 14 * ((env.n : ℤ) + 2) ^ 2, P.room (b := 2 ^ 14) (a := 0) (i := 2) (j := 0) ?_ le_rfl le_rfl (by simp) (by norm_num) (by norm_num) le_rfl (by norm_num), ?_, ?_⟩
  · have : (1 : ℤ) ≤ ((env.n : ℤ) + 2) ^ 2 := one_le_pow₀ (by omega)
    omega
  · rw [g]; nlinarith
  · push_cast; rw [g]; nlinarith

/-- **The oracles and the first vectors of a term.** -/
theorem start_ok (P : Place σ env) : StartOk (startS env) (gridN env.n) (gridN env.n) (Own.startBuild σ env) (Own.startRoot σ env) := by
  have p := far_pos (σ := σ)
  have sm := P.small (a := gridN env.n) (by unfold gridN; omega)
  obtain ⟨B, r, b1, b2⟩ := snap_room P
  refine ⟨fun {ps Z} h1 h2 _ _ _ => ?_, fun {ps Z hi} h0 h1 h2 i q x _ hq _ _ _ _ _ => vec_start (Wd.of ((h1.2 q hq).2.trans sm)) (Wd.of (h0.trans sm))⟩
  exact BlocksSafe.snap_build (C := gridN env.n) (m := gridN env.n) (s := gridN env.n) r (Int.natCast_nonneg _) le_rfl h1.2 h2.2 h1.1 h2.1 b1 b2 trivial trivial

/-- What a term has in the grid, with room for one more column. -/
theorem seat_site (hW : env.Wide) {e : Entry} (he : Within env e) : Site (gridN env.n) env.X (2 * env.n) e.pts ∧ e.pts.length ≤ gridN env.n ∧ |e.term.l| ≤ gridN env.n ∧ |e.term.w| ≤ gridN env.n ∧
    |2 * (env.n : ℤ) - e.term.l| ≤ gridN env.n ∧ |2 * (env.n : ℤ) - e.term.w| ≤ gridN env.n ∧ (env.X : ℤ) + 1 ≤ gridN env.n ∧ |2 * (env.n : ℤ)| ≤ gridN env.n := by
  have g := grid_two env.n
  have x := hW.X
  obtain ⟨s1, s2, s3⟩ := he.span
  have box : Route.InBox (gridN env.n) 0 env.X e.pts := ⟨he.sorted, fun z hz => by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := he.cols z hz; exact ⟨a1.le, a2, by rw [abs_le]; omega⟩⟩
  exact ⟨⟨by omega, by positivity, box, fun z hz => by obtain ⟨-, a3, a4⟩ := he.cols z hz; rw [abs_le]; omega⟩, by have := box.length; omega, by rw [abs_le]; omega, by rw [abs_le]; omega, by rw [abs_le]; omega,
    by rw [abs_le]; omega, by omega, by rw [abs_le]; omega⟩

/-- The layers of a high term, as marks. -/
theorem layers_marked (hW : env.Wide) {e : Entry} (he : Within env e) (few : e.pts.length ≤ gridN env.n) : ∀ ps ∈ (layersS env.B env.ws e.pts).val.2, Marked (gridN env.n) env.X (2 * env.n) (gridN env.n) ps := by
  intro ps hp
  rw [(layersS_spec he.sorted _).2] at hp
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hp
  have g := grid_two env.n
  have x := hW.X
  have mem := fun (p : Point) (h : p ∈ layer env.B (DynLIS.lis (e.pts.map Prod.snd)) e.pts (1 + w % DynLIS.lis (e.pts.map Prod.snd))) => (mem_layer.1 h).2.1
  refine ⟨(layer_anti he.sorted _).imp fun h => h.1, ⟨?_, fun p h => ?_⟩, fun p h => ?_⟩
  · unfold layer
    split_ifs
    · rw [List.length_reverse]; exact (List.length_filter_le _ _).trans few
    · exact Nat.zero_le _
  all_goals
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := he.cols p (mem p h)
    rw [abs_le, abs_le]; omega

/-- **A new term.** -/
theorem term_build_of (H : BelowSafe.Place σ env) {b : ℤ} {M : ℕ} (S : Span σ (gridN env.n) b env.E) (hM : env.E + (highN env.n + env.E) ≤ M)
    (A : ∃ V, Below.Ask.KitSafe σ (kitS env) (VecK env.n) (NameK env env.E) (VerL env env.E) (TktL env env.E) b V M (Own.kitRd σ env) (Own.kitFix σ env) (Own.kitApply σ env) (Own.kitShift σ env))
    {l : Entry} (hs : Seated env l) : C.RangeLIS.BelowHalf.Frame.Layers.tBuild.Safe σ env l (Below.dom σ) (Below.dom σ) := by
  have P := H.start
  have p := far_pos (σ := σ)
  have hW := P.large
  have g := grid_leaf env.n
  have g2 := grid_two env.n
  have x := hW.wide.X
  obtain ⟨n1, n2, n3, n4⟩ := P.numbers
  have ks : Own.kitSetup σ env := ⟨n1, n2⟩
  have pe : ((env.P : ℕ) : ℤ) ≤ Far σ := P.small (by have := P.pars; omega)
  have r1 := P.small (a := gridN env.n) (by unfold gridN; omega)
  have two : σ.fits (2 * (env.n : ℤ)) = true := wd_fit (by have := P.small (a := 2 * env.n) (by omega); push_cast at this; rw [abs_le]; omega)
  have B : Builds (VecK env.n) (gridN env.n) (gridN env.n) env.E (Own.kitBuild σ env) := fun h1 h2 h3 => kit_build H h1 h2 h3
  have Mt := layer_meter env env.E
  obtain ⟨s1, s2, s3⟩ := hs.within.span
  obtain ⟨si, few, l0, w0, l1, w1, x1, y0⟩ := seat_site hW.wide hs.within
  refine ⟨fun k => ⟨ks, n1, n2, two, ?_⟩, fun k => ?_, fun _ => ks, fun _ => n1, fun _ => two, ?_, fun k => ?_⟩
  · have Rk : Ready σ (kitS env) (VecK env.n) (NameK env env.E) (VerL env env.E) (TktL env env.E) (gridN env.n) b (gridN env.n) env.E M (Own.kitRd σ env) (Own.kitFix σ env) (Own.kitBuild σ env) (fun _ _ _ => True)
        (Own.kitApply σ env) (Own.kitShift σ env) := ⟨Mt, by omega, A, B, fun _ _ _ _ _ => trivial⟩
    have h := hs.mid.1
    exact low_safe (raw := Own.kitRaw σ env) Rk S (starts env) (start_ok P) r1 (by omega) (V := highN env.n + env.E) (fun t h => vec_top t h) hM n4 pe si (Int.natCast_nonneg _) x1 y0 few l0 w0 (by rw [abs_le]; omega) (by rw [abs_le]; omega) l1
  · refine layers_safe P.bins.2 (m := env.n) P.words.2 hs.few ?_ fun z hz => ?_
    · have := P.near (c := 1) (k := 2) (by norm_num) (by norm_num); nlinarith [Int.natCast_nonneg env.n]
    · have := hs.within.cols z hz; have := P.small (a := 2 * env.n) (by omega); push_cast at this; rw [abs_le]; omega
  · rintro k _ rfl
    exact high_safe (raw := Own.kitRaw σ env) S B Mt (starts env) (start_ok P) r1 n3 pe si (Int.natCast_nonneg _) x1 y0 few l0 w0 l1 w1 (layers_marked hW.wide hs.within few)
  · refine leaf_build P (by rw [abs_le]; omega) (by rw [abs_le]; omega) (fun z hz => ?_) (hs.few.trans (by omega))
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hs.within.cols z hz
    rw [abs_le, abs_le]; omega

end RangeLIS.Machine.BelowStart
