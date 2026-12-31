module

public import RangeLIS.BelowHalf.SizeHigh
public import RangeLIS.BelowHalf.SizeHighTerm

/-!
# The size of the numbers in the high terms of `rangeLisS`, on every tape

**`HighSize env m k A`**: the state `A` of `highTerms` after `k ≤ m` phases. Everything that it stores is bounded by the grid `gridN n = 64 (n + 2)`, `m`, and the constants of
`SizeHighTerm.lean`:

| Numbers | Bound | Where |
|---|---|---|
| columns and heights of pieces, cells, sources, points, stores, spots | `gridN n` | `FamK`, `RootQ`, `NameQ`, `VerQ` |
| numbers of the sources and names, number of the lines of a family | `gridN n` | `RootQ`, `NameQ`, `VerQ` |
| ages, on both levels | `R ^ 4` | `Duo.Young` |
| tree of the oracle (scores, gains, links, numbers); its coordinates | `highN n`; `2 gridN n + 2` | `RootQ.tree`; `RootQ.snap` |
| tags and values of a vector | `highN n + 2 k` | `RootK`, `Fits.stored` |
| the four stores of a cell | `cap (highN n + m) (readN n) (coordN n) + 10 k` | `Name.After` |
| sites, first argument and name of a cell | `coordN n` | `Name.Sites` |
| range of the table of a name | `6 (coordN n) ^ 3 + 1` | `Table.Slim` |

* **`final_new`**: the birth, `k = 0`. **`final_push`**: one phase, `k + 1`. `final_ask`: a reading.
* `within_ok`: the terms of a right partition are `Within` the grid.

`env.ws` are any words, so this holds on every tape. A policy chooses the phases, and they are arbitrary here, so it holds for every policy. The only hypotheses are the grid: `Env.Wide`,
`Within` for the term, and a height for the phases.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open Steps WaveLIS Route
open DynLIS.CubeOuter (lg)
open Odds (gridN)
open Scale (side)

variable {env : Env} {m k : ℕ}

/-- **The state of a high term after `k` phases**, of at most `m`. -/
def HighSize (env : Env) (m k : ℕ) (A : highTerms.State) : Prop :=
  HighK (VecK env.n) (NameK env m) (VerG env m) (gridN env.n) (gridN env.n) k (four env.R) env.X (2 * env.n) A

/-- The grid is large enough for the last column, and the side is not 0. `startF` makes such an `Env` (`std_wide`). -/
structure Env.Wide (env : Env) : Prop where
  X : env.X + 1 ≤ gridN env.n
  R : 0 < env.R

/-- A term with its span and its points in the grid. -/
structure Within (env : Env) (e : Entry) : Prop where
  sorted : Sorted e.pts
  cols : ∀ z ∈ e.pts, (0 < z.1 ∧ z.1 ≤ env.X) ∧ 0 < z.2 ∧ z.2 ≤ 2 * env.n
  span : 0 ≤ e.term.l ∧ e.term.l ≤ e.term.w ∧ e.term.w ≤ 2 * env.n

theorem std_wide {n Y : ℕ} (hY : Y ≤ 24 * n) (ws : List ℕ) : (Env.std n (side n) Y ws).Wide := ⟨by change Y + 1 ≤ gridN n; unfold gridN; omega, by have := Scale.two_le_side n; change 0 < side n; omega⟩

theorem starts (env : Env) : Starts (VecK env.n) (gridN env.n) (gridN env.n) (startS env) := fun _ _ _ h1 h2 h3 => starts_new h1 h2 h3

/-- A term of the partition of a snapshot in the grid. -/
theorem within_ok {H : ℤ → ℤ → ℤ} {B S P : ℕ} {Z : List Point} {e : Entry} (h : TermOk H B S P 0 (2 * env.n) Z e) (hs : Sorted Z)
    (hZ : ∀ z ∈ Z, (0 < z.1 ∧ z.1 ≤ env.X) ∧ 0 < z.2 ∧ z.2 ≤ 2 * env.n) : Within env e := by
  obtain ⟨a, b, c, d, f, g⟩ := h.bounds
  exact ⟨by rw [h.pts]; exact sorted_band hs _ _, fun z hz => hZ z (by rw [h.pts] at hz; exact (mem_band.1 hz).1), a, f.trans c, d⟩

theorem four_pos {R : ℕ} (h : 0 < R) : 0 < four R := by rw [four_eq]; positivity

theorem grid_two (n : ℕ) : 2 * n + 1 ≤ gridN n := by unfold gridN; omega

/-- **The birth**, for any random words. -/
theorem final_new (hW : env.Wide) {e : Entry} (he : Within env e) (m : ℕ) :
    HighSize env m 0 (highTerms.build env e).val := by
  have g := grid_two env.n
  have x := hW.X
  obtain ⟨s1, s2, s3⟩ := he.span
  have box : InBox (gridN env.n) 0 env.X e.pts := ⟨he.sorted, fun z hz => by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := he.cols z hz; exact ⟨a1.le, a2, by rw [abs_le]; omega⟩⟩
  have few : e.pts.length ≤ gridN env.n := by have := box.length; omega
  refine high_new (term_meter env m) (starts env) (four_pos hW.R) env.R env.P ⟨by omega, by positivity, box, fun z hz => ?_⟩ (by omega) few (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    (by rw [abs_le]; omega) (by rw [abs_le]; omega) fun ps hp => ?_
  · obtain ⟨-, a3, a4⟩ := he.cols z hz; rw [abs_le]; omega
  · rw [(layersS_spec he.sorted _).2] at hp
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hp
    have mem := fun (p : Point) (h : p ∈ layer env.B (DynLIS.lis (e.pts.map Prod.snd)) e.pts (1 + w % DynLIS.lis (e.pts.map Prod.snd))) => (mem_layer.1 h).2.1
    refine ⟨(layer_anti he.sorted _).imp fun h => h.1, ⟨?_, fun p h => ?_⟩, fun p h => ?_⟩
    · unfold layer
      split_ifs
      · rw [List.length_reverse]; exact (List.length_filter_le _ _).trans few
      · exact Nat.zero_le _
    · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := he.cols p (mem p h); rw [abs_le, abs_le]; omega
    · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := he.cols p (mem p h); rw [abs_le, abs_le]; omega

/-- **One phase**, at any point with a height in the grid, right or wrong. -/
theorem final_push (hW : env.Wide) {A : highTerms.State} (h : HighSize env m k A) (hk : k + 1 ≤ m)
    {z : Point} (hz : 0 < z.2 ∧ z.2 ≤ 2 * env.n) (up : Bool) : HighSize env m (k + 1) (highTerms.edit env A z up).val :=
  high_push (term_meter env m) (four_pos hW.R) h hk ⟨by have := grid_two env.n; rw [abs_le]; omega, by have := grid_two env.n; simp only [turnP]; rw [abs_le]; omega⟩ up

/-- **A reading of a high term.** -/
theorem final_ask {A : highTerms.State} (h : HighSize env m k A) (i j : ℤ) : |(highTerms.ask env A i j).val| ≤ 2 * (highN env.n + k) :=
  Route.high_ask (K := kitS env) (fun t hr => root_rd hr.1 t) (by positivity) h i j

end RangeLIS.BelowHalf.Frame
