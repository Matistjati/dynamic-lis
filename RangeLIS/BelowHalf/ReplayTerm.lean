module

public import RangeLIS.BelowHalf.HighTermLayer
public import RangeLIS.BelowHalf.PieceDLow
public import RangeLIS.BelowHalf.ReplayBuild

/-!
# Range LIS with both operations below `√n`: the contract of a low rectangle of the outer partition

`lowOps E`: the programs of `ReplayDefs.lean` with `T = R ^ 4`, `D = R ^ 3`, pieces of width `T ^ 2`.

**The divider.** Here the divider of the replay is `h = c - 1`, the last start of the term (`⟨.low, -u, c - 1, c, w⟩` in `crossS`, `PartDefs.lean`; `h` is the argument `c` of `Low.build`). Both
lie between every start and every end, since `i ≤ h < c ≤ j`, and this is all that the replay needs (`Low.ask`: `i ≤ c ≤ j`).

* `lowInv`: the invariant. There is nothing about the height of the part below `c`: it is below `512 R ^ 6` at the birth (`TermOk.low`), and one phase changes it by at most one
  (`score_apart`, `low_height`), so it is at most `513 R ^ 6` for the `R ^ 5` phases of an epoch.
* **`lowGood`**: `TermGood` for any tools `M`, with the constant `20000 K ^ 2` and the power `2 e`. No other hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open Steps WaveLIS
open Route (Kit Start Low lowTurn)
open Odds (gridAt gridN between headAt)
open Scale (side)

variable {a c : ℕ} {E : Gear} {M : Tools a c E} {C : Ctx a c} {s t : ℕ} {en : Entry}

/-! ### Programs -/

section Programs

variable {ρ σ γ τ ν : Type} (kit : Env → Kit ρ γ τ ν) (start : Env → Start σ ρ)

def lowBuild (env : Env) (e : Entry) : Steps (Low ρ γ τ ν) :=
  Low.build (kit env) (start env) (Route.four env.R) env.P env.X (2 * env.n) e.term.l e.term.h e.term.w e.pts

def lowEdit (env : Env) (L : Low ρ γ τ ν) (z : Point) (up : Bool) : Steps (Low ρ γ τ ν) := L.push (kit env) (Route.four env.R) (Route.three env.R) z up

def lowAsk (env : Env) (L : Low ρ γ τ ν) (i j : ℤ) : Steps ℤ := L.ask (kit env) i j

end Programs

/-- **The low terms**, for any small pieces and first vectors. -/
def lowOps (E : Gear) : TermOps := ⟨Low E.ρ E.γ E.τ E.ν, lowBuild E.kit E.start, lowEdit E.kit, lowAsk E.kit⟩

/-! ### Heights -/

theorem low_ok (h : Born C s en) : TermOk (strip (C.pts s) 0 (wide C.f)) 256 (side C.n ^ 6) ((side C.n ^ 4) ^ 2) 0 (2 * C.n) (C.pts s) en := by
  obtain ⟨p, hp, he⟩ := h
  exact hp.entry en he

theorem low_view (h : Born C s en) : en.pts = C.view false en.term.l en.term.w s := by rw [(low_ok h).pts, C.view_band]

/-- Two sets of points that differ in at most `k` points of a box have scores that differ by at most `k` there. -/
theorem score_apart {X Y : List Point} (hX : Sorted X) (hY : Sorted Y) {u v : Point} {k : ℕ} (h : Apart u v k X Y) : score X u v ≤ score Y u v + k := by
  obtain ⟨D, hD, e⟩ := realize hX u v
  have h1 := kept_part (Y := Y) (le_refl u) (le_refl v) hD hX
  have h2 := fits_le hY (fits_part (Y := Y) hD)
  unfold Apart at h
  rw [e]
  omega

/-- **The part below the divider stays low.** -/
theorem low_height (hb : Born C s en) (hk : en.term.kind = .low) (hs : s ≤ t) (hE : t ≤ s + side C.n ^ 5) :
    strip (C.view false en.term.l en.term.w t) 0 (wide C.f) en.term.l en.term.h ≤ ((513 * side C.n ^ 6 : ℕ) : ℤ) := by
  have ok := low_ok hb
  have b := ok.bounds
  have h1 := ok.low hk
  have h2 := score_apart (Odds.sorted_gridAt C.n C.f C.zs false t) (Odds.sorted_gridAt C.n C.f C.zs false s)
    (Odds.apart_dates C.legal false hs (0, en.term.l) (wide C.f, en.term.w)).symm
  have h3 : (between C.n C.f C.zs false s t (0, en.term.l) (wide C.f, en.term.w)).length ≤ t - s := by
    unfold between
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_drop, List.length_take]; omega
  have h4 : strip (C.view false en.term.l en.term.w t) 0 (wide C.f) en.term.l en.term.w = score (gridAt C.n C.f C.zs false t) (0, en.term.l) (wide C.f, en.term.w) :=
    score_box ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have h5 := Route.strip_up (C.sorted_view false en.term.l en.term.w t) 0 (wide C.f) en.term.l (b.2.2.2.2.2)
  have h6 : side C.n ^ 5 ≤ side C.n ^ 6 := Scale.E_le_W (Scale.two_le_side C.n)
  have h7 : score (gridAt C.n C.f C.zs false s) (0, en.term.l) (wide C.f, en.term.w) = strip (C.pts s) 0 (wide C.f) en.term.l en.term.w := rfl
  rw [h7] at h2
  rw [h4] at h5
  push_cast at h1 ⊢
  zify at h3 h6 hE
  rw [Nat.cast_sub hs] at h3
  omega

/-- A term that is no leaf has points, so the grid has columns. -/
theorem part_point {Z : List Point} {x₀ x₁ : ℤ} {B S P Q : ℕ} {l r : ℤ} {p : Part} (h : IsPart Z x₀ x₁ B S P Q l r p) : ∀ e ∈ p.entries, e.term.kind ≠ .leaf → Z ≠ [] := by
  induction h with
  | leaf _ h1 _ _ => intro e he hk; rw [List.mem_singleton.1 he, h1] at hk; exact absurd rfl hk
  | node _ h1 _ _ _ _ _ _ _ => rintro e - - rfl; simp [BelowHalf.band] at h1

theorem Born.wide_pos (hb : Born C s en) (hk : en.term.kind = .low) : 0 < wide C.f := by
  obtain ⟨p, hp, he⟩ := hb
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (part_point hp en he (by rw [hk]; exact Kind.noConfusion))
  have := (C.inside s z hz).1; omega

/-! ### The invariant -/

/-- **The invariant of a low term.** -/
structure lowInv (M : Tools a c E) (C : Ctx a c) (s t : ℕ) (en : Entry) (L : (lowOps E).State) (φ : ℕ) : Prop where
  born : Born C s en ∧ en.term.kind = .low
  is : Low.Is (M.inv C) (gridN C.n) (side C.n ^ 4) (side C.n ^ 3) (wide C.f) (2 * C.n) en.term.l en.term.h en.term.w (C.past false t) (C.past true t)
    (C.frames en.term.l en.term.w (((side C.n ^ 4) ^ 2 : ℕ) : ℤ)) (C.frames (2 * C.n - en.term.h) (2 * C.n - en.term.l) (((side C.n ^ 4) ^ 2 : ℕ) : ℤ))
    (C.view false en.term.l en.term.w t) (show Low E.ρ E.γ E.τ E.ν from L)
  size : ∃ g ≤ 25 * side C.n, ((show Low E.ρ E.γ E.τ E.ν from L).fwd.slabs.length = g ∧ (show Low E.ρ E.γ E.τ E.ν from L).rot.slabs.length = g) ∧
    φ = (show Low E.ρ E.γ E.τ E.ν from L).pot (M.u C) (side C.n ^ 4) g ((Route.sweepCost (M.u C) (gridN C.n) g (513 * side C.n ^ 6) + g + M.u C + 2) / side C.n ^ 3 + 1)

/-- The numbers fit. -/
theorem low_fits (M : Tools a c E) (hb : Born C s en) (hk : en.term.kind = .low) :
    Low.Fits (gridN C.n) (side C.n ^ 4) (side C.n ^ 3) (M.u C) (wide C.f) (2 * C.n) en.term.l en.term.h en.term.w := by
  have b := (low_ok hb).bounds
  have cr := (low_ok hb).cross (by rw [hk]; exact Kind.noConfusion)
  have g := C.grid_top
  have R2 := Scale.two_le_side C.n
  exact ⟨⟨⟨hb.wide_pos hk, g.1⟩, ⟨b.1, b.2.1⟩, b.2.2.2.2.2, b.2.2.2.1, g.2⟩, ⟨Nat.one_le_pow _ _ (by omega), (Scale.half_T R2 (Scale.even_side C.n)).2⟩, (M.room C).1⟩

/-- The reflected points below the divider. -/
theorem low_turn (hb : Born C s en) (t : ℕ) : lowTurn (wide C.f) (2 * C.n) en.term.l en.term.h (C.view false en.term.l en.term.w t) =
    C.view true (2 * C.n - en.term.h) (2 * C.n - en.term.l) t := by
  rw [C.view_turn, lowTurn]
  congr 1
  exact box_box (F := ⟨0, wide C.f, en.term.l, en.term.w⟩) (G := ⟨0, wide C.f, en.term.l, en.term.h⟩) ⟨⟨le_rfl, le_rfl⟩, le_rfl, (low_ok hb).bounds.2.2.2.2.2⟩ _

/-- **Every date of the epoch is a day.** -/
theorem low_day (hb : Born C s en) (hk : en.term.kind = .low) (hs : s ≤ t) (hE : t ≤ s + side C.n ^ 5) (ht : t ≤ C.zs.length) :
    Low.Day C.cov (gridN C.n) (side C.n ^ 4) (513 * side C.n ^ 6) (wide C.f) (2 * C.n) en.term.l en.term.h en.term.w (C.past false t) (C.past true t)
      (C.frames en.term.l en.term.w (((side C.n ^ 4) ^ 2 : ℕ) : ℤ)) (C.frames (2 * C.n - en.term.h) (2 * C.n - en.term.l) (((side C.n ^ 4) ^ 2 : ℕ) : ℤ))
      (C.view false en.term.l en.term.w t) := by
  have b := (low_ok hb).bounds
  refine ⟨C.runs false ⟨b.1, by omega, b.2.2.2.1⟩ ht, ?_, low_height hb hk hs hE⟩
  rw [low_turn hb]
  exact C.runs true ⟨by omega, by omega, by omega⟩ ht

/-! ### The contract -/

theorem Tools.low_unit (M : Tools a c E) (C : Ctx a c) : unit (20000 * M.K ^ 2) (2 * M.e) C.n = 20000 * M.u C ^ 2 := by unfold Tools.u unit; ring

/-- **The low terms are right.** -/
theorem lowGood (M : Tools a c E) : TermGood (lowOps E) (lowInv M) .low (20000 * M.K ^ 2) (2 * M.e) where
  build C s en hs hb hk := by
    simp only [lowOps, lowBuild, Route.four_eq]
    have F := low_fits M hb hk
    have W := low_day hb hk le_rfl (Nat.le_add_right _ _) hs
    have p := Scale.two_le_side C.n
    obtain ⟨g, g1, g2, g3, g4, g5⟩ := Low.build_spec (M.good C) (M.begins C) F W (d := (((side C.n ^ 4) ^ 2 : ℕ) : ℤ)) (g' := 25 * side C.n) (by positivity)
      (pieces_le C) fun x y h1 h2 h3 h4 => ⟨⟨⟨h1, h2.le, h3⟩, h4, rfl, rfl⟩, ⟨h1, h2.le, h3⟩, h4, rfl, rfl⟩
    rw [← low_view hb] at g2 g3 g4 g5
    refine ⟨⟨⟨hb, hk⟩, by rw [← low_view hb]; exact g2, g, g1, g3, (g4 _).symm⟩, ?_⟩
    rw [M.low_unit]
    exact g5.trans ((Route.low_prices (M.room C).1 p g1).2.1 _)
  keep C s t en L φ H _ _ h see := by
    refine ⟨H.born, ?_, H.size⟩
    have b := (low_ok H.born.1).bounds
    rw [C.view_idle false h see]
    exact H.is.idle b.2.2.2.2.2 (C.passes false _ h) (C.passes true _ h) see
  edit C s t en L φ H hs hE h see := by
    simp only [lowOps, lowEdit, Route.four_eq, Route.three_eq]
    obtain ⟨hb, hk⟩ := H.born
    obtain ⟨g, g1, g2, rfl⟩ := H.size
    have p := Scale.two_le_side C.n
    obtain ⟨a1, a2, a3⟩ := Low.push_spec (M.good C) (low_fits M hb hk) (low_day hb hk hs hE.le h.le) (low_day hb hk (hs.trans (Nat.le_succ t)) hE h) (C.passes false _ h) (C.passes true _ h)
      (C.view_turns false h see) (C.head_col false h) see H.is g2
    refine ⟨_, ⟨⟨hb, hk⟩, a1, g, g1, a2, rfl⟩, ?_⟩
    rw [M.low_unit]
    exact a3.trans (Nat.add_le_add_left (Route.low_prices (M.room C).1 p g1).1 _)
  ask C s t en L φ H hs ht i j hij := by
    obtain ⟨hb, hk⟩ := H.born
    obtain ⟨g, g1, g2, -⟩ := H.size
    have cr := (low_ok hb).cross (by rw [hk]; exact Kind.noConfusion)
    obtain ⟨h1, h2, h3, h4, h5⟩ := hij
    obtain ⟨a1, a2⟩ := Low.ask_spec (M.good C) (low_fits M hb hk) (C.sorted_view false _ _ t) H.is h1 h2 (by omega) h4
    rw [g2.1] at a2
    refine ⟨a1.trans (score_box (u := (0, en.term.l)) (v := (wide C.f, en.term.w)) ⟨le_rfl, h1⟩ ⟨le_rfl, h4⟩), ?_⟩
    rw [M.low_unit]
    exact a2.trans (Route.low_prices (M.room C).1 (Scale.two_le_side C.n) g1).2.2

end RangeLIS.BelowHalf.Frame
