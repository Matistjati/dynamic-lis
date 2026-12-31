import RangeLIS.PaperText.LSizeInside
import RangeLIS.PaperText.LSmallTerm
import RangeLIS.PaperText.LSmallWords
import RangeLIS.PaperText.FSmallClose

/-!
# From the conditions to the list `Num`

`VerQ`, `TktQ`: a version of a piece and a ticket after at most `k` events, with the structures `innerT`; `countsT`: the small piece `smallT` keeps them (`pieceT_sizes` with `sizedRoutes`).  Then one theorem for each type of the list, as in `FSmallClose.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.All
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame
open RangeLIS.BelowHalf.Piece (Aged)
open RangeLIS.BelowHalf.Odds (gridN)
open RangeLIS.BelowHalf.Words (Big Room Deep snap_of vec_of spot_of inst_of table_of index_of mask_of getD_of coord_ge term_of part_of flat_leaves)
open DynLIS.CubeOuter (lg)

/-- A version of a small piece after at most `k` events, of at most `m`. -/
abbrev VerQ (env : Env) (m k : ℕ) (g : VerT) : Prop := VerV innerT (Legs env.n) (Aged (gridN env.n) (gridN env.n)) env m k g

/-- A ticket. -/
abbrev TktQ (env : Env) (m k : ℕ) (t : TktT) : Prop := TktV innerT (Legs env.n) (Aged (gridN env.n) (gridN env.n)) env m k t

/-- **The small piece of the text keeps the sizes.** -/
theorem countsT (env : Env) (m : ℕ) : Counts smallT env m (NameST env.n m) (VerQ env m) (TktQ env m) :=
  let h := pieceT_sizes (sizedRoutes env m)
  ⟨h.1, h.2⟩

variable {env : Env} {m k : ℕ} {B : ℤ} (r : Enough env m B)
include r

theorem ver_ofN (hk : k ≤ 4 * lift env.n m + highN env.n) {g : VerT} (h : VerQ env m k g) : Small.ver B g := by
  have b := r.big
  have g' := b.grid; have c := b.coord; have d := coord_ge env.n
  have ml : m ≤ lift env.n m := Nat.le_add_right _ _
  obtain ⟨F, e, hF⟩ := h.spot
  have sz : (g.roots.size : ℤ) ≤ gridN env.n := by exact_mod_cast h.size
  refine ⟨spot_of e hF b.par.1 (by omega) r.room.four (by omega : (gridN env.n : ℤ) ≤ B) (by omega) r.room.ws, fun p hp => ?_, fun x hx => ⟨(h.roots x hx).1.trans (by omega), twin_of b (by omega) (h.roots x hx).2⟩,
    inst_of h.near (fun i x e => index_of b.inner hk (h.aged.birth i x e)) (by omega) b.slim, table_of h.held.slim (fun i G e => index_of b.inner hk (h.aged.geo i G e)) (by omega) b.slim⟩
  obtain ⟨p1, p2, p3⟩ := hF.2.2.2.2.1.2 p hp
  have := hF.1; have := hF.2.1
  exact ⟨by rw [abs_le]; omega, p3.trans (by omega)⟩

theorem ticket_ofN (hk : k ≤ 4 * lift env.n m + highN env.n) {t : TktT} (h : TktQ env m k t) : Small.ticket B t := by
  have b := r.big
  have g' := b.grid; have c := b.coord; have d := coord_ge env.n
  have h1 := h.held
  refine ⟨ver_ofN r hk h.old, table_of h1.old.slim (fun i G e => index_of b.inner hk (h.before.geo i G e)) (by omega) b.slim, table_of h1.new.slim (fun i G e => index_of b.inner hk (h.after.geo i G e)) (by omega) b.slim, fun x hx =>
    ⟨⟨(h1.num x hx).trans (by have := b.slim; omega), term_of (h1.term x hx) (by omega), fun p hp => ⟨(h1.pts x hx p hp).1.trans (by omega), (h1.pts x hx p hp).2.trans (by omega)⟩⟩, ?_⟩⟩
  have m := h1.masks x hx
  have ok : ∀ {D : Store.Mask}, D.In (gridN env.n) (coordN env.n + gridN env.n + 1) → Words.mask B D := fun h => mask_of h (by omega) (by omega) (by omega)
  revert m
  cases x.2 with
  | short D => exact fun m => ok m
  | high Ds =>
    intro m D hD
    obtain ⟨j, e⟩ := getD_of hD
    have := m j D e
    cases D with
    | one D => exact ok this
    | two D => exact ok this

/-! ### Routes -/

theorem cell_ofN (hk : k ≤ 4 * lift env.n m + highN env.n) {c : TCell Twin VerT NmP} (h : CellS (ProfS env.n) (NameST env.n m) (VerQ env m) (gridN env.n) k c) : Num.cell B c := by
  have g := r.big.grid
  exact ⟨h.1.1.trans (by omega), h.1.2.trans (by omega), ver_ofN r hk h.2.1, twin_of r.big hk h.2.2.1, nameT_of r.big hk h.2.2.2⟩

theorem route_ofN (hk : k ≤ m) {R : TRoute Twin VerT NmP} (h : RouteS (ProfS env.n) (NameST env.n m) (VerQ env m) (gridN env.n) (gridN env.n) k R) : Num.route B R := by
  have g := r.big.grid
  have g3 := coord_ge env.n
  have ml : m ≤ lift env.n m := Nat.le_add_right _ _
  have par := r.big.par.2
  have hk' : k ≤ 4 * lift env.n m + highN env.n := by omega
  refine ⟨fun p hp => ?_, fun l hl => ?_⟩
  · obtain ⟨⟨a1, a2, a3⟩, v, age, f⟩ := h.pieces p hp
    have dp := f.depth a1 a3
    have l := lg_self (x := (2 * (gridN env.n : ℤ)).toNat) (by omega)
    refine ⟨by rw [abs_le]; omega, by rw [abs_le]; omega, ver_ofN r hk' v, by omega, by rw [f.1, abs_le]; omega, by rw [f.2.1, abs_le]; omega, by omega, fun o ho y hy => ?_⟩
    have := flat_leaves _ f.2.2.1 o ho y hy
    omega
  · obtain ⟨a, b, c, d⟩ := h.lines l hl
    exact ⟨by omega, ⟨b.1.trans (by omega), b.2.trans (by omega)⟩, fun x hx => cell_ofN r hk' (c x hx), twin_of r.big hk' d⟩

/-! ### The outer rectangles -/

theorem high_ofN (hk : k ≤ m) {s : (highA smallT).State} (h : HighN smallT env (NameST env.n m) (VerQ env m) k s) : Num.high B s := by
  have g := r.big.grid; have t := grid_two env.n
  obtain ⟨⟨l, w⟩, rows⟩ := s
  obtain ⟨⟨a, b⟩, c⟩ := h
  dsimp only at a b
  exact ⟨⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩, fun p hp => ⟨route_ofN r hk (c p hp).1, route_ofN r hk (c p hp).2⟩⟩

theorem data_half {D : LowData} (h : DataS (halfE env) D) : Small.data B D := by
  have g := r.big.grid; have t := grid_two env.n; have x := r.room.X; have f := r.room.four
  have h1 : 0 ≤ D.x₁ ∧ D.x₁ ≤ 2 * env.n := h.x₁; have h2 : 0 ≤ D.μ ∧ D.μ ≤ 2 * env.n := h.μ; have h3 : 0 ≤ D.z₂ ∧ D.z₂ ≤ 2 * env.n := h.z₂; have hn : D.n = 2 * env.n := h.n
  have hX : D.X = ((env.X / 2 : ℕ) : ℤ) := h.X; push_cast at hX
  have hS : D.S = Route.four env.R := h.S; have hG : D.G = env.R * env.R * env.R := h.G
  have path : ∀ {L}, SlabIn ((env.X / 2 : ℕ) : ℤ) L → Words.pt B L := fun ⟨a, b, c⟩ => by push_cast at c; exact ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩
  refine ⟨by rw [abs_le]; omega, by rw [abs_le]; omega, by rw [abs_le]; omega, by rw [abs_le]; omega, by rw [abs_le]; omega, by rw [hS]; exact f, ?_, fun L hL => path (h.pathF L hL), fun L hL => path (h.pathB L hL)⟩
  have : env.R * env.R * env.R ≤ Route.four env.R := by
    rw [Route.four_eq]
    rcases Nat.eq_zero_or_pos env.R with h | h
    · simp [h]
    · calc env.R * env.R * env.R = env.R ^ 3 := by ring
        _ ≤ env.R ^ 4 := Nat.pow_le_pow_right h (by norm_num)
  rw [hG]; exact le_trans (by exact_mod_cast this) f

theorem low_ofN (hk : k ≤ m) {s : (lowA smallT).State} (h : LowN smallT env m (NameST env.n m) (VerQ env m) (TktQ env m) k s) : Num.low B s := by
  have g := r.big.grid; have w := r.big.wave
  have ml : m ≤ lift env.n m := Nat.le_add_right _ _
  have par := r.big.par.2; have ht := high_twin env.n; have l := lift_eq env.n m
  obtain ⟨hD, hL⟩ := h
  have hL : RunsG env (ProfS env.n) (NameST env.n m) (VerQ env m) (TktQ env m) m k s.2 := ⟨hL.fwd, hL.bwd, hL.saved, hL.log, hL.count⟩
  refine ⟨data_half r hD, route_ofN r hk hL.fwd, route_ofN r hk hL.bwd, fun s hs => ?_, fun e he => ?_, ?_⟩
  · obtain ⟨a, b⟩ := hL.saved s hs
    have big : 2 * m + twinN env.n ≤ 4 * lift env.n m + highN env.n := by omega
    exact ⟨a.trans (by omega), fun c hc => cell_ofN r big (b.1 c hc), twin_of r.big big b.2⟩
  · obtain ⟨⟨a, b⟩, c⟩ := hL.log e he
    refine ⟨⟨a.1.trans w, a.2.trans w⟩, b.trans (by omega), fun t ht => ?_⟩
    obtain ⟨⟨u, v⟩, x, y⟩ := c t ht
    exact ⟨u.trans (by omega), v.trans (by omega), ver_ofN r (by omega) x, ticket_ofN r (by omega) y⟩
  · have := hL.count; change (s.2.count : ℤ) ≤ B; omega

end RangeLIS.PaperText.Below.All
