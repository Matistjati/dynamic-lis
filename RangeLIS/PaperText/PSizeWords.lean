import RangeLIS.PaperText.PSizeKit
import RangeLIS.PaperText.LSmallClose
import RangeLIS.PaperText.USizeSpec

/-!
# From the conditions of `PSizeKit.lean` to the lists, for the outer rectangles with a free `S`

As `LSmallClose.lean`, with `VerU`, `TktU` in the place of `VerQ`, `TktQ`.

* `EnoughU env m B`: what the bound `B` has to satisfy: the library's `Big` for `m` events, and `S` and the random numbers.  **`enoughU`**: `(n+2)^37` is enough, for all that a term is told (`Given`, `USizeSpec.lean`) and `m = env.E`.
* `ver_ofU`, `ticket_ofU`, `cell_ofU`, **`route_ofU`**: a version, a ticket, a cell and a route satisfy the lists `Small.ver`, `Small.ticket`, `Num.cell`, `Num.route`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.PaperText.Below.All
open RangeLIS.BelowHalf.Odds (gridN)
open RangeLIS.BelowHalf.Words (Big Deep spot_of inst_of table_of index_of mask_of getD_of coord_ge term_of flat_leaves)
open DynLIS.CubeOuter (lg)

/-! ### The bound -/

theorem big_mono {n E : ℕ} {B B' : ℤ} (h : Big n E B) (hB : B ≤ B') : Big n E B' :=
  ⟨h.slim.trans hB, h.cell.trans hB, h.wave.trans hB, ⟨h.par.1.trans hB, h.par.2.trans hB⟩, ⟨h.inner.1.trans hB, h.inner.2.trans hB⟩⟩

/-- `big_text` of the library, for any number `E` of events in an epoch up to `2^9 n`. -/
theorem big_free {n E : ℕ} (hn : 1 ≤ n) (hE : E ≤ 2 ^ 9 * n) : Big n (lift n E) (2 ^ 64 * ((n : ℤ) + 2) ^ 5) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, b12, -⟩ := Frame.bounds hn (Nat.zero_le (24 * n)) []
  have e : (E : ℤ) ≤ 2 ^ 9 * n := by exact_mod_cast hE
  have g : (gridN n : ℤ) = 64 * (n + 2) := by unfold gridN; push_cast; ring
  have t := twin_le n
  have hh := Frame.highN_le n
  have ht := high_twin n
  have l : (lift n E : ℤ) = E + twinN n - highN n := by have := lift_eq n E; omega
  have r : readN n ≤ 10737418240000 * ((n : ℤ) + 2) ^ 5 := by
    refine (Frame.base_le (B := gridN n) le_rfl le_rfl (by unfold gridN; omega)).trans (le_of_eq ?_)
    rw [g]; ring
  have co : coordN n = 128 * ((n : ℤ) + 2) + 2 := by unfold coordN; rw [g]; ring
  obtain ⟨x, hx⟩ : ∃ x : ℤ, x = (n : ℤ) + 2 := ⟨_, rfl⟩
  have x3 : (3 : ℤ) ≤ x := by omega
  rw [← hx] at g t hh r co b12 ⊢
  have p2 : x ≤ x ^ 2 := by nlinarith
  have p5 : x ^ 2 ≤ x ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h0 : (0 : ℤ) ≤ highN n := Int.natCast_nonneg _
  have cp : BelowHalf.Piece.cap (highN n + (lift n E : ℕ)) (readN n) (coordN n) = 3 * (highN n + (lift n E : ℕ)) + 4 * readN n + coordN n + 2 := by unfold BelowHalf.Piece.cap Sel.Seed.bound; ring
  obtain ⟨a, b⟩ := Frame.inside_le (P := BelowHalf.Piece.span (gridN n) (gridN n)) (x := x) (p := 193) (c := 262144) (m := 2 * gridN n + 1) (k := 4 * lift n E + highN n) (by omega) (Frame.span_nonneg _ _) (by norm_num)
    (by unfold BelowHalf.Piece.span; rw [g]; omega) (by push_cast; rw [g]; omega) (by push_cast; linarith)
  refine ⟨b12, ?_, ?_, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rw [cp]; push_cast; linarith
  · unfold waveN; rw [cp]; linarith

/-- "A constant is not lost." -/
theorem pow_room (n : ℕ) (hn : 2 ≤ n) : (2 ^ 64 * ((n : ℤ) + 2) ^ 5) ≤ ((n : ℤ) + 2) ^ 37 := by
  have h : (4 : ℤ) ^ 32 ≤ ((n : ℤ) + 2) ^ 32 := pow_le_pow_left₀ (by norm_num) (by omega) 32
  calc (2 ^ 64 * ((n : ℤ) + 2) ^ 5) = 4 ^ 32 * ((n : ℤ) + 2) ^ 5 := by norm_num
    _ ≤ ((n : ℤ) + 2) ^ 32 * ((n : ℤ) + 2) ^ 5 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

/-- What is asked of the bound: for at most `m` events, and for the parameters. -/
structure EnoughU (env : Env) (m : ℕ) (B : ℤ) : Prop where
  big : Big env.n (lift env.n m) B
  scale : (env.R : ℤ) ≤ B
  ws : ∀ w ∈ env.ws, (w : ℤ) ≤ B

/-- At most `n` events in an epoch: `E = ⌈n/S⌉`. -/
theorem sizeE_le {n S : ℕ} (h : Fit n S) : sizeE n S ≤ n := by
  have h2 := h.two; have h3 := h.le
  unfold sizeE
  have := Nat.mul_le_mul_right n h2
  exact Nat.div_le_of_le_mul (by omega)

/-- **`(n+2)^37` is enough** for an epoch. -/
theorem enoughU {n S m : ℕ} {ws : List ℕ} (h : Given n S m ws) {B : ℤ} (hB : ((n : ℤ) + 2) ^ 37 ≤ B) : EnoughU (envQ n S (2 * m) ws) (envQ n S (2 * m) ws).E B := by
  have h2 := h.fit.two; have h3 := h.fit.le
  have b := big_mono (big_free (n := n) (E := sizeE n S) (by omega) ((sizeE_le h.fit).trans (by omega))) ((pow_room n (by omega)).trans hB)
  have c := b.coord; have d := coord_ge n
  refine ⟨b, ?_, fun w hw => ?_⟩
  · change (S : ℤ) ≤ B
    have : (S : ℤ) ≤ n := by exact_mod_cast h3
    unfold gridN at d; push_cast at d; omega
  · have := h.words w hw
    have : (w : ℤ) < 128 * (n + 2) := by exact_mod_cast this
    unfold gridN at d; push_cast at d; omega

/-! ### Versions, tickets, routes -/

variable {env : Env} {m k : ℕ} {B : ℤ} (r : EnoughU env m B)
include r

theorem ver_ofU (hk : k ≤ 4 * lift env.n m + highN env.n) {g : VerT} (h : VerU env m k g) : Small.ver B g := by
  have b := r.big
  have g' := b.grid; have c := b.coord; have d := coord_ge env.n
  have ml : m ≤ lift env.n m := Nat.le_add_right _ _
  obtain ⟨F, e, hF⟩ := h.spot
  have sz : (g.roots.size : ℤ) ≤ gridN env.n := by exact_mod_cast h.size
  refine ⟨spot_of e hF b.par.1 (by omega) r.scale (by omega : (gridN env.n : ℤ) ≤ B) (by omega) r.ws, fun p hp => ?_, fun x hx => ⟨(h.roots x hx).1.trans (by omega), twin_of b (by omega) (h.roots x hx).2⟩,
    inst_of h.near (fun i x e => index_of b.inner hk (h.aged.birth i x e)) (by omega) b.slim, table_of h.held.slim (fun i G e => index_of b.inner hk (h.aged.geo i G e)) (by omega) b.slim⟩
  obtain ⟨p1, p2, p3⟩ := hF.2.2.2.2.1.2 p hp
  have := hF.1; have := hF.2.1
  exact ⟨by rw [abs_le]; omega, p3.trans (by omega)⟩

theorem ticket_ofU (hk : k ≤ 4 * lift env.n m + highN env.n) {t : TktT} (h : TktU env m k t) : Small.ticket B t := by
  have b := r.big
  have g' := b.grid; have c := b.coord; have d := coord_ge env.n
  have h1 := h.held
  refine ⟨ver_ofU r hk h.old, table_of h1.old.slim (fun i G e => index_of b.inner hk (h.before.geo i G e)) (by omega) b.slim, table_of h1.new.slim (fun i G e => index_of b.inner hk (h.after.geo i G e)) (by omega) b.slim, fun x hx =>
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

theorem cell_ofU (hk : k ≤ 4 * lift env.n m + highN env.n) {c : TCell Twin VerT NmP} (h : CellS (ProfS env.n) (NameST env.n m) (VerU env m) (gridN env.n) k c) : Num.cell B c := by
  have g := r.big.grid
  exact ⟨h.1.1.trans (by omega), h.1.2.trans (by omega), ver_ofU r hk h.2.1, twin_of r.big hk h.2.2.1, nameT_of r.big hk h.2.2.2⟩

/-- **A route after at most `k` events.** -/
theorem route_ofU (hk : k ≤ m) {R : TRoute Twin VerT NmP} (h : RouteS (ProfS env.n) (NameST env.n m) (VerU env m) (gridN env.n) (gridN env.n) k R) : Num.route B R := by
  have g := r.big.grid
  have g3 := coord_ge env.n
  have ml : m ≤ lift env.n m := Nat.le_add_right _ _
  have par := r.big.par.2
  have hk' : k ≤ 4 * lift env.n m + highN env.n := by omega
  refine ⟨fun p hp => ?_, fun l hl => ?_⟩
  · obtain ⟨⟨a1, a2, a3⟩, v, age, f⟩ := h.pieces p hp
    have dp := f.depth a1 a3
    have l := lg_self (x := (2 * (gridN env.n : ℤ)).toNat) (by omega)
    refine ⟨by rw [abs_le]; omega, by rw [abs_le]; omega, ver_ofU r hk' v, by omega, by rw [f.1, abs_le]; omega, by rw [f.2.1, abs_le]; omega, by omega, fun o ho y hy => ?_⟩
    have := flat_leaves _ f.2.2.1 o ho y hy
    omega
  · obtain ⟨a, b, c, d⟩ := h.lines l hl
    exact ⟨by omega, ⟨b.1.trans (by omega), b.2.trans (by omega)⟩, fun x hx => cell_ofU r hk' (c x hx), twin_of r.big hk' d⟩

end RangeLIS.PaperText.Below.Trade
