import RangeLIS.PaperText.FSmallEpoch

/-!
# From the conditions of `FSmall*.lean` to the list `Small`

`big_text`: the number `2 ^ 64 (n + 2) ^ 5` of the library is large enough for the doubled static scores, too.  Then one theorem for each type of the list: `twin_of`, `ver_of`, `ticket_of`, `route_of`, `high_of`, `low_of`, `epoch_of`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame
open RangeLIS.BelowHalf.Odds (gridN)
open RangeLIS.BelowHalf.Scale (side)
open RangeLIS.BelowHalf.Words (Big Room Deep snap_of vec_of spot_of inst_of table_of index_of mask_of getD_of coord_ge term_of part_of flat_leaves leaf_of)
open DynLIS.CubeOuter (lg)

/-! ### The bound -/

theorem twin_le (n : ℕ) : (twinN n : ℤ) ≤ 49920 * ((n : ℤ) + 2) ^ 2 := by
  have g : (gridN n : ℤ) = 64 * (n + 2) := by unfold gridN; push_cast; ring
  have : twinN n ≤ 3 * gridN n * (4 * gridN n + 4) := Nat.mul_le_mul_left _ (lg_self (by omega))
  calc (twinN n : ℤ) ≤ 3 * gridN n * (4 * gridN n + 4) := by exact_mod_cast this
    _ = 49152 * ((n : ℤ) + 2) ^ 2 + 768 * (n + 2) := by rw [g]; ring
    _ ≤ _ := by nlinarith

/-- **The bound of the library is large enough**, also for the larger oracles of the text. -/
theorem big_text {n Y : ℕ} (hn : 1 ≤ n) (hY : Y ≤ 24 * n) (ws : List ℕ) : Big n (lift n (Env.std n (side n) Y ws).E) (2 ^ 64 * ((n : ℤ) + 2) ^ 5) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, b12, -⟩ := bounds hn hY ws
  have e : ((Env.std n (side n) Y ws).E : ℤ) ≤ 2 ^ 9 * n := by exact_mod_cast (limits_size 1 0 hn).1 5 (by norm_num)
  generalize (Env.std n (side n) Y ws).E = E at e ⊢
  have g : (gridN n : ℤ) = 64 * (n + 2) := by unfold gridN; push_cast; ring
  have t := twin_le n
  have hh := highN_le n
  have ht := high_twin n
  have l : (lift n E : ℤ) = E + twinN n - highN n := by have := lift_eq n E; omega
  have r : readN n ≤ 10737418240000 * ((n : ℤ) + 2) ^ 5 := by
    refine (base_le (B := gridN n) le_rfl le_rfl (by unfold gridN; omega)).trans (le_of_eq ?_)
    rw [g]; ring
  have co : coordN n = 128 * ((n : ℤ) + 2) + 2 := by unfold coordN; rw [g]; ring
  obtain ⟨x, hx⟩ : ∃ x : ℤ, x = (n : ℤ) + 2 := ⟨_, rfl⟩
  have x3 : (3 : ℤ) ≤ x := by omega
  rw [← hx] at g t hh r co b12 ⊢
  have p2 : x ≤ x ^ 2 := by nlinarith
  have p5 : x ^ 2 ≤ x ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h0 : (0 : ℤ) ≤ highN n := Int.natCast_nonneg _
  have cp : BelowHalf.Piece.cap (highN n + (lift n E : ℕ)) (readN n) (coordN n) = 3 * (highN n + (lift n E : ℕ)) + 4 * readN n + coordN n + 2 := by unfold BelowHalf.Piece.cap Sel.Seed.bound; ring
  obtain ⟨a, b⟩ := inside_le (P := BelowHalf.Piece.span (gridN n) (gridN n)) (x := x) (p := 193) (c := 262144) (m := 2 * gridN n + 1) (k := 4 * lift n E + highN n) (by omega) (span_nonneg _ _) (by norm_num)
    (by unfold BelowHalf.Piece.span; rw [g]; omega) (by push_cast; rw [g]; omega) (by push_cast; linarith)
  refine ⟨b12, ?_, ?_, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rw [cp]; push_cast; linarith
  · unfold waveN; rw [cp]; linarith

/-! ### Small pieces -/

variable {env : Env} {m k : ℕ} {B : ℤ}

theorem twin_of {n : ℕ} (b : Big n (lift n m) B) (hk : k ≤ 4 * lift n m + highN n) {r : Twin} (h : ProfS n k r) : Small.twin B r := by
  have g := b.grid; have c := b.coord; have d := coord_ge n; have w := b.high.2; have l := lift_eq n m
  have hk' : (k : ℤ) ≤ ((4 * lift n m + highN n : ℕ) : ℤ) := by exact_mod_cast hk
  refine ⟨snap_of h.box h.tree (by omega) (by omega) (by omega) (h.size.trans (by omega)), by have := h.num; omega, h.slot.trans (by omega), vec_of h.ends (fun x hx => ?_) (by omega) (by omega)⟩
  exact (h.fits.stored (by omega) x hx).trans (by omega)

/-- What is asked of the bound for the parameters. -/
structure Enough (env : Env) (m : ℕ) (B : ℤ) : Prop where
  big : Big env.n (lift env.n m) B
  room : Room env B
  span : m ≤ env.E

variable (r : Enough env m B)
include r

theorem ver_of (hk : k ≤ 4 * lift env.n m + highN env.n) {g : VerT} (h : VerS env m k g) : Small.ver B g := by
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

theorem ticket_of (hk : k ≤ 4 * lift env.n m + highN env.n) {t : TktT} (h : TktS env m k t) : Small.ticket B t := by
  have b := r.big
  have g' := b.grid; have c := b.coord; have d := coord_ge env.n
  have h1 := h.held
  refine ⟨ver_of r hk h.old, table_of h1.old.slim (fun i G e => index_of b.inner hk (h.before.geo i G e)) (by omega) b.slim, table_of h1.new.slim (fun i G e => index_of b.inner hk (h.after.geo i G e)) (by omega) b.slim, fun x hx =>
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

theorem cell_of (hk : k ≤ 4 * lift env.n m + highN env.n) {c : TCell Twin VerT NmT} (h : CellS (ProfS env.n) (NameS env.n m) (VerS env m) (gridN env.n) k c) : Small.cell B c := by
  have g := r.big.grid
  exact ⟨h.1.1.trans (by omega), h.1.2.trans (by omega), ver_of r hk h.2.1, twin_of r.big hk h.2.2.1, Words.name_of (env := env) r.big hk h.2.2.2⟩

theorem route_of (hk : k ≤ m) {R : TRoute Twin VerT NmT} (h : RouteK env m k R) : Small.route B R := by
  have g := r.big.grid
  have g3 := coord_ge env.n
  have ml : m ≤ lift env.n m := Nat.le_add_right _ _
  have par := r.big.par.2
  have hk' : k ≤ 4 * lift env.n m + highN env.n := by omega
  refine ⟨fun p hp => ?_, fun l hl => ?_⟩
  · obtain ⟨⟨a1, a2, a3⟩, v, age, f⟩ := h.pieces p hp
    have dp := f.depth a1 a3
    have l := lg_self (x := (2 * (gridN env.n : ℤ)).toNat) (by omega)
    refine ⟨by rw [abs_le]; omega, by rw [abs_le]; omega, ver_of r hk' v, by omega, by rw [f.1, abs_le]; omega, by rw [f.2.1, abs_le]; omega, by omega, fun o ho y hy => ?_⟩
    have := flat_leaves _ f.2.2.1 o ho y hy
    omega
  · obtain ⟨a, b, c, d⟩ := h.lines l hl
    exact ⟨by omega, ⟨b.1.trans (by omega), b.2.trans (by omega)⟩, fun x hx => cell_of r hk' (c x hx), twin_of r.big hk' d⟩

/-! ### The outer rectangles -/

theorem high_of (hk : k ≤ m) {s : highW.State} (h : HighS env m k s) : Small.high B s := by
  have g := r.big.grid; have t := grid_two env.n
  obtain ⟨⟨l, w⟩, rows⟩ := s
  obtain ⟨⟨a, b⟩, c⟩ := h
  dsimp only at a b
  exact ⟨⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩, fun p hp => ⟨route_of r hk (c p hp).1, route_of r hk (c p hp).2⟩⟩

theorem data_of {D : LowData} (h : DataS env D) : Small.data B D := by
  have g := r.big.grid; have t := grid_two env.n; have x := r.room.X; have f := r.room.four
  have h1 := h.x₁; have h2 := h.μ; have h3 := h.z₂; have hn := h.n; have hX := h.X
  have path : ∀ {L}, SlabIn env.X L → Words.pt B L := fun ⟨a, b, c⟩ => ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩
  refine ⟨by rw [abs_le]; omega, by rw [abs_le]; omega, by rw [abs_le]; omega, by rw [abs_le]; omega, by rw [abs_le]; omega, by rw [h.S]; exact f, ?_, fun L hL => path (h.pathF L hL), fun L hL => path (h.pathB L hL)⟩
  have : env.R * env.R * env.R ≤ Route.four env.R := by
    rw [Route.four_eq]
    rcases Nat.eq_zero_or_pos env.R with h | h
    · simp [h]
    · calc env.R * env.R * env.R = env.R ^ 3 := by ring
        _ ≤ env.R ^ 4 := Nat.pow_le_pow_right h (by norm_num)
  rw [h.G]; exact le_trans (by exact_mod_cast this) f

theorem low_of (hk : k ≤ m) {s : lowW.State} (h : LowS env m k s) : Small.low B s := by
  have g := r.big.grid; have w := r.big.wave
  have ml : m ≤ lift env.n m := Nat.le_add_right _ _
  have par := r.big.par.2; have ht := high_twin env.n; have l := lift_eq env.n m
  obtain ⟨hD, hL⟩ := h
  refine ⟨data_of r hD, route_of r hk hL.fwd, route_of r hk hL.bwd, fun s hs => ?_, fun e he => ?_, ?_⟩
  · obtain ⟨a, b⟩ := hL.saved s hs
    have big : 2 * m + twinN env.n ≤ 4 * lift env.n m + highN env.n := by omega
    exact ⟨a.trans (by omega), fun c hc => cell_of r big (b.1 c hc), twin_of r.big big b.2⟩
  · obtain ⟨⟨a, b⟩, c⟩ := hL.log e he
    refine ⟨⟨a.1.trans w, a.2.trans w⟩, b.trans (by omega), fun t ht => ?_⟩
    obtain ⟨⟨u, v⟩, x, y⟩ := c t ht
    exact ⟨u.trans (by omega), v.trans (by omega), ver_of r (by omega) x, ticket_of r (by omega) y⟩
  · have := hL.count; change (s.2.count : ℤ) ≤ B; omega

end RangeLIS.PaperText.Below
