module

public import RangeLIS.CubeOuter.CalmShift
public import RangeLIS.CubeOuter.CalmOrder

/-!
# Building a block

The cutter gives the windows of the strip with their points, values and layers; for each of them the layers are built, and the short window if the
scale is the smallest one; then the table is built (`build_spec`). The row values of the block are the values of the strip. What the contracts of the
parts ask for (`Low`, `Stairs`) comes from `PivotStmt`.

Steps (`build_cost`): one layer of a window costs `points + T + (pivots + 1)(1 + 2^k)` units. Since `pivots · T · 2^k ≤ c · points`, this is at most
`3 (c + 1) (points + T · 2^k)` (`layer_mass`), and by `mass_wins` the sum of the last factor over all windows is at most `5 M lg M`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O5

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps CubeBlock

variable {β π τ : Type} {M R : ℕ} {K : Kit β π τ M R} {half : π → ℕ → ℤ → Run ℤ} {long : π → Sit → Prop} {short : τ → Sit → Prop}
  {table : β → List (Room π τ) → Prop} {PC PL PV PS PT : Price} {T c n κ : ℕ} {l r : ℤ} {ω : Tape (Shared.Scale M) R}
  {Y : Grid} {V : Finset ℤ} {D : ℤ → ℤ} {d : ℤ → Run ℤ} {x : WinData}

theorem layer_mass {m p k : ℕ} (hT : 1 ≤ T) (h : p * (T * 2 ^ k) ≤ c * m) : m + T + (p + 1) * (1 + 2 ^ k) ≤ 3 * (c + 1) * (m + T * 2 ^ k) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  generalize 2 ^ k = t at *
  have h2 : t ≤ T * t := Nat.le_mul_of_pos_left _ hT
  have h3 : T ≤ T * t := Nat.le_mul_of_pos_right _ h1
  have h4 : p * t ≤ p * (T * t) := Nat.mul_le_mul_left _ h2
  have h5 : p ≤ p * t := Nat.le_mul_of_pos_right _ h1
  generalize T * t = W at *
  have h6 : 3 * (c + 1) * (m + W) = 3 * (c * m) + 3 * (c * W) + 3 * m + 3 * W := by ring
  have h7 : (p + 1) * (1 + t) = p + p * t + 1 + t := by ring
  rw [h6, h7]
  omega

/-- What the cutter says of one window. -/
structure Cut (T c : ℕ) (l r : ℤ) (ω : Tape (Shared.Scale M) R) (Y : Grid) (V : Finset ℤ) (x : WinData) : Prop where
  win : x.win ∈ winsOf T M Y l r
  pts : x.pts = x.win.pts Y l r
  sorted : x.vals.Pairwise (· < ·)
  vals : ∀ v, v ∈ x.vals ↔ v ∈ (x.win.pts Y l r).map Prod.snd
  rows : x.vals.toFinset = V.filter fun v => x.win.Holds v
  len : x.layers.length = R
  layers : ∀ (q : Fin R) ps, x.layers[q.val]? = some ps → Listed x.win Y l r T c ω q ps

/-- The steps for one window, without the factor for its size. -/
def roomCost (PL PS : Price) (n κ : ℕ) : ℕ := 3 * PL.unit n κ + 3 * PS.unit n κ + 2

theorem mkRoom_spec (piv : PivotStmt) (hK : KitGood K half long short table PC PL PV PS PT T n l r) (hT : 1 ≤ T) (hY : Sorted Y) (hs : Small n l r Y)
    (hn : (x.win.pts Y l r).length ≤ n) (hD : IsProfile D) (hd : Reads D d κ) (h : Cut T c l r ω Y V x) :
    (mkRoom K d x).val.win = x.win ∧ RoomOk long short T c l r ω Y V D Y 0 (mkRoom K d x).val ∧
      (mkRoom K d x).cost ≤ roomCost PL PS n κ * (R + 1) * (c + 1) * ((x.win.pts Y l r).length + T * 2 ^ x.win.k) := by
  have low : Low T x.win Y l r := (piv T M c 0 Y l r hY hT x.win h.win).2.2.1
  have layer : ∀ (q : Fin R) ps, x.layers[q.val]? = some ps →
      long (K.long.build d x.win x.pts x.vals ps).val ⟨x.win, V.filter fun v => x.win.Holds v, D, Y, ps, 0⟩ ∧
      (K.long.build d x.win x.pts x.vals ps).cost ≤ PL.unit n κ * (3 * (c + 1) * ((x.win.pts Y l r).length + T * 2 ^ x.win.k)) := fun q ps hq => by
    obtain ⟨l1, l2, l3⟩ := h.layers q ps hq
    obtain ⟨-, -, -, p1, p2⟩ := piv T M c (ω (Shared.tag M x.win.k) q) Y l r hY hT x.win h.win
    have card : ps.length = (x.win.layer Y l r T c (ω (Shared.tag M x.win.k) q)).card := by
      rw [← List.toFinset_card_of_nodup l1]
      exact congrArg _ (Finset.ext fun p => List.mem_toFinset.trans (l2 p))
    rw [← card] at p1
    have := (hK.longOk.1 hT).1 x.win Y D d κ x.vals ps hY hs low hD hd ⟨p2 ps l1 l2 l3, fun p hp => pivot_pts ((l2 p).1 hp)⟩ hn h.sorted h.vals
    rw [← h.pts, h.rows] at this
    exact ⟨this.1, this.2.trans (Nat.mul_le_mul_left _ (by rw [h.pts]; exact layer_mass hT p1))⟩
  have cost := cost_traverseL_le (fun ps => K.long.build d x.win x.pts x.vals ps) x.layers
    (PL.unit n κ * (3 * (c + 1) * ((x.win.pts Y l r).length + T * 2 ^ x.win.k))) fun ps hps => by
      obtain ⟨m, hm⟩ := List.getElem?_of_mem hps
      exact (layer ⟨m, h.len ▸ (List.getElem?_eq_some_iff.1 hm).1⟩ ps hm).2
  have layers : ∀ (q : Fin R) s, (traverseL (fun ps => K.long.build d x.win x.pts x.vals ps) x.layers).val[q.val]? = some s →
      ∃ ps, Listed x.win Y l r T c ω q ps ∧ ∃ a ≤ 0, long s ⟨x.win, V.filter fun v => x.win.Holds v, D, Y, ps, a⟩ := fun q s hq => by
    rw [val_traverseL, List.getElem?_map, Option.map_eq_some_iff] at hq
    obtain ⟨ps, h₀, rfl⟩ := hq
    exact ⟨ps, h.layers q ps h₀, 0, le_rfl, (layer q ps h₀).1⟩
  have len : (traverseL (fun ps => K.long.build d x.win x.pts x.vals ps) x.layers).val.length = R := by rw [val_traverseL, List.length_map, h.len]
  rw [h.len] at cost
  have one : 1 ≤ (x.win.pts Y l r).length + T * 2 ^ x.win.k := by
    have : 1 ≤ T * 2 ^ x.win.k := Nat.mul_pos hT (by positivity)
    omega
  have total : ∀ {m s : ℕ}, m ≤ (PL.unit n κ * (3 * (c + 1) * ((x.win.pts Y l r).length + T * 2 ^ x.win.k)) + 1) * R + 1 →
      s ≤ PS.unit n κ * (3 * ((x.win.pts Y l r).length + T * 2 ^ x.win.k)) →
      m + s ≤ roomCost PL PS n κ * (R + 1) * (c + 1) * ((x.win.pts Y l r).length + T * 2 ^ x.win.k) := fun {m s} h1 h2 => by
    refine (Nat.add_le_add h1 h2).trans ?_
    unfold roomCost
    generalize (x.win.pts Y l r).length + T * 2 ^ x.win.k = Q at one ⊢
    generalize PL.unit n κ = A
    generalize PS.unit n κ = B
    have big : 1 ≤ (c + 1) * Q := Nat.mul_pos (Nat.succ_pos c) one
    have e1 : (3 * A + 3 * B + 2) * (R + 1) * (c + 1) * Q = (A * (3 * (c + 1) * Q)) * R + A * (3 * (c + 1) * Q) +
        (3 * B * R * ((c + 1) * Q) + 3 * B * c * Q + B * (3 * Q)) + 2 * R * ((c + 1) * Q) + 2 * ((c + 1) * Q) := by ring
    have e2 : (A * (3 * (c + 1) * Q) + 1) * R + 1 = (A * (3 * (c + 1) * Q)) * R + R + 1 := by ring
    have e3 : R ≤ R * ((c + 1) * Q) := Nat.le_mul_of_pos_right _ big
    have e4 : 2 * R * ((c + 1) * Q) = 2 * (R * ((c + 1) * Q)) := by ring
    rw [e1, e2, e4]
    omega
  generalize e : traverseL (fun ps => K.long.build d x.win x.pts x.vals ps) x.layers = t at cost layers len
  simp only [mkRoom, e, val_bind, cost_bind, val_ite, cost_ite]
  split_ifs with h0
  · have := ((hK.shortOk hT).1 x.win Y D d κ x.vals [] hY hs low hD hd ⟨h0, rfl⟩ hn h.sorted h.vals)
    rw [← h.pts, h.rows] at this
    refine ⟨rfl, ⟨fun _ => ⟨_, rfl, 0, le_rfl, this.1⟩, len, layers⟩, ?_⟩
    simp only [cost_pure, add_zero]
    refine total cost (this.2.trans (Nat.mul_le_mul_left _ ?_))
    rw [h.pts, h0]
    simp only [List.length_nil, pow_zero, mul_one]
    omega
  · exact ⟨rfl, ⟨fun h => absurd h h0, len, layers⟩, total cost (Nat.zero_le _)⟩

/-! ### The cutter -/

theorem strip_pts (w : Win) (Y : Grid) (l r : ℤ) : w.pts (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r)) l r = w.pts Y l r := by
  unfold Win.pts
  rw [List.filter_filter]
  refine List.filter_congr fun z _ => ?_
  cases decide (l < z.1 ∧ z.1 ≤ r) <;> simp

theorem strip_pivots (w : Win) (Y : Grid) (l r : ℤ) (q : Fin R) :
    w.pivots (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r)) l r T c ω q = w.pivots Y l r T c ω q := by
  unfold Win.pivots Win.layer Win.rank
  rw [strip_pts]

theorem strip_length (hY : Sorted Y) (hM : (r - l).toNat ≤ M) : (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r)).length ≤ M := by
  have nd : Y.Nodup := hY.imp fun h e => h.ne (congrArg Prod.fst e)
  rw [← List.toFinset_card_of_nodup (nd.filter _)]
  refine le_trans (Finset.card_le_card fun z hz => ?_) ((Fixed.strip_size hY l r).trans hM)
  obtain ⟨a, b⟩ := List.mem_filter.1 (List.mem_toFinset.1 hz)
  exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 a, by simpa using b⟩

/-- The row values of a block. -/
def stripVals (Y : Grid) (l r : ℤ) : Finset ℤ := ((Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r)).map Prod.snd).toFinset

theorem mem_stripVals {v : ℤ} : v ∈ stripVals Y l r ↔ ∃ z ∈ Y, (l < z.1 ∧ z.1 ≤ r) ∧ z.2 = v := by
  simp [stripVals, and_assoc]

theorem cut_spec (strip : StripStmt) (hK : KitGood K half long short table PC PL PV PS PT T n l r) (hT : 1 ≤ T) (hTM : T ≤ M) (hY : Sorted Y)
    (hM : (r - l).toNat ≤ M) : let out := K.cut T c ω (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r))
    (out.val.map WinData.win).Nodup ∧ (out.val.map WinData.win).toFinset = winsOf T M Y l r ∧
      (∀ x ∈ out.val, Cut T c l r ω Y (stripVals Y l r) x) ∧ out.cost ≤ PC.unit M 0 * (R + 1) * (M + 1) := by
  obtain ⟨a, b, c', d⟩ := hK.cutOk T c ω (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r)) l r hT hTM (hY.filter _)
    (fun z hz => by simpa using (List.mem_filter.1 hz).2) (strip_length hY hM)
  rw [strip T M Y l r hY hT] at b
  refine ⟨a, b, fun x hx => ?_, d⟩
  obtain ⟨x1, x2, x3, x4, x5⟩ := c' x hx
  rw [strip_pts] at x1
  refine ⟨b ▸ List.mem_toFinset.2 (List.mem_map_of_mem hx), x1, x2, fun v => x1 ▸ x3 v, Finset.ext fun v => ?_, x4, fun q ps hq => ?_⟩
  · rw [List.mem_toFinset, x3, x1, Finset.mem_filter, mem_stripVals, List.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨z1, z2, z3⟩ := pts_iff.1 hz
      exact ⟨⟨z, z1, z2, rfl⟩, z3⟩
    · rintro ⟨⟨z, z1, z2, rfl⟩, z3⟩
      exact ⟨z, pts_iff.2 ⟨z1, z2, z3⟩, rfl⟩
  · obtain ⟨y1, y2, y3⟩ := x5 q ps hq
    rw [strip_pivots] at y2
    exact ⟨y1, y2, y3⟩

/-! ### The block -/

/-- The steps for a block, without the factors for the repetitions, the threshold of the layers, and the width. -/
def buildCost (PC PL PS PT : Price) (n κ : ℕ) : ℕ :=
  PC.unit n 0 + roomCost PL PS n κ * (lg n * 5) + (lg n * 5 + 1) + PT.unit n 0 * (lg n * 5 + 1)

/-- **A block is built.** -/
theorem build_spec (strip : StripStmt) (piv : PivotStmt) (load : LoadStmt) (hK : KitGood K half long short table PC PL PV PS PT T n l r) (hT : 1 ≤ T)
    (hTM : T ≤ M) (hMn : M ≤ n) (lr : l ≤ r) (hM : (r - l).toNat ≤ M) (hY : Sorted Y) (hs : Small n l r Y) (hD : IsProfile D) (hd : Reads D d κ) :
    let out := build K T c ω d (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r))
    (∃ V, blockInv table long short T c l r ω out.val Y V D Y 0) ∧ out.cost ≤ buildCost PC PL PS PT n κ * (R + 1) * (c + 1) * (M + 1) := by
  obtain ⟨c1, c2, c3, c4⟩ := cut_spec (c := c) (ω := ω) strip hK hT hTM hY hM
  generalize ex : K.cut T c ω (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r)) = xs at c1 c2 c3 c4
  have room := fun x (hx : x ∈ xs.val) => mkRoom_spec piv hK hT hY hs (by
    refine (le_trans ?_ (strip_length (M := M) hY hM)).trans hMn
    rw [← strip_pts]
    exact List.length_filter_le _ _) hD hd (c3 x hx)
  have ew : (xs.val.map fun x => (mkRoom K d x).val).map Room.win = xs.val.map WinData.win := by
    rw [List.map_map]; exact List.map_congr_left fun x hx => (room x hx).1
  obtain ⟨t1, t2⟩ := (hK.tableOk Y (xs.val.map fun x => (mkRoom K d x).val) hY hT hTM lr hM (ew ▸ c1) (ew ▸ c2)).1
  have rowsV : HasRows (stripVals Y l r) Y l r := fun z hz a b => mem_stripVals.2 ⟨z, hz, ⟨a, b⟩, rfl⟩
  simp only [build, ex, val_bind, cost_bind, val_traverseL]
  refine ⟨⟨stripVals Y l r, _, t1, rooms_iff.2 ⟨⟨hY, hY, hD, rowsV, rowsV⟩, ew ▸ c1, ew ▸ c2, fun ρ hρ => ?_⟩⟩, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hρ
    exact (room x hx).2.1
  have sum : (xs.val.map fun x => (mkRoom K d x).cost).sum ≤ roomCost PL PS n κ * (R + 1) * (c + 1) * (lg M * (5 * M)) := by
    refine (List.sum_le_sum fun x hx => (room x hx).2.2).trans ?_
    rw [List.sum_map_mul_left]
    refine Nat.mul_le_mul_left _ ?_
    have := mass_wins load hY hT lr hM
    rw [← c2, List.sum_toFinset _ c1, List.map_map] at this
    exact this
  have num : xs.val.length ≤ lg M * (5 * M) := by
    have := count_wins load hY hT lr hM
    rwa [← c2, List.toFinset_card_of_nodup c1, List.length_map] at this
  rw [List.length_map] at t2
  have lgn : lg M ≤ lg n := K3.lg_mono hMn
  have big : 1 ≤ (R + 1) * (c + 1) := Nat.mul_pos (Nat.succ_pos R) (Nat.succ_pos c)
  have lin : lg M * (5 * M) ≤ lg n * 5 * (M + 1) := by
    calc lg M * (5 * M) = lg M * 5 * M := by ring
      _ ≤ lg n * 5 * (M + 1) := by gcongr; omega
  have up : ∀ {a}, a ≤ a * ((R + 1) * (c + 1)) := fun {a} => Nat.le_mul_of_pos_right a big
  have p1 : xs.cost ≤ PC.unit n 0 * ((R + 1) * (c + 1) * (M + 1)) := c4.trans (by
    calc PC.unit M 0 * (R + 1) * (M + 1) ≤ PC.unit n 0 * (R + 1) * (M + 1) := by gcongr; exact K3.unit_mono_left PC 0 hMn
      _ = PC.unit n 0 * ((R + 1) * 1 * (M + 1)) := by ring
      _ ≤ _ := by gcongr; omega)
  have p2 : (xs.val.map fun x => (mkRoom K d x).cost).sum ≤ roomCost PL PS n κ * (lg n * 5) * ((R + 1) * (c + 1) * (M + 1)) := sum.trans (by
    calc _ ≤ roomCost PL PS n κ * (R + 1) * (c + 1) * (lg n * 5 * (M + 1)) := Nat.mul_le_mul_left _ lin
      _ = _ := by ring)
  have p3 : xs.val.length + 1 ≤ (lg n * 5 + 1) * ((R + 1) * (c + 1) * (M + 1)) := by
    calc xs.val.length + 1 ≤ lg n * 5 * (M + 1) + 1 * (M + 1) := by omega
      _ = (lg n * 5 + 1) * (1 * (M + 1)) := by ring
      _ ≤ _ := by gcongr
  have p4 : (K.table.build (xs.val.map fun x => (mkRoom K d x).val)).cost ≤ PT.unit n 0 * (lg n * 5 + 1) * ((R + 1) * (c + 1) * (M + 1)) := by
    refine (t2.trans (Nat.mul_le_mul (K3.unit_mono_left PT 0 hMn) p3)).trans (le_of_eq (by ring))
  rw [cost_traverseL]
  have e : buildCost PC PL PS PT n κ * (R + 1) * (c + 1) * (M + 1) = PC.unit n 0 * ((R + 1) * (c + 1) * (M + 1)) +
      roomCost PL PS n κ * (lg n * 5) * ((R + 1) * (c + 1) * (M + 1)) + (lg n * 5 + 1) * ((R + 1) * (c + 1) * (M + 1)) +
      PT.unit n 0 * (lg n * 5 + 1) * ((R + 1) * (c + 1) * (M + 1)) := by unfold buildCost; ring
  rw [e]
  omega

end DynLIS.CubeOuter.O5
