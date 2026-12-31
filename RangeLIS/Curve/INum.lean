import RangeLIS.Curve.IKit

/-!
# The numbers of the induction: `Par` for the whole tower, `Num` for one step

**Paper:** `thm:levels`.  `num_ok` belongs to `lem:powers`; `right_ok` belongs to `lem:right`.

`Par`, `Num`, `num_ok`, `right_ok` are.  D1, D4, D5 make a step at the level `i` with **one** number `J_i` in four places.  E3 (`1/3 < α < 1/2`) uses the same step once more, outside, with other numbers in these places:

| place | text of the interior | interior, level `i` | exterior on RIGHT (E3) |
|---|---|---|---|
| threshold of B2, `⌈S V y⌉`; so `r ≲ S / V` | `V_i(y) = ⌈S J_i y⌉` | `J_i` | `J_*`: "use threshold `⌈S J_* y⌉` in B2" |
| groups in a row of a high layer | "Split by `J_i` at a high" | `J_i` | `J_0`: "D4 at level 0, including the original `J_0` groups and period `H = ⌈y⌉`" |
| groups in a row of the low crossing | "by `F` at a low" | `F` | `2`: "take **two** consecutive groups by birth population" |
| opening period, `⌈D y⌉` | `D_i(y) = F w_i(y)` | `F J_i` | `J_*`: "Use period `D_* = ⌈J_* y⌉`" |
| groups inside the high layers | level `i + 1` | `(h-1, i+1)` | `(h, 1)` |
| groups inside the low crossing | level `i` | `(h-1, i)` | `(h, 0)`: "Use the ordinary interior at level 0 in these groups … This one extra horizontal step does not affect bounded depth" |

`Num` is **an argument of the program of a step**: a program without it cannot know `S` or `i`.  `Num.Ok`: the size conditions of D4–D6; `num_ok`, `right_ok`: the interior and the exterior of RIGHT have them.  The place of a step in the tower is in `IStage.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

/-- `n`; `S`, `R`, `F`, `J_0 … J_d` of (23a); `q`: the price of one layer of a small high cell at an exterior query (E2). -/
structure Par where
  n : ℕ
  S : ℕ
  R : ℕ
  F : ℕ
  d : ℕ
  J : ℕ → ℕ
  q : ℕ

/-- **(23a) with the slack `c`**; `EScales.lean` proves it for the powers of `n` and any `c = c₀ (log n)^k`, for large `n`. -/
structure Par.Ok (p : Par) (c : ℕ) : Prop where
  one : 1 ≤ p.S ∧ 1 ≤ p.F ∧ (∀ i, 1 ≤ p.J i) ∧ p.S ≤ p.n
  big : c ≤ p.F
  last : c * p.F ^ 2 ≤ p.J p.d
  step : ∀ i < p.d, c * (p.F ^ 4 * p.J (i + 1)) ≤ p.J i
  first : c * (p.F * p.J 0) ≤ p.S
  root : 2 * p.R ≤ p.J p.d ^ p.d
  grid : p.n ≤ p.S ^ 2 * p.R
  /-- E2: `q = ⌈√(n/S)⌉` is enough for a small high layer -/
  near : min p.n (2 * p.S ^ 2) ≤ p.S * p.q ^ 2

/-! ### The numbers of one step -/

/-- **The numbers of one step.**  `V`, `G`, `L`, `D`: the four places of the table above.  The rows of the table of D1 for its terms of ratio `y`: `P_C ≲ hi y` and `A_C ≲ S y` for a high layer, `P_C ≲ lo y` and `A_C ≲ S save y` for the low crossing.  `q`: the price of one layer of a small high cell at a query.  `F`: the arity of the starting trees of P5, also where `L` is not `F` (RIGHT). -/
structure Num where
  S : ℕ
  F : ℕ
  V : ℕ
  G : ℕ
  L : ℕ
  D : ℕ
  hi : ℕ
  lo : ℕ
  save : ℕ
  q : ℕ

/-- The interior at the level `i`. -/
def Par.num (p : Par) (i : ℕ) : Num := ⟨p.S, p.F, p.J i, p.J i, p.F, p.F * p.J i, p.J i, p.F ^ 3 * p.J i, p.F * p.J i, p.S⟩

/-- The exterior of RIGHT; `Js` is `J_*`. -/
def Par.right (p : Par) (Js : ℕ) : Num := ⟨p.S, p.F, Js, p.J 0, 2, Js, p.J 0, Js + p.F ^ 3 * p.J 0, Js + p.F * p.J 0, p.q⟩

/-- The exterior of LEFT and CENTER is the interior at the level 0, with its own price of a small high layer. -/
def Par.left (p : Par) : Num := { p.num 0 with q := p.q }

/-- **What a step needs of its numbers**, with the slack `c`.  `Jh`, `Jl`: the factors of the groups in the high layers and in the low crossing, `0` if no such group is large. -/
structure Num.Ok (N : Num) (p : Par) (c Jh Jl : ℕ) : Prop where
  same : N.S = p.S ∧ N.F = p.F
  one : 1 ≤ N.V ∧ 1 ≤ N.G ∧ 2 ≤ N.L ∧ 1 ≤ N.D
  /-- B3: `M ≤ V`, so `S y` events are at most `δ V(y)` -/
  bins : c ≤ N.V
  /-- (28): `r (1 + G + F) ≲ S` with `r ≲ S / V` -/
  roles : N.G + p.F ≤ 2 * N.V
  /-- (26): `A ≪ S` for both divisions, and the first opening is paid by `S² y`, (34) -/
  wide : c * N.G ≤ N.S ∧ c * N.L ≤ N.S ∧ c * N.D ≤ N.S
  /-- (29): `max P'_G ≲ F³ Jh y / G ≲ y` -/
  adopt : c * (p.F ^ 3 * Jh) ≤ N.G
  /-- (31): `(1 + G + F²) y + F · F³ Jh y ≲ hi y` -/
  high : 1 + N.G + p.F ^ 2 + p.F ^ 4 * Jh ≤ 4 * N.hi
  /-- (32), private work: `S L V y + S F Jl y ≲ S save y`, and this is paid by a full period: `save ≲ D` -/
  save : N.L * N.V + p.F * Jl ≤ 2 * N.save ∧ N.save ≤ 2 * N.D
  /-- (32), the price: `(1 + L) D y + F³ Jl y ≲ lo y` -/
  low : (1 + N.L) * N.D + p.F ^ 3 * Jl ≤ 4 * N.lo
  /-- E2, for the `m ≤ min(n, S² + Q_s)` points of a small triangle at its birth: a layer costs `≲ q` as soon as `m ≤ S q²` -/
  few : min p.n (2 * p.S ^ 2) ≤ p.S * N.q ^ 2

/-- The factor of the groups in the high layers of a step at the level `i`: none is large at the last level. -/
def Par.below (p : Par) (i : ℕ) : ℕ := if i < p.d then p.J (i + 1) else 0

variable {p : Par} {c i Js : ℕ}

theorem Par.Ok.level (h : p.Ok c) (hc : 1 ≤ c) (hi : i ≤ p.d) : c * p.F ^ 2 ≤ p.J i ∧ p.J i ≤ p.J 0 := by
  have hF := h.one.2.1
  have le : ∀ j < p.d, p.J (j + 1) ≤ p.J j := fun j hj => by
    refine le_trans ?_ (h.step j hj)
    exact (Nat.le_mul_of_pos_left _ (Nat.pow_pos hF)).trans (Nat.le_mul_of_pos_left _ hc)
  have down : ∀ k, i + k ≤ p.d → p.J (i + k) ≤ p.J i := by
    intro k; induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih => exact fun hk => (le (i + k) (by omega)).trans (ih (by omega))
  have up : ∀ k ≤ p.d, p.J k ≤ p.J 0 := by
    intro k; induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih => exact fun hk => (le k (by omega)).trans (ih (by omega))
  refine ⟨h.last.trans ?_, up i hi⟩
  have := down (p.d - i) (by omega)
  rwa [show i + (p.d - i) = p.d by omega] at this

theorem below_le (h : p.Ok c) (hi : i ≤ p.d) : c * (p.F ^ 4 * p.below i) ≤ p.J i := by
  unfold Par.below
  split_ifs with hd
  · exact h.step i hd
  · simp

/-- **The interior has the conditions.** -/
theorem num_ok (h : p.Ok c) (hc : 2 ≤ c) (hi : i ≤ p.d) : (p.num i).Ok p c (p.below i) (p.J i) := by
  obtain ⟨l1, l2⟩ := h.level (by omega) hi
  have hF : c ≤ p.F := h.big
  have b := below_le h hi
  have f := h.first
  have hJ := h.one.2.2.1 i
  have sq : p.F ≤ p.F ^ 2 := Nat.le_self_pow (by norm_num) _
  have cu : p.F ^ 3 * p.below i ≤ p.F ^ 4 * p.below i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  have fj : p.F * p.J i ≤ p.F * p.J 0 := Nat.mul_le_mul_left _ l2
  have jf : p.J i ≤ p.F * p.J i := Nat.le_mul_of_pos_left _ (by omega)
  have ff : p.F ≤ p.F * p.J i := Nat.le_mul_of_pos_right _ hJ
  have c1 : ∀ x : ℕ, x ≤ c * x := fun x => Nat.le_mul_of_pos_left _ (by omega)
  have q2 := c1 (p.F ^ 2)
  have q4 := c1 (p.F ^ 4 * p.below i)
  have e3 : p.F ^ 3 * p.J i = p.F ^ 2 * (p.F * p.J i) := by ring
  have e4 : p.F * p.J i ≤ p.F ^ 3 * p.J i := by rw [e3]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have e5 : p.F * (p.F * p.J i) ≤ p.F ^ 3 * p.J i := by rw [show p.F ^ 3 * p.J i = p.F * (p.F * (p.F * p.J i)) by ring]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨⟨rfl, rfl⟩, ⟨hJ, hJ, by show 2 ≤ p.F; omega, Nat.mul_pos (by omega) hJ⟩, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Par.num]
  · omega
  · omega
  · exact (Nat.mul_le_mul_left _ (jf.trans fj)).trans f
  · exact (Nat.mul_le_mul_left _ (ff.trans fj)).trans f
  · exact (Nat.mul_le_mul_left _ fj).trans f
  · exact (Nat.mul_le_mul_left _ cu).trans b
  · omega
  · omega
  · omega
  · have : (1 + p.F) * (p.F * p.J i) = p.F * p.J i + p.F * (p.F * p.J i) := by ring
    omega
  · have h2 : 2 ≤ p.S := hc.trans ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (h.one.2.2.1 0))).trans f)
    exact (min_le_right _ _).trans (Nat.mul_le_mul_right _ h2)

/-- **The exterior of RIGHT has them**, from "`F³ J_0 ≪ J_*`" and "`J_* ≪ S`". -/
theorem right_ok (h : p.Ok c) (hc : 2 ≤ c) (h1 : c * (p.F ^ 3 * p.J 0) ≤ Js) (h2 : c * Js ≤ p.S) : (p.right Js).Ok p c (p.below 0) (p.J 0) := by
  obtain ⟨l1, -⟩ := h.level (by omega) (Nat.zero_le p.d)
  have hF : c ≤ p.F := h.big
  have b := below_le h (Nat.zero_le p.d)
  have f := h.first
  have hJ := h.one.2.2.1 0
  have c1 : ∀ x : ℕ, x ≤ c * x := fun x => Nat.le_mul_of_pos_left _ (by omega)
  have sq : p.F ≤ p.F ^ 2 := Nat.le_self_pow (by norm_num) _
  have cu : p.F ^ 3 * p.below 0 ≤ p.F ^ 4 * p.below 0 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  have jf : p.J 0 ≤ p.F * p.J 0 := Nat.le_mul_of_pos_left _ (by omega)
  have f3 : p.F * p.J 0 ≤ p.F ^ 3 * p.J 0 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
  have f4 : p.F ≤ p.F * p.J 0 := Nat.le_mul_of_pos_right _ hJ
  have q3 := c1 (p.F ^ 3 * p.J 0)
  have q2 := c1 (p.F ^ 2)
  have q4 := c1 (p.F ^ 4 * p.below 0)
  refine ⟨⟨rfl, rfl⟩, ⟨by show 1 ≤ Js; omega, hJ, le_rfl, by show 1 ≤ Js; omega⟩, ?_, ?_, ⟨?_, ?_, h2⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, h.near⟩ <;> simp only [Par.right]
  · omega
  · omega
  · exact (Nat.mul_le_mul_left _ jf).trans f
  · exact (Nat.mul_le_mul_left _ (show 2 ≤ Js by omega)).trans h2
  · exact (Nat.mul_le_mul_left _ cu).trans b
  · omega
  · omega
  · omega
  · omega

theorem Num.Ok.mono {N : Num} {Jh Jl Jh' Jl' : ℕ} (h : N.Ok p c Jh Jl) (h1 : Jh' ≤ Jh) (h2 : Jl' ≤ Jl) : N.Ok p c Jh' Jl' := by
  have a1 := Nat.mul_le_mul_left (p.F ^ 3) h1
  have a2 := Nat.mul_le_mul_left (p.F ^ 4) h1
  have b1 := Nat.mul_le_mul_left p.F h2
  have b2 := Nat.mul_le_mul_left (p.F ^ 3) h2
  exact ⟨h.same, h.one, h.bins, h.roles, h.wide, (Nat.mul_le_mul_left _ a1).trans h.adopt, (Nat.add_le_add_left a2 _).trans h.high, ⟨(Nat.add_le_add_left b1 _).trans h.save.1, h.save.2⟩, (Nat.add_le_add_left b2 _).trans h.low, h.few⟩

/-- **At most `h` large steps remain for `m⁺ = X` records, at the level `i`** (D3); `k = (h, i)`. -/
def Par.Within (p : Par) (X : ℕ) (k : ℕ × ℕ) : Prop := k.2 ≤ p.d ∧ X ≤ p.S ^ 2 * p.F ^ k.1 ∧ X * p.J p.d ^ k.2 ≤ p.S ^ 2 * p.J p.d ^ p.d

end RangeLIS.Curve.Ind
