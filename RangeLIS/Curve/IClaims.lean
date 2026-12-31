import RangeLIS.Curve.INum

/-!
# THE INDUCTION HYPOTHESIS for the interior (D1), one structure

**Paper:** `sec:numbers`, `def:contract`.

`Claims N K A Z W r`: **all claims for one group with the numbers `N` of its level, for its life `r`, with the constant `K`.**  `Holds … N (h, i) …`: the same for every group with at most `h` remaining large steps at the level `i`, in every true history.

| text | here |
|---|---|
| D1, "The simultaneous claims at a large node"; rows 1 and 2, for a high layer and for the low crossing | `Rows.high`, `Rows.low`: `P_C S² ≤ K hi p`, `A_C S ≤ K p`; `P_C S² ≤ K lo p`, `A_C S ≤ K save p`; `p = S² y` records; in the interior `hi, lo, save = J_i, F³ J_i, F J_i` (`Par.num`) |
| row 3, (33) `I_h(m) ≲ m + S`; row 4, "Amortized real event work `S`", "prefix bounds after setup, for any initial part of a life" | `Paid`: `prices`, `inner`, `work`; together `Claims.total` |
| "The screen between **any** two dates costs `≲ 1+b+P_C+k` … constants except for `≲ k` flags" | `Serves.test`, for the raw factor of the group, for all `s ≤ t ≤ D` |
| P2, P3: the services for a family between the start of a period and any date of it | `Serves.desk`, for every row that contains the group and has the frozen family of the period |
| "P1 data for an incident external family … included"; D4 `≲ 1+N+NH`; O4 | `Claims.expose`, `Claims.opened` |
| "Save or private direct work"; O3 "assume direct entries"; (24) | `Serves.capture` |
| D2 (count, quotas, renewals), D3 (rank) | `Life.ruled`, `Place.Rank` |
| (25) `P'_G ≲ F³ J_i z_G` | follows from `Life.rows` by `High4.load_le`, see `Life.priced` |
| (34a) | `Kh` |

**What a price may contain.**  `K` is one power of the logarithm.  No bound here has a factor `g`, `b · P` or a product of two of `J, F, g, b`: the only products are `lo = F³ J_i` and `save = F J_i` in `Rows.low`, which are those of the table.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.PaperText.Below (bits)

/-! ### Constants and rank -/

/-- **(34a)**: `K_0 = (2L)^b`, `K_h = (2L)^b K_{h-1}^b`. -/
def Kh (L b : ℕ) : ℕ → ℕ
  | 0 => (2 * L) ^ b
  | h + 1 => (2 * L) ^ b * Kh L b h ^ b

/-- An upper bound `m⁺` for the records of a group until the date `now`: "Each sees at most the whole quota in new records". -/
def Place.cap (W : Truth) (I : Place) (now : ℕ) : ℕ := (I.pop W I.D₀).card + I.loc W now

/-- **At most `h` large steps remain, at the level `i`** (D3): each step to a child divides `m⁺ / S²` by at least `F`, a step at a high layer by at least `J_d`.  So at `h = 0` and at `i = d` the group has no large crossing. -/
def Place.Rank (W : Truth) (I : Place) (p : Par) (k : ℕ × ℕ) (now : ℕ) : Prop := p.Within (I.cap W now) k

/-! ### The claims for a whole life -/

/-- **The two rows of the table of D1**, for every large crossing generation: with `p` records at its birth.  A term is a high cell with all its layers (`≲ 1` many) or the one low cell; "an additive `1` is implicit". -/
structure Rows (N : Num) (K : ℕ) (M : Meaning) : Prop where
  few : ∀ s, ∀ g ∈ M.G.V s, ¬ g.dom.Small → g.terms.length ≤ K ∧ (g.terms.filter M.low).length ≤ 1
  high : ∀ s, ∀ g ∈ M.G.V s, ¬ g.dom.Small → ∀ C ∈ g.terms, M.low C = false →
    M.PC C * N.S ^ 2 ≤ K * N.hi * held (M.recs g.birth) g.dom ∧ M.AC C * N.S ≤ K * held (M.recs g.birth) g.dom
  low : ∀ s, ∀ g ∈ M.G.V s, ¬ g.dom.Small → ∀ C ∈ g.terms, M.low C = true →
    M.PC C * N.S ^ 2 ≤ K * N.lo * held (M.recs g.birth) g.dom ∧ M.AC C * N.S ≤ K * N.save * held (M.recs g.birth) g.dom

/-- What is true of a group for its whole life, without its programs. -/
structure Life (N : Num) (K : ℕ) (W : Truth) (I : Place) (now : ℕ) (M : Meaning) : Prop where
  shows : Shows W I M.G now
  good : M.G.Good K
  levels : M.G.levels ≤ K
  /-- the rule of D2, with `S ≲ Q_s`; `M Q_s ≤ S`: a generation of a small triangle ends before its sample can be stale (B3) -/
  ruled : ∃ Qs, Ruled M.G N.S Qs M.recs ∧ Qs * Sample.bins W.n ≤ N.S ∧ N.S ≤ K * Qs
  start : M.recs 0 = (I.pop W I.D₀).image Prod.snd
  rows : Rows N K M

/-- The accounts of a life (D6), for each generation: its birth, its retirement, and the events of its life until a date of the clock.  Only for statements. -/
structure Accounts where
  born : Gen → ℕ
  fin : Gen → ℕ → ℕ
  spent : Gen → ℕ → ℕ

/-- **Rows 3 and 4 of the table**: all steps so far are in the accounts, after every prefix of the life. -/
structure Paid (N : Num) (K : ℕ) {A : Maker} (W : Truth) (r : Script A) (M : Meaning) (a : Accounts) : Prop where
  /-- births, (34) and B5, and retirements, (11) -/
  prices : Prices M.G N.S K M.recs a.born a.fin
  /-- inside the lives: `δ` for an event, the periods at the rate `ρ`, `U` for an event of a child -/
  inner : ∃ δ ρ U m, (δ ≤ K * N.S ∧ ρ ≤ K * N.S ∧ U ≤ K * N.S ∧ m ≤ K) ∧ ∀ t, ∀ g ∈ M.G.made t, Inner δ ρ U m (M.G.count g.dom g.birth (M.G.last g t)) (a.spent g t)
  /-- "Costs per real event are prefix bounds" -/
  work : ∀ k D, r.Upto k D → r.work W.seed k ≤ ∑ g ∈ M.G.made (r.I.loc W D), (a.born g + a.spent g (r.I.loc W D)) + ∑ g ∈ M.G.closed (r.I.loc W D), a.fin g (M.G.last g (r.I.loc W D))

/-! ### The claims at a present date -/

/-- The raw transfer of a group at two dates, as a factor of S2. -/
def Place.raw (W : Truth) (I : Place) (s t : ℕ) : Factor := ⟨fun x j => I.d ≤ x ∧ x ≤ j ∧ j ≤ I.e, fun b => I.score W (if b then t else s)⟩

/-- `P'_G` at the date `D`: the sum of `P_C` over the large terms, (25). -/
def Meaning.load (M : Meaning) (W : Truth) (I : Place) (D : ℕ) : ℕ := High4.load M.G M.PC (I.loc W D)

/-- The same sum of `A_C`. -/
def Meaning.save (M : Meaning) (W : Truth) (I : Place) (D : ℕ) : ℕ := High4.load M.G M.AC (I.loc W D)

/-- **The row `R` has the group `I` at its place `k`**, between the start `π` of a period and the date `t`, with the frozen family of that period.  `way`: "Between the two families allow `D` masks in H", through families with increasing differences. -/
structure Fits (R : Pass.Row) (k : ℕ) (W : Truth) (I : Place) (φ : Fam) (π t D : ℕ) : Prop where
  good : R.Good D
  place : k < R.g ∧ R.d = I.d ∧ R.e = I.e
  names : R.a k = φ.n₀ ∧ R.n₁ = φ.n₁ ∧ ∀ i, φ.n₀ ≤ i → i ≤ φ.n₁ → R.l i = φ.lo i
  frozen : ∀ i x, (R.shape k).Feas i x → R.F k false i x = φ.f π i x
  group : ∀ x j, R.pairs.Feas x j → R.M k false x j = I.score W π x j ∧ R.M k true x j = I.score W t x j
  way : High.Way (R.shape k) D (R.F k false) (R.F k true)
  /-- the inputs at the date `t` get the same steep continuation below their clips -/
  steps : ∀ i x, (R.shape k).Feas i x → (R.shape k).Feas i (x + 1) → R.F k true i (x + 1) ≤ R.F k true i x + 1
  /-- some bound by a power of `n`, for the lengths of the searches -/
  size : D ≤ W.n ^ 2 + W.es.length

/-- **What the state after `k` commands offers at the present date `D`.** -/
structure Serves (N : Num) (K : ℕ) (A : Maker) (Z : Spec A) (W : Truth) (r : Script A) (M : Meaning) (k D : ℕ) : Prop where
  /-- S2 with T5: the raw tests between **all** pairs of dates; at most `K c` failures for `c` events in between; the notes are those of the two dates, whatever call has returned them -/
  test : ∀ s t, r.I.D₀ ≤ s → s ≤ t → t ≤ D → let c := (r.I.own W s t).length
    TestGood (fun _ => r.I.raw W s t) (fun _ b => M.note (if b then t else s)) 0 (A.test (r.play W.seed k) s t) (K * c) K (K * (c + 1) + K * (M.load W r.I s + M.load W r.I t))
  /-- P2 and P3 for **every** period and every date of it, the closing date included -/
  desk : ∀ π π', r.Period k D π π' → ∀ t, π ≤ t → t ≤ π' → ∀ R j m, Fits R j W r.I r.φ π t m →
    (A.desk (r.Q k) (r.play W.seed k) π t).Good R (M.note t) j K K m (r.I.own W π t).length (K * (M.load W r.I π + M.load W r.I t))
  /-- O3 at any date of the life: the direct data for `≲ 1 + m⁺/S + Σ A_C`; `≲ 1 + m⁺/S` terms and pivots, (24) -/
  capture : ∀ t, r.I.D₀ ≤ t → t ≤ D → let C := A.capture (r.play W.seed k) t
    C.cost * N.S ≤ K * (N.S + (M.recs (r.I.loc W t)).card) + K * N.S * M.save W r.I t ∧
    ∃ cand w, (A.block C.val).Good (Z.means C.val) cand (r.I.score W t) r.I.d r.I.e K K w (2 * W.n) ∧ (A.block C.val).N ≤ W.n ^ 4 ∧ (A.block C.val).weight w * N.S ≤ K * (N.S + (M.recs (r.I.loc W t)).card)
  /-- E1: used at the root only -/
  door : ∀ t, r.I.D₀ ≤ t → t ≤ D → (A.door (r.play W.seed k) t).Good M.G (r.I.loc W t) N.S M.PC K N.V N.q

/-- The unit steps in a list of changes, and its length. -/
def unitsOf (L : List Shift) : ℕ := (L.map fun u => u.2.2.2.natAbs + 1).sum

/-- **THE INDUCTION HYPOTHESIS for one group.**  One meaning for the whole life; at every present date the state then serves all dates until then. -/
structure Claims (N : Num) (K : ℕ) (A : Maker) (Z : Spec A) (W : Truth) (r : Script A) : Prop where
  life : Life N K W r.I r.now (Z.of W r)
  serves : ∀ k D, r.Upto k D → Serves N K A Z W r (Z.of W r) k D
  paid : ∃ a, Paid N K W r (Z.of W r) a
  /-- a new family of real names, `≲ 1 + N + N H`; the first one belongs to the birth, `≲ m + S` -/
  expose : ∀ k D L, r.cs[k]? = some (D, .expose L) → r.price W.seed k ≤ K * (1 + (r.φ.n₁ + 1 - r.φ.n₀).toNat + unitsOf L) + if r.starts k = [] then K * ((r.I.pop W r.I.D₀).card + N.S) else 0
  /-- a new artificial family; the sweep itself is the parent's, (20) -/
  opened : ∀ k D C V, r.cs[k]? = some (D, .open_ C V) → r.price W.seed k * N.S ≤ K * (N.S + ((Z.of W r).recs (r.I.loc W D)).card)

/-- **The induction hypothesis**: for every group with the numbers `N` that is used rightly in a true history, with at most `k.1` remaining large steps at the level `k.2`.  `κ₀` is the price of a lent read.  In the interior `N = p.num k.2`. -/
def Holds (B : ℕ) (p : Par) (N : Num) (k : ℕ × ℕ) (κ₀ K : ℕ) (A : Maker) (Z : Spec A) : Prop :=
  ∀ W : Truth, W.Ok B → W.n = p.n → ∀ r : Script A, r.Right Z W p.S κ₀ → r.I.Rank W p k r.now → Claims N K A Z W r

end RangeLIS.Curve.Ind
