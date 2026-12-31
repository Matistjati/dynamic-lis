import RangeLIS.PaperText.UniformBudget
import RangeLIS.PaperText.YGrowPr
import RangeLIS.CubeBlock.SizeNums

/-!
# Theorem 1.1 of paper 1 for one program that computes its parameters: the program

**Paper:** Theorem 1.1 of paper 1, `thm:cube-amortised`.  The programs `Whole.cubePreW partsT`, `Whole.cubeAssignW partsT`, `Whole.cubeRunW partsT` and `Whole.cubePre partsT`, `Whole.cubeRun partsT` of `thm_cube_text` and `thm_cube_amortised_text` are given the
parameters `S`, `Q`, the number of bits of a random number, the limit for the rounds of the walk, and the budget.  Here is a program that gets `n`, `U`, the array, a stream of random bits, and three natural numbers: `k`, `e` (the price, `Price`) and `q` (for `B`).

* **`numsT`** computes all parameters, with counted steps (`UniformNums.lean`, `UniformBudget.lean`); they are stored (`Params`).
* `preU`, `assignU`, `runU`: preprocessing, an assignment with its report, the run, for Theorem 1.1 of paper 1; `preA`, `assignA`, `runA` for `thm:cube-amortised`.  They read the stored numbers.
* All these are `def`s that Lean compiles; there is no real number in them.  The types of the states speak of the old programs; the proofs that the stored numbers are the right ones (`IsParams`) are used only for that.

The height of the trees of the cells and the number of their leaves, which `orderL` (`DBackProg.lean`) has as expressions, are computed here, too: `orderU`, `initU`.
-/

set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Uniform

open RangeLIS.PaperText RangeLIS.PaperText.Cube Steps DynLIS.CubeOuter DynLIS.CubeBlock RangeLIS.PaperText.Uni

/-! ## The scores, with the price as an argument -/

/-- `scoresT`, with the same programs, as a `def` that can be compiled. -/
def scoresU {S M Y τ : ℕ} (hS : 1 ≤ S) (hτ : partsT_k * lg (M + Y) ^ partsT_e ≤ τ) : Scores S M Y τ (τ * S) (fun D r => τ * (S + (r + 1) * (1 + D / S))) where
  σ1 := Short
  σ2 := Option (K9.Face Nums.LegS)
  rt := read1 M Y
  ra := readFirstT legsT S M Y
  rb := readSecondT legsT S M Y
  tg1 := event1 M Y
  tg2 := eventLT legsT S M Y
  is1 := Is1 M Y
  is2 := IsLT invT S M Y
  rt_ok := (scoresT hS hτ).rt_ok
  ra_ok := (scoresT hS hτ).ra_ok
  rb_ok := (scoresT hS hτ).rb_ok
  keep1 := (scoresT hS hτ).keep1
  keep2 := (scoresT hS hτ).keep2
  tg1_ok := (scoresT hS hτ).tg1_ok
  tg2_ok := (scoresT hS hτ).tg2_ok

/-- `scoreBuildT`, with the same programs. -/
def buildU {S M Y τ : ℕ} (hS : 1 ≤ S) (hτ : partsT_k * lg (M + Y) ^ partsT_e ≤ τ) : ScoreBuild (scoresU hS hτ) τ where
  mk1 := build1 M Y
  mk2 l W D R := buildLT legsT S M Y l W D R
  mk1_ok := (scoreBuildT hS hτ).mk1_ok
  mk2_ok := (scoreBuildT hS hτ).mk2_ok

/-! ## The trees of the cells, with their height as an argument -/

section order
variable {c : Par} {Q τ b1 lam β : ℕ} {b2 : ℕ → ℕ → ℕ} {Sc : Scores c.S c.M c.Y τ b1 b2} {Dc : Dict c.Y τ}

/-- `orderL` (`DBackProg.lean`) with the height `h` of the trees of the cells and the number `p = 2^h` of their leaves as arguments; there they are the expressions `rowH c` and `2 ^ rowH c`. -/
def orderU (Jb : RowBuilder c Q Sc Dc lam β) (χ : Fin Q → ℕ) (a : Array (Option ℤ)) (tl : Array Dc.δ) (h p : ℕ) :
    ℕ → ℕ → Array Slow.Row → Array (JobW Q Sc Dc) → Steps (Array Slow.Row × Array (JobW Q Sc Dc))
  | 0, _, rw, jb => do tick; return (rw, jb)
  | m+1, k, rw, jb => do
    tick
    let row ← Slow.rowS a (min ((k+1) * c.M) c.n + 1) h p (k * c.M + 1)
    let rw' ← writeA rw (k+1) row
    let l ← replicateL (c.M + 2) (default : Item Dc)
    let q ← toArrayL l
    let jb' ← writeA jb (k+1) (orderW Jb χ row (k+1) tl[k]! q)
    orderU Jb χ a tl h p m (k+1) rw' jb'

theorem orderU_eq (Jb : RowBuilder c Q Sc Dc lam β) (χ : Fin Q → ℕ) (a : Array (Option ℤ)) (tl : Array Dc.δ) :
    ∀ m k rw jb, orderU Jb χ a tl (rowH c) (2 ^ rowH c) m k rw jb = orderL Jb χ a tl m k rw jb
  | 0, _, _, _ => rfl
  | m+1, k, rw, jb => by simp only [orderU, orderL, orderU_eq Jb χ a tl m]

/-- `initW` with `orderU`. -/
def initU {β' : ℕ} (Bd : Builder c Q Sc Dc lam β') (Jb : RowBuilder c Q Sc Dc lam β) (χ : Fin Q → ℕ) (a : Array (Option ℤ)) (h p : ℕ) : Steps (WSt c Q Sc Dc) := do
  let T ← initT Bd χ a
  let l1 ← replicateL (c.n' + 1) (Slow.Row.cell none)
  let rw ← toArrayL l1
  let l2 ← replicateL (c.n' + 1) (default : JobW Q Sc Dc)
  let jb ← toArrayL l2
  let r ← orderU Jb χ a T.tl h p c.n' 0 rw jb
  return ⟨T.A, T.tl, T.cp, r.1, r.2⟩

theorem initU_eq {β' : ℕ} (Bd : Builder c Q Sc Dc lam β') (Jb : RowBuilder c Q Sc Dc lam β) (χ : Fin Q → ℕ) (a : Array (Option ℤ)) : initU Bd Jb χ a (rowH c) (2 ^ rowH c) = initW Bd Jb χ a := by
  simp only [initU, initW, orderU_eq]

end order

/-- `τ` is large enough for `c`. -/
structure Enough (c : Par) (τ : ℕ) : Prop where
  dict : dictCost c.Y ≤ τ
  score : partsT_k * lg (c.M + c.Y) ^ partsT_e ≤ τ

section general
variable (c : Par) (hS : 1 ≤ c.S) (Q : ℕ) (τ : ℕ) (hτ : Enough c τ)

abbrev ScU : Scores c.S c.M c.Y τ (τ * c.S) (fun D r => τ * (c.S + (r + 1) * (1 + D / c.S))) := scoresU hS hτ.score
abbrev DcU : Dict c.Y τ := treeDict c.Y hτ.dict

/-- The build of a copy, for preprocessing and for a job. -/
def bdU : Builder c Q (ScU c hS τ hτ) (DcU c τ hτ) (lgY c.Y) (buildPrice Q c.M (lgY c.Y) τ (planPrice Q τ c.M c.Y τ)) :=
  (planner (buildU (τ := τ) hS hτ.score) (DcU c τ hτ) Q hS).builder hS (Nat.succ_pos _) (lgY_ok _)
@[inherit_doc bdU] def jbU : RowBuilder c Q (ScU c hS τ hτ) (DcU c τ hτ) (lgY c.Y) (rowPriceW Q c.M (lgY c.Y) τ (planPrice Q τ c.M c.Y τ)) :=
  rowBuilder (buildU (τ := τ) hS hτ.score) (DcU c τ hτ) Q hS (Nat.succ_pos _) (lgY_ok _)

/-- The random numbers from the stream: number `q` has the bits `q b, …, q b + b - 1`. -/
def coinsU (M Q b : ℕ) (w : GrowList.Bits) : Coins M Q := fun q i => w (i + b * q)

/-- **The random numbers**: `drawS`, with the bits read from the stream. (`drawS` tests every index against `bits M`, which is not needed.) -/
def drawU (w : GrowList.Bits) (Q b : ℕ) : Steps (Array ℕ) := do
  let l ← traverseL (fun q => numS (fun i => (w (i + b * q) : ℕ)) b 0) (List.range Q)
  toArrayL l

theorem numS_congr {f g : ℕ → ℕ} : ∀ (m x : ℕ), (∀ i < m, f i = g i) → numS f m x = numS g m x
  | 0, _, _ => rfl
  | m+1, x, h => by unfold numS; rw [h m (Nat.lt_succ_self m), numS_congr m _ fun i hi => h i (by omega)]

theorem traverseL_congr {α β : Type} {f g : α → Steps β} : ∀ l : List α, (∀ a ∈ l, f a = g a) → traverseL f l = traverseL g l
  | [], _ => rfl
  | a :: l, h => by unfold traverseL; rw [h a (List.mem_cons_self ..), traverseL_congr l fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem drawU_eq (M Q : ℕ) (w : GrowList.Bits) : drawU w Q (bits M) = drawS (coinsU M Q (bits M) w) (bits M) := by
  unfold drawU drawS
  rw [traverseL_congr (List.range Q) fun q hq => numS_congr (bits M) 0 fun i hi => ?_]
  rw [Coins.bit, dif_pos ⟨List.mem_range.1 hq, hi⟩]; rfl

/-- `cubePreW`, with the numbers `c`, `Q`, `b`, `h`, `p`. -/
def preWG (b h p : ℕ) (w : GrowList.Bits) (a : Array (Option ℤ)) : Steps (Array ℕ × WSt c Q (ScU c hS τ hτ) (DcU c τ hτ)) := do
  let x ← drawU w Q b
  let T ← initU (bdU c hS Q τ hτ) (jbU c hS Q τ hτ) (rndOf Q x) a h p
  return (x, T)

/-- `cubeAssignW`, with the numbers `c`, `Q`, `N`, `g`. -/
def assignWG (N g : ℕ) (x : Array ℕ) (a : ℕ × ℤ) (T : WSt c Q (ScU c hS τ hτ) (DcU c τ hτ)) : Steps (WSt c Q (ScU c hS τ hτ) (DcU c τ hτ) × ℕ) :=
  assignW (jbU c hS Q τ hτ) (rndOf Q x) N g a T

/-- `cubePre`. -/
def preTG (b : ℕ) (w : GrowList.Bits) (a : Array (Option ℤ)) : Steps (Array ℕ × TSt c Q (ScU c hS τ hτ) (DcU c τ hτ)) := do
  let x ← drawU w Q b
  let T ← initT (bdU c hS Q τ hτ) (rndOf Q x) a
  return (x, T)

/-- One assignment of `cubeRun`. -/
def assignTG (N : ℕ) (x : Array ℕ) (a : ℕ × ℤ) (T : TSt c Q (ScU c hS τ hτ) (DcU c τ hτ)) : Steps (TSt c Q (ScU c hS τ hτ) (DcU c τ hτ) × ℕ) :=
  assignT (bdU c hS Q τ hτ) (rndOf Q x) N a T
end general

/-! ## The numbers -/

/-- **The two constants of the price**: natural numbers, with the proof that they are those of `priceT`. -/
structure Price where
  k : ℕ
  e : ℕ
  hk : partsT_k = k
  he : partsT_e = e

/-- They exist. -/
noncomputable def thePrice : Price := ⟨_, _, rfl, rfl⟩

/-- What preprocessing computes: `S`, `Q`, the bits of a random number, the limit for the walk, the budget, the price (not read), the height of the trees of the cells, and `2` to the height. -/
structure Params where
  S : ℕ
  Q : ℕ
  b : ℕ
  N : ℕ
  g : ℕ
  τ : ℕ
  h : ℕ
  p : ℕ

/-- They are the right ones: those of `thm_cube_text`, with `Q = q·lg n`. -/
structure IsParams (q n U : ℕ) (k : Params) : Prop where
  S : k.S = (cubePar n U).S
  Q : k.Q = q * lg n
  b : k.b = bits (cubePar n U).M
  N : k.N = 4 * (cubePar n U).S * (q * lg n) + (cubePar n U).S + 2
  g : k.g = Whole.cubeBudget partsT (cubePar n U) (q * lg n)
  τ : k.τ = Whole.unitCost partsT (cubePar n U)
  h : k.h = rowH (cubePar n U)
  p : k.p = 2 ^ rowH (cubePar n U)

/-- **All parameters**, from `n`, `U`, and the constants `k`, `e`, `q`. -/
def numsT (k e q n U : ℕ) : Steps Params := do
  tick
  let l ← lgT n
  let x ← rootT n 3 1 l
  let S := max 2 x
  let b ← clogT (1600 * S ^ 2)
  let g ← Whole.budT k e ⟨n, U, S⟩ (q * l)
  let h ← logT (S ^ 2) (S ^ 2)
  let p ← powT 2 (h + 1)
  return ⟨S, q * l, b, 4 * S * (q * l) + S + 2, g.1, g.2, h + 1, p⟩

theorem numsT_spec (κ : Price) (q U : ℕ) {n : ℕ} (hn : 1 ≤ n) : IsParams q n U (numsT κ.k κ.e q n U).val ∧
    (numsT κ.k κ.e q n U).cost ≤ 6 * lg n + bits (cubePar n U).M + 8 * logs (cubePar n U) + κ.e + 4 := by
  obtain ⟨k, e, rfl, rfl⟩ := κ
  obtain ⟨l1, l2⟩ := lgT_spec n
  have r1 := root_rpow hn (by norm_num : 1 ≤ 3)
  have r2 := (rootT_spec hn (by norm_num : 1 ≤ 3) le_rfl).2
  have x : max 2 (rootT n 3 1 (lg n)).val = (cubePar n U).S := by
    rw [r1]; change _ = max 2 ⌈(n : ℝ) ^ (1 / 3 : ℝ)⌉₊; norm_num
  have hc : (⟨n, U, (cubePar n U).S⟩ : Par) = cubePar n U := rfl
  have hM : (cubePar n U).S ^ 2 = (cubePar n U).M := rfl
  have M1 : 1 ≤ (cubePar n U).M := Nat.one_le_pow _ _ (cubePar_one n U)
  obtain ⟨b1, b2⟩ := clogT_spec (m := 1600 * (cubePar n U).M) (by omega)
  obtain ⟨g1, g2⟩ := Whole.budT_spec partsT (cubePar n U) (q * lg n)
  have b2' : (clogT (1600 * (cubePar n U).M)).cost ≤ bits (cubePar n U).M := b2
  have g1' : (Whole.budT partsT_k partsT_e (cubePar n U) (q * lg n)).val = _ := g1
  have g2' : (Whole.budT partsT_k partsT_e (cubePar n U) (q * lg n)).cost ≤ 6 * logs (cubePar n U) + partsT_e + 2 := g2
  obtain ⟨o1, o2⟩ := logT_spec (cubePar n U).M (cubePar n U).M (by omega)
  have p1 := powT_spec 2 (Nat.log 2 (cubePar n U).M + 1)
  have lo : Nat.log 2 (cubePar n U).M + 4 ≤ logs (cubePar n U) := by unfold logs; omega
  constructor
  · simp only [numsT, val_bind, val_pure, l1, x, hc, hM, b1, g1', o1, p1.1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [numsT, cost_bind, cost_tick, cost_pure, l1, x, hc, hM, o1, p1.2]
    omega

/-- A program with a proof about its value: the same value and the same steps. -/
def proved {α : Type} {p : α → Prop} (s : Steps α) (h : p s.val) : Steps {x : α // p x} := ⟨⟨s.val, h⟩, s.cost⟩

/-! ## The program -/

variable {q n U : ℕ}

/-- The state for Theorem 1.1 of paper 1: the parameters; the random numbers; the array, the trees, the copies and the jobs. -/
abbrev StU (q n U : ℕ) : Type := {k : Params // IsParams q n U k} × Whole.CubeStateW partsT (cubePar n U) (cubePar_one n U) (q * lg n)
@[inherit_doc StU] abbrev StA (q n U : ℕ) : Type := {k : Params // IsParams q n U k} × Whole.CubeState partsT (cubePar n U) (cubePar_one n U) (q * lg n)

theorem enough {k : Params} (h : IsParams q n U k) : Enough ⟨n, U, k.S⟩ k.τ := by
  obtain ⟨S, Q, b, N, g, τ⟩ := k
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h6
  exact ⟨le_max_left _ _, le_max_right _ _⟩

theorem one_le {k : Params} (h : IsParams q n U k) : 1 ≤ k.S := h.S ▸ cubePar_one n U

/-- The states for the computed numbers are those of the old programs. -/
theorem stateW_eq {k : Params} (h : IsParams q n U k) :
    WSt ⟨n, U, k.S⟩ k.Q (ScU ⟨n, U, k.S⟩ (one_le h) k.τ (enough h)) (DcU ⟨n, U, k.S⟩ k.τ (enough h)) =
      WSt (cubePar n U) (q * lg n) (Whole.cubeScores partsT (cubePar n U) (cubePar_one n U)) (Whole.cubeDict partsT (cubePar n U)) := by
  obtain ⟨S, Q, b, N, g, τ⟩ := k
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id h
  dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h6
  rfl
@[inherit_doc stateW_eq] theorem stateT_eq {k : Params} (h : IsParams q n U k) :
    TSt ⟨n, U, k.S⟩ k.Q (ScU ⟨n, U, k.S⟩ (one_le h) k.τ (enough h)) (DcU ⟨n, U, k.S⟩ k.τ (enough h)) =
      TSt (cubePar n U) (q * lg n) (Whole.cubeScores partsT (cubePar n U) (cubePar_one n U)) (Whole.cubeDict partsT (cubePar n U)) := by
  obtain ⟨S, Q, b, N, g, τ⟩ := k
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id h
  dsimp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h6
  rfl

/-- **Preprocessing**: compute the parameters, draw the random numbers from the stream `w`, build. -/
def preU (κ : Price) (q U : ℕ) {n : ℕ} (hn : 1 ≤ n) (w : GrowList.Bits) (a : Array (Option ℤ)) : Steps (StU q n U) := do
  let k ← proved (numsT κ.k κ.e q n U) (numsT_spec κ q U hn).1
  let T ← cast (by rw [stateW_eq k.2]) (preWG ⟨n, U, k.1.S⟩ (one_le k.2) k.1.Q k.1.τ (enough k.2) k.1.b k.1.h k.1.p w a)
  return (k, T)
@[inherit_doc preU] def preA (κ : Price) (q U : ℕ) {n : ℕ} (hn : 1 ≤ n) (w : GrowList.Bits) (a : Array (Option ℤ)) : Steps (StA q n U) := do
  let k ← proved (numsT κ.k κ.e q n U) (numsT_spec κ q U hn).1
  let T ← cast (by rw [stateT_eq k.2]) (preTG ⟨n, U, k.1.S⟩ (one_le k.2) k.1.Q k.1.τ (enough k.2) k.1.b w a)
  return (k, T)

/-- **One assignment** `A[h] := y`, `a = (h, y)`, with its report; it reads the stored parameters `S`, `Q`, `N`, `g`. -/
def assignU (k : {k : Params // IsParams q n U k}) (x : Array ℕ) (a : ℕ × ℤ) :
    WSt (cubePar n U) (q * lg n) (Whole.cubeScores partsT (cubePar n U) (cubePar_one n U)) (Whole.cubeDict partsT (cubePar n U)) →
      Steps (WSt (cubePar n U) (q * lg n) (Whole.cubeScores partsT (cubePar n U) (cubePar_one n U)) (Whole.cubeDict partsT (cubePar n U)) × ℕ) :=
  cast (by rw [stateW_eq k.2]) (assignWG ⟨n, U, k.1.S⟩ (one_le k.2) k.1.Q k.1.τ (enough k.2) k.1.N k.1.g x a)
@[inherit_doc assignU] def assignA (k : {k : Params // IsParams q n U k}) (x : Array ℕ) (a : ℕ × ℤ) :
    TSt (cubePar n U) (q * lg n) (Whole.cubeScores partsT (cubePar n U) (cubePar_one n U)) (Whole.cubeDict partsT (cubePar n U)) →
      Steps (TSt (cubePar n U) (q * lg n) (Whole.cubeScores partsT (cubePar n U) (cubePar_one n U)) (Whole.cubeDict partsT (cubePar n U)) × ℕ) :=
  cast (by rw [stateT_eq k.2]) (assignTG ⟨n, U, k.1.S⟩ (one_le k.2) k.1.Q k.1.τ (enough k.2) k.1.N x a)

/-- **The run**: `i` assignments of the adversary, each by `assignU`: the state, and the list of the reports. -/
def runU (T : StU q n U) (adv : List ℕ → ℕ × ℤ) :
    ℕ → Steps (WSt (cubePar n U) (q * lg n) (Whole.cubeScores partsT (cubePar n U) (cubePar_one n U)) (Whole.cubeDict partsT (cubePar n U)) × List ℕ)
  | 0 => pure (T.2.2, [])
  | i+1 => do
    let r ← runU T adv i
    let s ← assignU T.1 T.2.1 (adv r.2) r.1
    return (s.1, r.2 ++ [s.2])
@[inherit_doc runU] def runA (T : StA q n U) (adv : List ℕ → ℕ × ℤ) :
    ℕ → Steps (TSt (cubePar n U) (q * lg n) (Whole.cubeScores partsT (cubePar n U) (cubePar_one n U)) (Whole.cubeDict partsT (cubePar n U)) × List ℕ)
  | 0 => pure (T.2.2, [])
  | i+1 => do
    let r ← runA T adv i
    let s ← assignA T.1 T.2.1 (adv r.2) r.1
    return (s.1, r.2 ++ [s.2])

end RangeLIS.PaperText.Cube.Uniform
