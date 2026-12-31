import RangeLIS.PaperText.QSizes

/-!
# The frame for `S` as a free number (programs only)

`indexQ O K e a c S`: the index for the grid with the given number `S`.  Events and queries are those of the library (`pushF`, `askF`), with an epoch `O`; only preprocessing is new (`startQ`):

* "Independently draw `Q` uniform `b₀`-bit integers once": `drawS`.
* the numbers `R`, `H`, `E`, `G` from `n` and `S`; `⌊√(n/S)⌋` by bisection (`rootS`).
* "Keep a separate copy of the slot contents in which the events are carried out one at a time": `cellsS`.
* "cap setup, every query and every prefix of events of an epoch at the proved bounds": with `u = K lg^e n` the limits are `u S E` for an epoch, `u S` for each event (what an event does not use is kept for the next ones and for the next epoch), and `u (R⁴ + √(n/S))` for a query.

`textQ srv leaf low high K e a c S` is the whole program, for any file `srv` and any structures of the three kinds of outer terms.
-/

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps
open RangeLIS.BelowHalf (Service Index)
open RangeLIS.BelowHalf.Frame (Env TermOps EpochOps Frame renewS pushF askF powS cellsS epochOps joinT)
open RangeLIS.BelowHalf.Guard (stopS)
open RangeLIS.BelowHalf.Odds (drawS)
open RangeLIS.SqrtIndel (digitsS)

/-- The integer root of `m` by bisection: `r` is the part found so far, `b` the next binary place; the first argument is the number of places left. -/
def rootS : ℕ → ℕ → ℕ → ℕ → Steps ℕ
  | 0, _, r, _ => do tick; return r
  | f + 1, b, r, m => do
    tick
    if (r + b) * (r + b) ≤ m then rootS f (b / 2) (r + b) m else rootS f (b / 2) r m

/-- **Preprocessing**, for the given number `S`. -/
def startQ (O : EpochOps) (K e a c S : ℕ) (bits : List Bool) (n : ℕ) (own : Array (Option ℕ)) : Steps (Frame O.State) := do
  tick
  let ws ← drawS a c n bits
  let L ← digitsS (n + 2)
  let p ← powS L e
  let l ← cellsS own own.size []
  let M ← toArrayL l
  let b ← powS 2 L
  let q ← rootS (L + 1) b 0 (n / S)
  let r := sizeR n S
  let env : Env := envQ n S (2 * own.size) ws
  let x ← stopS (K * p * (S * env.E)) (renewS O env M)
  return ⟨env, K * p * S, K * p * (r * r * (r * r) + q), M, 0, 0, x⟩

/-- **The index for the grid**, for the given number `S`. -/
def indexQ (O : EpochOps) (K e a c S : ℕ) : Index (List Bool) where
  State := Frame O.State
  build := startQ O K e a c S
  push := pushF O
  ask := askF O

/-- An epoch: the outer partition with cutoff `S²` and scale `H = S R²`, and a structure for each term. -/
def epochQ (leaf low high : TermOps) : EpochOps := epochOps (joinT leaf low high)

/-- **The whole program.** -/
def textQ (srv : Index (List Bool) → Service (List Bool)) (leaf low high : TermOps) (K e a c S : ℕ) : Service (List Bool) := srv (indexQ (epochQ leaf low high) K e a c S)

end RangeLIS.PaperText.Below.Trade
