module

public import RangeLIS.LowerWhole.Auto

/-!
# Paid parity reports and random masks

The paid script of `lenProg` already handles an isolated hit. In fact it suffices to isolate
one list containing hits (`Block.query_isolated`). Give each list a random binary rank. For each
power of two, keep the lists of smaller rank. A row is positive if at least one masked report
differs in parity from the empty value `target - 1`.

One rank table per trial suffices for all vectors and tiles. All masks share the same voters'
coins, independent of the ranks. We keep separate structure states for different masks. Thus
each state sees one ordinary paid script per vector, even for the mask that keeps nothing.

Charges are those of `randTile` for each mask and `tiled` once. The per-operation charge covers
a test on the list rank for each candidate and an OR for each row. Filling the rank tables
takes `O(n log²(n+1))` bit operations, covered by the matrix input charge for `kb ≥ 1`.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

/-- Only the low bit of each paid report is used. -/
def maskProg : Prog :=
  { lenProg with
    mod := (· % 2)
    read := fun b ans => List.zipWith (fun (r : Frame) (l : ℕ) =>
      decide ((l : ℤ) = r.threshold % 2)) (b.sweep b.C.toNat) ans }

namespace Masks

/-- For `n ≥ 1` the smallest retention probability lies in `[1/(4n), 1/(2n))`. -/
def bits (n : ℕ) := Nat.log 2 n + 2

abbrev Ranks (n : ℕ) := Fin n → Fin (2 ^ bits n)
abbrev Tables (n : ℕ) := Fin (copiesHalf n) → Ranks n
abbrev Trial (n : ℕ) := Fin (copiesHalf n) × Fin (bits n + 1)

/-- The cutoff `2^h` keeps a list precisely when its rank is below it. -/
def keep {n : ℕ} (u : Ranks n) (h : ℕ) (a : ℤ) : Bool :=
  if ha : (a - 1).toNat < n then decide ((u ⟨_, ha⟩).val < 2 ^ h) else false

def masked (m : ℤ → Bool) (v : Vector) : Vector := fun a r => m a && v a r

def masks {n : ℕ} (u : Tables n) (t : Trial n) : ℤ → Bool := keep (u t.1) t.2

/-- Parallel simulations of one tile. For each row OR the outputs across masks. -/
def bundle {ι : Type} [Fintype ι] (m : ι → ℤ → Bool) (T : TileAlg) : TileAlg where
  State := Block × (ι → T.State)
  pre b := ((b, fun _ => (T.pre b).1), Fintype.card ι * (T.pre b).2)
  step st v :=
    let r := fun t => T.step (st.2 t) (masked (m t) v)
    (((List.range st.1.C.toNat).map (fun i => decide (∃ t, (r t).1.1.getD i false = true)),
      (st.1, fun t => (r t).1.2)), ∑ t, (r t).2)

/-- Three times as many voters as for one unmasked run. -/
def half (n : ℕ) := 3 * copiesHalf n

end Masks

/-- Paid parity reduction with dyadic masks. The two seed components are independent. -/
def rmasksAlg (kb x y H : ℕ) (D : RWLStruct) (cP : ℕ) (KP cU a b : ℚ) : ROMvAlg where
  Seed n := Masks.Tables n ×
    (Fin (2 * Masks.half n) → D.Coin (horizonW lenProg (sizes x y H n) n))
  seedFin _ := inferInstance
  seedNe _ := inferInstance
  alg n seed := tiled kb (sizes x y H) (Masks.bundle (Masks.masks seed.1)
    (randTile kb maskProg D (horizonW lenProg (sizes x y H n) n) (2 * Masks.half n) seed.2
      (budPreQ cP KP) (fun N A R => budPreQ cP KP N + budRunQ cU a b n N A R)))

end RangeLIS.Lower.Whole
