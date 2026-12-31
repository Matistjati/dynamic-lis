module

public import RangeLIS.LowerWhole.MasksDefs
public import Tests.LowerVacuityParity
public meta import RangeLIS.LowerWhole.MasksDefs
public meta import Tests.LowerVacuityParity

/-!
# Tests for paid parity

Two hits on the same line raise the length by two. Keeping either of the two lists
isolates a hit. Equal ranks prevent isolation. All five voters use the same mask.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

/-- Reports a single bit and flips it on one seed out of three. -/
def paidBit : RWLStruct where
  State := Fin 3 × List ℤ
  Coin _ := Fin 3
  coinFin _ := inferInstance
  coinNe _ := inferInstance
  build _ ω a := ((ω, a), a.length)
  assign s p y := ((s.1, s.2.set p y), 1)
  report s := (((if s.1 = 0 then fast s.2 + 1 else fast s.2) % 2, s), 1)

namespace Masks

def collision := blockOf 1 2 2 15 (by decide)

def pairTest (u : Ranks 2) (ω : Fin 5 → Fin 3) (vs : List ℕ) : Bool :=
  let b := collision
  let T := bundle (fun i : Fin (bits 2 + 1) => keep u i)
    (randTile 1 maskProg paidBit (horizonW lenProg ⟨2, 2, by decide, by decide⟩ vs.length)
      5 ω id (fun N _ _ => 10 * N))
  (T.runFrom (T.pre b).1 (vs.map (vecOf 2))).1 == vs.map (fun v => direct b (vecOf 2 v))

/-- Two hit lists and all rank pairs at the cutoff 1. Reusing the first rank
for both lists must destroy isolation. -/
def isolations (share : Bool) :=
  let pairs := (List.finRange 8).flatMap (fun x => (List.finRange 8).map (fun y => (x, y)))
  pairs.countP fun u =>
    let r : Ranks 2 := ![u.1, if share then u.1 else u.2]
    keep r 0 1 != keep r 0 2

set_option linter.hashCommand false

#guard isolations false == 14
#guard isolations true == 0

#guard collision.target 1 = 276
#guard fast (collision.state (vecOf 2 6)) = 277
#guard fast (collision.state (vecOf 2 0)) = 275
#guard fast (collision.state (masked (keep (n := 2) ![0, 7] 0) (vecOf 2 6))) = 276
#guard [0, 6, 1, 8, 15, 0].map (fun v => direct collision (vecOf 2 v)) ==
  [[false], [true], [true], [true], [true], [false]]
#guard pairTest ![0, 7] ![0, 1, 2, 0, 1] [6, 0]
-- An unmasked parity, identical ranks and three bad voters all lose.
#guard !tileOkW parityOnly maskProg 1 2 2 15 [6] (by decide)
#guard !pairTest ![0, 0] ![0, 1, 2, 0, 1] [6]
#guard !pairTest ![0, 7] ![0, 1, 2, 0, 0] [0]

end Masks
end RangeLIS.Lower.Whole
