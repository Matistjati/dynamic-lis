module

public import RangeLIS.BelowHalf.FinalParts
public import RangeLIS.BelowHalf.PieceAMain
public import RangeLIS.BelowHalf.PieceFinal

/-!
# Exact range LIS with assignments and queries below `√n`: the theorem for the explicit program

The program is `rangeLisS K e a c` (`FinalDefs.lean`). **No hypothesis is left.** For the cost model of `COST_MODEL.md`, for all `a` and `c` there are limits `K`, `e` of the guard such that,
for every array with `n ≥ 1` cells and every policy that sees all replies:

* **`final_resources`**: on every tape, with `Λ = C (lg n) ^ p`: preprocessing `Λ n`, assignments `Λ T` on average in every prefix, each query `Λ T`, memory `Λ n`,
  also at every moment of a request (`During` in `FrameReach.lean`); `T` is `Θ(n ^ (4 / 9))`.
* `RangeLIS/Headline/BelowHalf.lean` has the sharper `1 - (64 (n + 2)) ^ (-(c + 1))`, for all these runs together.

`exists_parts` is the bridge to every theorem about `Parts`. `K` and `e` do not depend on `n`, the array, the policy or the tape.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open scoped Scale
open PivotAlg (lg)
open Scale (side)
open Odds (tapes numBits)
open RangeLIS.Headline (prob)

/-- **The explicit program is made of parts that keep their contracts.** -/
theorem exists_parts (a c : ℕ) : ∃ P : Parts a c, P.epoch = epochS ∧ P.service = rangeLisS P.lim (P.e + 3) a c := by
  obtain ⟨_, _, hP⟩ := Piece.pieceGood
  obtain ⟨_, _, hG⟩ := Piece.geoGood
  exact parts_of hP hG a c

/-- **Every tape**, for the program with these limits: preprocessing, the two accounts and the memory. For any limits that are not too small. -/
theorem final_resources {K : ℕ} (hK : 2 ^ 28 ≤ K) (e a c : ℕ) (A : List ℤ) (hA : 0 < A.length) (bits : List Bool) :
    let S := rangeLisS K e a c
    let Λ := Account.bigC K e a c * lg A.length ^ (e + 2)
    (S.start bits A).cost ≤ Λ * A.length ∧
    ∀ π : Policy, π.Valid A.length → ∀ s : ℕ,
      Within (Λ * T⟮side A.length⟯) (Λ * T⟮side A.length⟯) (S.play bits A π s) ∧
      let r := S.reach π s (S.start bits A).val []
      ∃ g, Remembers epochS K e a c bits A r.1 r.2 (buildS A).val (startF epochS K e a c bits A.length (buildS A).val.own) g (Λ * A.length) :=
  resources_any epochS hK e a c A hA bits

end RangeLIS.BelowHalf.Frame
