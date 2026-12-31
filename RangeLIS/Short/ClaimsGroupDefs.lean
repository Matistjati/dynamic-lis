import RangeLIS.Short.ClaimsCalcDefs
import RangeLIS.Short.ContactsLost

/-!
# Short proof, contract 8a: one group, the words of the statements

**Paper:** `sec:group-points`, `sec:group-boxes`, `sec:charge`.  The mathematics is proved in `Contacts*`, `Vote*` (`lem_group_points`, `lem_group_boxes`, `intervals_halved`, `lem_charge`); the programs and their time are in `ClaimsGroupStep.lean`.

| words of the text | here |
|---|---|
| the situation of `sec:calculation`: the calculation, the desk of the date `u`, the helpers for `(u, D]` | `At` |
| "A solved pair *reports* its site `x` and, if `(x,z)` is in a high term, for each layer the first contact of `(x,z)` or that there is none" | `Rep`, `RepOk` |
| "If a contact that we need does not exist, we do not use the layer" | `loUse`, `upUse` (as in `Pass.LowFound`, `Pass.UpFound`) |
| "A layer that is not used for a pair, or does not hit it, reports nothing" | `Told`: exactly the layers that are used and hit report.  With this and `Pass.lem_lost` the caller counts lost layers |
| "each with two solved neighbours …, or with missing ones, such that between two pairs of the list there is a solved one that is the upper neighbour of the first and the lower neighbour of the second, or two such in order" | `Quest`, `Quest.Before` |

**Lost layers are counted by the caller**: `most` asks only that half of the layers are not lost at the two neighbours.  A bound that goes from round to round would double each time.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve (Screen Path full Piece Box Runs Ordered)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

/-- **The situation**: save `u`, present date `D`.  `big` holds for all sizes that are used (`sizes_big`); there "for large `n`" of the text is hidden. -/
structure At {τ : Type} (b n ω κ cφ cρ : ℕ) (C : Calc) (W : Truth) (K : Desk τ) (X : Parts) (u D : ℕ) (src : ℕ → List PaperText.Below.Pt) : Prop where
  truth : W.Ok b ∧ W.n = n ∧ 2 ^ 64 ≤ n
  calc_ : C.Ok W D
  dates : C.I.D₀ ≤ u ∧ u ≤ D
  size : C.t ≤ n ∧ C.i₁ - C.fst C.t ≤ n ∧ 1 ≤ κ
  desk : K.Good C W u ω X.group
  parts : X.Good C W u D ω κ cφ cρ False src

/-- A solved pair of a group: name, end, site, value `F^f_i(z)`; if it is in a high term, the number of the term, and for each layer the first contact. -/
structure Rep where
  (i z x v : ℤ)
  high : Option (ℕ × List (Option ℤ))

section
variable (C : Calc) (W : Truth) (G : GView) (D f : ℕ)

/-- Site and value are right, and the term is the right one. -/
structure RepOk (r : Rep) : Prop where
  name : C.fst (f - 1) ≤ r.i ∧ r.i ≤ C.i₁
  fin : C.I.d ≤ r.z ∧ r.z ≤ C.I.e
  site : First (C.axis C.I f) (C.F D (f - 1)) (transAt W (C.slab C.I f) D) (C.F D f) r.i r.z r.x
  val : r.v = C.F D f r.i r.z
  none_ : r.high = none → ∀ j τ ls, (G.term j).val = some τ → τ.body = .high ls → ¬ (τ.box.Site r.x ∧ τ.box.End r.z)
  some_ : ∀ j ps, r.high = some (j, ps) → ∃ τ ls, (G.term j).val = some τ ∧ τ.body = .high ls ∧ (τ.box.Site r.x ∧ τ.box.End r.z) ∧ ps.length = ls.length ∧
    ∀ (q : ℕ) l p, ls[q]? = some l → ps[q]? = some (some p) → (l.at_ W (C.slab C.I f) D).First (transAt W (C.slab C.I f) D) r.x r.z p

/-- The layer `q` of the term `j` has reported a contact. -/
def Rep.Said (r : Rep) (j q : ℕ) : Prop := ∃ ps p, r.high = some (j, ps) ∧ ps[q]? = some (some p)

/-- The needed contact at the lower neighbour exists (eq:edge-contacts). -/
def loUse (lo : Option Rep) (j q : ℕ) (t : Pass.Term) (l : LayerView) : Prop := ∀ r ∈ lo, t.Site r.x →
  if t.C₀ ≤ r.z then r.Said j q else (l.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) r.x t.C₀
/-- The same at the upper neighbour. -/
def upUse (up : Option Rep) (j q : ℕ) (t : Pass.Term) (l : LayerView) : Prop := ∀ r ∈ up, t.Site r.x →
  if r.z ≤ t.C₁ then r.Said j q else (l.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) r.x t.C₁

/-- "between two pairs of the list there is a solved one …, or two such in order" -/
def Between (up lo : Option Rep) : Prop := ∃ r ∈ up, ∃ r' ∈ lo, r.i ≤ r'.i ∧ r.z ≤ r'.z ∧ r.x ≤ r'.x

/-- The first and the last site between the neighbours. -/
def siteLo (lo : Option Rep) : ℤ := lo.elim C.I.d Rep.x
def siteHi (up : Option Rep) : ℤ := up.elim C.I.e Rep.x

/-- A name with an interval `z₁ … z₂` of ends (one end in lem:group-points), its solved neighbours, and `ΔF^{f-1}_i` on `[x_-, x_+]` by runs. -/
structure Quest where
  (i z₁ z₂ : ℤ)
  (lo up : Option Rep)
  runs : List Piece

open Classical in
/-- **A right question.** -/
structure Quest.Ok (u : ℕ) (q : Quest) : Prop where
  range : (C.fst (f - 1) ≤ q.i ∧ q.i ≤ C.i₁) ∧ C.I.d ≤ q.z₁ ∧ q.z₁ ≤ q.z₂ ∧ q.z₂ ≤ C.I.e
  lo : ∀ r ∈ q.lo, RepOk C W G D f r ∧ r.i ≤ q.i ∧ r.z ≤ q.z₁
  up : ∀ r ∈ q.up, RepOk C W G D f r ∧ q.i ≤ r.i ∧ q.z₂ ≤ r.z
  runs : Splits (fun x => C.F D (f - 1) q.i x - C.F u (f - 1) q.i x) (siteHi C q.up) (siteLo C q.lo) q.runs
  /-- fewer than half of the layers are lost at the neighbours -/
  most : ∀ j τ ls, (G.term j).val = some τ → τ.body = .high ls → (∃ z, q.z₁ ≤ z ∧ z ≤ q.z₂ ∧ τ.box.End z) →
    4 * (ls.zipIdx.countP fun x => decide ¬ (loUse C W D f q.lo j x.2 τ.box x.1 ∧ upUse C W D f q.up j x.2 τ.box x.1)) ≤ ls.length

/-- The order of a list of questions. -/
def Quest.Before (q q' : Quest) : Prop := q.i ≤ q'.i ∧ q.z₂ ≤ q'.z₁ ∧ Between q.up q'.lo

/-- **What is reported**: exactly the layers that are used and hit the pair. -/
def Told (q : Quest) (r : Rep) : Prop := ∀ j ps, r.high = some (j, ps) → ∀ τ ls, (G.term j).val = some τ → τ.body = .high ls → ∀ k l, ls[k]? = some l →
  (r.Said j k ↔ (loUse C W D f q.lo j k τ.box l ∧ upUse C W D f q.up j k τ.box l) ∧ (l.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) r.x r.z)

open Classical in
/-- A box with its solved corners and the constant `ξ₁` of `ΔF^{f-1}` on names × `[x₁, x₂]`. -/
structure Block where
  B : Box
  (fst lst : Rep)
  ξ₁ : ℤ

open Classical in
structure Block.Ok (u : ℕ) (q : Block) : Prop where
  names : q.fst.i = q.B.r₁ ∧ q.lst.i = q.B.r₂ ∧ q.B.r₁ ≤ q.B.r₂
  ends : q.fst.z = q.B.c₁ ∧ q.lst.z = q.B.c₂ ∧ q.B.c₁ ≤ q.B.c₂
  corners : RepOk C W G D f q.fst ∧ RepOk C W G D f q.lst
  const : ∀ i x, q.B.r₁ ≤ i → i ≤ q.B.r₂ → q.fst.x ≤ x → x ≤ q.lst.x → C.F D (f - 1) i x - C.F u (f - 1) i x = q.ξ₁
  /-- "By (eq:lost) these are at least `3/4 Q` layers": they have reported at both corners -/
  most : ∀ j ps, q.fst.high = some (j, ps) → ∀ ps', q.lst.high = some (j, ps') → 4 * ((List.zip ps ps').countP fun x => x.1.isNone || x.2.isNone) ≤ ps.length
end

/-! ### What the programs get -/

/-- The numbers a program for one group gets: `n` as a limit for recursions, the calculation, the group, the desk, the parts, and the number `k` of events since the save. -/
structure Station (τ : Type) where
  n : ℕ
  C : CalcData
  (d e : ℤ)
  K : Desk τ
  G : GView
  f : ℕ
  k : ℕ

/-- The sums in the times: `κ` for each element of a list that a helper gets, its flags included; the prices of the helpers of the terms of this group. -/
def groupN (κ cφ cρ l k kf : ℕ) : ℕ := κ * (1 + l + k + cφ * kf) + cρ * kf

section
variable {τ : Type}

/-- The station of the group `f` in the situation `At`. -/
def stationOf (n : ℕ) (C : Calc) (W : Truth) (K : Desk τ) (X : Parts) (u D f : ℕ) : Station τ := ⟨n, C.toCalcData, C.I.d, C.I.e, K, X.group f, f, (C.I.own W u D).length⟩

end

/-- For the sizes eq:sizes `n` is large: nothing has to be said about small `n`. -/
theorem sizes_big {g h n S : ℕ} (z : Sizes g h n S) (h1 : 1 ≤ n) : 2 ^ 64 ≤ n := by
  have b8 : 8 ≤ PaperText.Below.bits n := (Curve.Sample.bits_pos n).resolve_right (by omega)
  have M : 2 ^ 26 ≤ Curve.Sample.bins n := by
    unfold Curve.Sample.bins
    calc 2 ^ 26 = 256 * 8 ^ 6 := by norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b8 6)
  have g2 : 2 ^ 8 ≤ g ^ 2 := (by norm_num : 2 ^ 8 = 16 ^ 2) ▸ Nat.pow_le_pow_left z.g16 2
  have S1 : 2 ^ 34 ≤ S := le_trans (by calc 2 ^ 34 = 2 ^ 26 * 2 ^ 8 := by norm_num
                                          _ ≤ _ := Nat.mul_le_mul M g2) z.bins
  calc 2 ^ 64 ≤ (2 ^ 34) ^ 2 := by norm_num
    _ ≤ S ^ 2 := Nat.pow_le_pow_left S1 2
    _ ≤ n := z.root

end RangeLIS.Short
