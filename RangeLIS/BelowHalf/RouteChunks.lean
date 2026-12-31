module

public import RangeLIS.BelowHalf.RouteHighDefs
public import RangeLIS.CubeBlock.Snap

/-!
# Parts 8 and 9: two statements that do not depend on each other or on the routes

The routes and the replay are proved for any `Kit` with `Kit.Good` (`RouteKit.lean`) and any `Start` (`RouteHighDefs.lean`). Here is what has to be supplied.

1. **The small piece as a kit** (`pieceKit` in `PieceKit.lean`): from `PieceGood` alone, for any vectors at cuts with `Vecs.Good`. A version keeps the piece, its points at the installation and its roots; so the
   readers `Ink` and the `Setup` are functions of the version, and the readers give the same values as long as the piece lives.
2. **Vectors and their first values** (`snapStart_good` in `SnapStart.lean`): a vector at a cut is a lazy store over one row of the static oracle `snapOps`.

`Kit.Good.mono`: the price may be raised.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS
open DynLIS.CubeOuter (Price)
open Piece (Spot PieceOps PieceInv PieceGood Covered)

variable {ρ γ τ ν σ : Type}

/-- Vectors at cuts, without a piece. -/
structure Vecs (ρ : Type) where
  rd : ρ → ℤ → Steps ℤ
  fix : ρ → Wave → Steps ρ

/-- The first three clauses of `Kit.Good`. -/
structure Vecs.Good (U : Vecs ρ) (vec : ρ → ℤ → ℤ → (ℤ → ℤ) → Prop) (κ : ℕ) : Prop where
  congr : ∀ {r l b w w'}, vec r l b w → (∀ t, l ≤ t → t ≤ b → w t = w' t) → vec r l b w'
  rd : ∀ {r l b w t}, vec r l b w → l ≤ t → t ≤ b → (U.rd r t).val = w t ∧ (U.rd r t).cost ≤ κ
  fix : ∀ {r l b w} (e : Wave), vec r l b w → vec (U.fix r e).val l b (fun t => w t + e.at t) ∧ (U.fix r e).cost ≤ κ

/-- The spot of a frame, with `k` names `0 … k - 1`. -/
def spotOf (n T : ℕ) (ws : List ℕ) (F : Frame) (k : ℕ) : Spot := ⟨n, T, 256, ws, F.x₀, F.x₁, F.a, F.b, 0, (k : ℤ) - 1⟩

/-- For sources in the order northwest and points that share no coordinate with them. `n` bounds the coordinates. -/
def Start.Good (S : Start σ ρ) (vec : ρ → ℤ → ℤ → (ℤ → ℤ) → Prop) (n κ : ℕ) : Prop := ∀ (ps Z : List Point), Sorted Z → (Z.map Prod.snd).Nodup →
  DynLIS.CubeBlock.Antichain ps → (∀ z ∈ Z ++ ps, 0 ≤ z.1 ∧ z.1 ≤ n ∧ 0 ≤ z.2 ∧ z.2 ≤ n) → (∀ z ∈ Z, ∀ p ∈ ps, z.1 ≠ p.1 ∧ z.2 ≠ p.2) → let o := S.build ps Z
    o.cost ≤ κ * (ps.length + Z.length + 1) ∧ ∀ (i : ℕ) (p : Point) (x hi : ℤ), ps[i]? = some p → p.1 ≤ x → x ≤ n → p.2 ≤ hi → hi ≤ n →
      vec (S.root hi o.val i p x).val p.2 hi (strip Z p.1 x p.2) ∧ (S.root hi o.val i p x).cost ≤ κ

theorem Kit.Good.mono {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Point → List Point → Prop} {n T κ κ' : ℕ} (G : K.Good V cov n T κ) (h : κ ≤ κ') :
    K.Good V cov n T κ' where
  pos := ⟨G.pos.1.trans h, G.pos.2⟩
  vec_congr := G.vec_congr
  rd a b c := (G.rd a b c).imp id (·.trans h)
  fix e a := (G.fix e a).imp id (·.trans h)
  build a b c d e f := (G.build a b c d e f).imp id (·.trans (Nat.mul_le_mul_right _ h))
  raw a b c d := (G.raw a b c d).imp id (·.trans (Nat.mul_le_mul_right _ h))
  edit z up a b c d e := (G.edit z up a b c d e).imp id (·.trans (Nat.mul_le_mul_right _ h))
  name_congr := G.name_congr
  shift e a b := (G.shift e a b).imp id (·.trans h)
  apply a b c d := (G.apply a b c d).imp id (·.trans h)

end RangeLIS.BelowHalf.Route
