module

public import RangeLIS.BelowHalf.SizeFrame
public import RangeLIS.BelowHalf.SizeHighLine
public import RangeLIS.BelowHalf.SizeHighPlaced
public import RangeLIS.BelowHalf.SizeInside

/-!
# The size of the numbers in vectors, names, versions and tickets of `rangeLisS`

One place for the low and the high terms. All coordinates are at most `gridN n = 64 (n + 2)`, `m` is the number of phases, and there is no hypothesis: **`term_meter`** holds for any words.

| Constant | Bound for |
|---|---|
| `highN n` | the vertices of an oracle, so the values of the first vectors |
| `readN n` | the readings of the new indices of an installation |
| `coordN n` | the coordinates of terms, marks and cells of a small piece |
| `waveN n m` | the interval of a wave (`term_waves`) |

The masks in the tickets are at most `coordN n + gridN n + 1` (`TicketIn`). The numbers inside the short and leg indices are counted by the edits of a version (`Aged`, `SizeInside.lean`): `VerG env m k` and
`TktG env m k` are for versions after at most `k` edits.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open Steps WaveLIS Route
open DynLIS.CubeOuter (lg)
open Odds (gridN)
open Piece (innerK)
open Route.OfPiece (NameA VerA TktA)

/-- The number of vertices of an oracle with at most `gridN n` sources and points. -/
def highN (n : ℕ) : ℕ := 3 * gridN n * lg (2 * gridN n)

/-- The readings of the new indices. -/
def readN (n : ℕ) : ℤ := Piece.base (gridN n) (gridN n)

/-- The coordinates in a small piece. -/
def coordN (n : ℕ) : ℤ := 2 * gridN n + 2

/-- The ends of a wave. -/
def waveN (n m : ℕ) : ℤ := Piece.cap (highN n + m) (readN n) (coordN n) + 5 * m + 3

theorem readN_pos (n : ℕ) : 0 ≤ readN n := by
  obtain ⟨a, b⟩ := Piece.base_parts (gridN n) (gridN n)
  exact add_nonneg a b

/-- A vector after `k` changes. -/
abbrev VecK (n k : ℕ) (r : Root) : Prop := RootK (highN n) k r ∧ RootQ (gridN n) (gridN n) (highN n) r

/-- A name after `k` changes, of at most `m`. -/
abbrev NameK (env : Env) (m k : ℕ) (v : NameI) : Prop := NameA (highN env.n) (readN env.n) (coordN env.n) (gridN env.n) (gridN env.n) m k v

/-- A version of a small piece after at most `k` edits. -/
abbrev VerG (env : Env) (m k : ℕ) (g : PieceI) : Prop := VerA innerK (gridN env.n) (four env.R) env.ws (highN env.n) (readN env.n) (coordN env.n) (gridN env.n) (gridN env.n) (gridN env.n) m
  (DynLIS.CubeBlock.K9.Few (2 * gridN env.n + 1)) g ∧ Piece.Aged (gridN env.n) (gridN env.n) k g.s g.g

/-- A ticket that leads to a version after at most `k` edits. -/
abbrev TktG (env : Env) (m k : ℕ) (t : TicketI) : Prop := TktA innerK (gridN env.n) (four env.R) env.ws (highN env.n) (readN env.n) (coordN env.n) (gridN env.n) (gridN env.n) (gridN env.n) m
  (DynLIS.CubeBlock.K9.Few (2 * gridN env.n + 1)) t ∧ Piece.Aged (gridN env.n) (gridN env.n) k t.old.s t.old.g ∧ Piece.Aged (gridN env.n) (gridN env.n) k t.old.s t.t.g ∧
  Piece.Aged (gridN env.n) (gridN env.n) k t.old.s t.t.g'

/-! `kitS` builds a small piece with `Piece.build`. By `rfl` for an arbitrary inner program first: for `innerK` itself two of the other kernels (`scripts/kernels.sh`) unfold the program, with 4 GB for each use. -/

theorem kitR_build {σs σl : Type} (K : Piece.Inner σs σl) (n S : ℕ) (ws : List ℕ) (F : Route.Frame) (ins : List (ℤ × Root)) (Z : List Point) :
    let r := (Piece.build K { Route.spotOf n S ws F 0 with n0 := 0, n1 := (ins.toArray.size : ℤ) - 1 } (Route.OfPiece.ink Route.OfPiece.vecs ins.toArray) Z).val
    ((Route.OfPiece.kitR K n S ws).build F ins Z).val.1.s = r.1 ∧ ((Route.OfPiece.kitR K n S ws).build F ins Z).val.1.g = r.2 := ⟨rfl, rfl⟩

theorem kitS_build (env : Env) (F : Route.Frame) (ins : List (ℤ × Root)) (Z : List Point) :
    let r := (Piece.build innerK { Route.spotOf (gridN env.n) (four env.R) env.ws F 0 with n0 := 0, n1 := (ins.toArray.size : ℤ) - 1 } (Route.OfPiece.ink Route.OfPiece.vecs ins.toArray) Z).val
    ((kitS env).build F ins Z).val.1.s = r.1 ∧ ((kitS env).build F ins Z).val.1.g = r.2 := by
  rw [show kitS env = Route.OfPiece.kitR innerK (gridN env.n) (four env.R) env.ws from rfl]
  exact kitR_build innerK (gridN env.n) (four env.R) env.ws F ins Z

/-- A new version. -/
theorem kit_aged (env : Env) (F : Route.Frame) (ins : List (ℤ × Root)) (Z : List Point) (h : Fits (gridN env.n) F Z) :
    Piece.Aged (gridN env.n) (gridN env.n) 0 ((kitS env).build F ins Z).val.1.s ((kitS env).build F ins Z).val.1.g := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [(kitS_build env F ins Z).1, (kitS_build env F ins Z).2]
  exact Piece.build_aged (H := gridN env.n) { Route.spotOf (gridN env.n) (four env.R) env.ws F 0 with n0 := 0, n1 := (ins.toArray.size : ℤ) - 1 } (Route.OfPiece.ink Route.OfPiece.vecs ins.toArray) (Z := Z)
    (by change |F.x₀| ≤ _; rw [abs_le]; omega) (by change |F.x₁ - F.x₀| ≤ _; rw [abs_le]; omega) h3 h4 (fun z hz => by obtain ⟨a, b, c⟩ := h5.2 z hz; exact ⟨by rw [abs_le]; omega, c⟩)
    (by have := h5.length; omega)

/-- **The small pieces of the program count right**, with all their numbers. -/
theorem term_meter (env : Env) (m : ℕ) : Meter (kitS env) (VecK env.n) (NameK env m) (VerG env m) (TktG env m) (gridN env.n) (gridN env.n) m :=
  (Route.OfPiece.kit_full (Piece.placed _ _ _ _) (Piece.nears _ _ _ (Piece.innerK_reports _) _) (Piece.innerK_reports _) (by push_cast; omega) (by positivity) (gridN env.n) (gridN env.n) m (by omega)).aging
    (fun h g => g.mono h) (fun h t => ⟨t.1.mono h, t.2.1.mono h, t.2.2.mono h⟩)
    (fun {k g} z up h => by
      obtain ⟨a, b, c⟩ := Piece.edit_aged (q := g.q) h z up
      have h' := h.mono (Nat.le_succ k)
      exact ⟨a, h', b.symm ▸ h', c.symm ▸ a⟩)
    (kit_aged env)

/-- **The waves that small pieces return.** -/
theorem term_waves (env : Env) {m k : ℕ} (hk : k ≤ m) : Waves (kitS env) (NameK env m) (VerG env m) (TktG env m) (waveN env.n m) k := by
  have r := readN_pos env.n
  have c : (gridN env.n : ℤ) + 1 ≤ waveN env.n m ∧ 1 ≤ waveN env.n m := by
    unfold waveN Piece.cap Sel.Seed.bound coordN; omega
  rw [show kitS env = Route.OfPiece.kitR innerK (gridN env.n) (four env.R) env.ws from rfl]
  refine ⟨c.2, fun e hg hv => ?_, fun ht hv => ?_⟩
  · obtain ⟨a, b⟩ := Route.OfPiece.shift_wave hg.1 hv e
    exact ⟨a.trans c.1, b.trans c.1⟩
  · obtain ⟨a, b⟩ := Route.OfPiece.apply_wave (n := gridN env.n) (S := four env.R) (ws := env.ws) r ht.1 hv
    exact ⟨a.trans (by unfold waveN; omega), b.trans (by unfold waveN; omega)⟩

/-- **The first vectors.** -/
theorem starts_new {n : ℕ} {hi : ℤ} {ps Z : List Point} (h1 : |hi| ≤ gridN n) (h2 : ps.length ≤ gridN n ∧ ∀ p ∈ ps, |p.1| ≤ gridN n ∧ |p.2| ≤ gridN n)
    (h3 : Z.length ≤ gridN n ∧ ∀ p ∈ Z, |p.1| ≤ gridN n ∧ |p.2| ≤ gridN n) : Fresh (VecK n) (gridN n) ps.length ps ((snapFrom (gridN n)).root hi ((snapFrom (gridN n)).build ps Z).val) :=
  roots_new (k := lg (2 * gridN n)) le_rfl (DynLIS.CubeBlock.K3.lt_two_pow_lg _) h1 h2.2 h3.2 (by
    have a := h2.1; have b := h3.1
    exact_mod_cast Nat.mul_le_mul_right _ (show ps.length + 2 * Z.length ≤ 3 * gridN n by omega)) h2.1

end RangeLIS.BelowHalf.Frame
