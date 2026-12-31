module

public import RangeLIS.BelowHalf.RouteRun
public import RangeLIS.BelowHalf.AccountBounds

/-!
# Parts 8 and 9: the tools of all terms, with one price

`Gear`: the programs, a kit (the small piece, scale `T = R ^ 4`, on a grid below `gridN n`) and first vectors. `Tools a c E`: their contracts, with one number `u = unit K e n = K (lg n) ^ e` that is large enough for every single
operation, for `2 lg + 3`, and for the number of words (layers) plus one. `exists_tools` in `FinalParts.lean` is the instance.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open Steps WaveLIS
open Route (Kit KitInv Start)
open DynLIS.CubeOuter (Price)
open PivotAlg (lg)
open Odds (gridN numDraws)
open Scale (side)

variable {a c : ℕ}

/-- **The programs that a term may use**: small pieces and first vectors, with the types of what they store. -/
structure Gear where
  {ρ : Type}
  {σ : Type}
  {γ : Type}
  {τ : Type}
  {ν : Type}
  kit : Env → Kit ρ γ τ ν
  start : Env → Start σ ρ

/-- **What is known about them.** -/
structure Tools (a c : ℕ) (E : Gear) where
  inv : Ctx a c → KitInv E.ρ E.γ E.τ E.ν
  K : ℕ
  e : ℕ
  good : ∀ C : Ctx a c, (E.kit C.env).Good (inv C) C.cov (gridN C.n) (side C.n ^ 4) (unit K e C.n)
  begins : ∀ C : Ctx a c, (E.start C.env).Good (inv C).vec (gridN C.n) (unit K e C.n)
  room : ∀ C : Ctx a c, 2 * DynLIS.CubeOuter.lg (gridN C.n) + 3 ≤ unit K e C.n ∧ C.ws.length + 1 ≤ unit K e C.n

theorem start_mono {ρ σ : Type} {S : Start σ ρ} {vec : ρ → ℤ → ℤ → (ℤ → ℤ) → Prop} {n κ κ' : ℕ} (h : S.Good vec n κ) (hk : κ ≤ κ') : S.Good vec n κ' :=
  fun ps Z h1 h2 h3 h4 h5 => by
    obtain ⟨a, b⟩ := h ps Z h1 h2 h3 h4 h5
    exact ⟨a.trans (Nat.mul_le_mul_right _ hk), fun i p x hi e1 e2 e3 e4 e5 => (b i p x hi e1 e2 e3 e4 e5).imp id (·.trans hk)⟩

theorem lg_gridN (n : ℕ) : DynLIS.CubeOuter.lg (gridN n) ≤ 9 * lg n := by
  have h := DynLIS.CubeBlock.K3.lg_affine_le 64 128 n
  have e : DynLIS.CubeOuter.lg (64 + 128) = 8 := by decide
  have L := Account.two_le_lg n
  have l : DynLIS.CubeOuter.lg n = lg n := rfl
  rw [e, l] at h
  rw [show gridN n = 64 * n + 128 by unfold gridN; ring]
  omega

/-- `lg` of the grid instead of that of `n`. -/
theorem unit_grid (P : Price) (n κ : ℕ) : P.unit (gridN n) κ ≤ P.c * 9 ^ P.e * lg n ^ P.e * (κ + 1) := by
  unfold Price.unit
  refine Nat.mul_le_mul_right _ ?_
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (lg_gridN n) _)

/-- The constant of the tools: `p` for the vectors, `q` for the pieces, `B` for the words. -/
def toolC (p q : Price) (B : ℕ) : ℕ := 8 * (q.c * 9 ^ q.e * (p.c * 9 ^ p.e + 1) * B ^ 2 + p.c * 9 ^ p.e + 1) + 21 + B

theorem tool_price (p q : Price) {B n w : ℕ} (hw : w + 1 ≤ B * lg n) :
    8 * (q.unit (gridN n) (p.unit (gridN n) 0) * (w + 1) ^ 2 + p.unit (gridN n) 0 + 1) ≤ unit (toolC p q B) (p.e + q.e + 2) n ∧
      p.unit (gridN n) 0 ≤ unit (toolC p q B) (p.e + q.e + 2) n ∧ 2 * DynLIS.CubeOuter.lg (gridN n) + 3 ≤ unit (toolC p q B) (p.e + q.e + 2) n ∧
      w + 1 ≤ unit (toolC p q B) (p.e + q.e + 2) n := by
  have L := Account.two_le_lg n
  have h0 := lg_gridN n
  have h1 := unit_grid p n 0
  have h2 := unit_grid q n (p.unit (gridN n) 0)
  generalize p.unit (gridN n) 0 = x at *
  generalize q.unit (gridN n) x = y at *
  generalize DynLIS.CubeOuter.lg (gridN n) = g at *
  unfold unit toolC
  generalize lg n = L' at *
  generalize p.c * 9 ^ p.e = c1 at *
  generalize q.c * 9 ^ q.e = c2 at *
  have pw : ∀ i, i ≤ p.e + q.e + 2 → L' ^ i ≤ L' ^ (p.e + q.e + 2) := fun i hi => Nat.pow_le_pow_right (by omega) hi
  have p0 := pw 0 (by omega)
  have p1 := pw 1 (by omega)
  have p2 := pw p.e (by omega)
  have p3 : 1 ≤ L' ^ p.e := Nat.one_le_pow _ _ (by omega)
  rw [pow_zero] at p0; rw [pow_one] at p1
  have x1 : x ≤ c1 * L' ^ p.e := by simpa using h1
  have x2 : x ≤ c1 * L' ^ (p.e + q.e + 2) := x1.trans (Nat.mul_le_mul_left _ p2)
  have x3 : x + 1 ≤ (c1 + 1) * L' ^ p.e := by nlinarith
  have y1 : y ≤ c2 * L' ^ q.e * ((c1 + 1) * L' ^ p.e) := h2.trans (Nat.mul_le_mul_left _ x3)
  have w2 : (w + 1) ^ 2 ≤ B ^ 2 * L' ^ 2 := by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hw 2
  have y2 : y * (w + 1) ^ 2 ≤ c2 * (c1 + 1) * B ^ 2 * L' ^ (p.e + q.e + 2) := (Nat.mul_le_mul y1 w2).trans (le_of_eq (by ring))
  have w3 : w + 1 ≤ B * L' ^ (p.e + q.e + 2) := hw.trans (Nat.mul_le_mul_left _ p1)
  generalize L' ^ (p.e + q.e + 2) = M at *
  generalize c2 * (c1 + 1) * B ^ 2 = c3 at *
  have ex : (8 * (c3 + c1 + 1) + 21 + B) * M = 8 * (c3 * M) + 8 * (c1 * M) + 29 * M + B * M := by ring
  rw [ex]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem words_le (C : Ctx a c) : C.ws.length + 1 ≤ (32 * (2 * a + c + 12) + 1) * lg C.n := by
  have h := (Account.draws_bound a c C.n).1
  have L := Account.two_le_lg C.n
  rw [C.words]
  nlinarith

end RangeLIS.BelowHalf.Frame
