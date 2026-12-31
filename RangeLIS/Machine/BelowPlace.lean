import RangeLIS.Machine.BelowTop
import RangeLIS.Machine.BlocksClaims
import RangeLIS.BelowHalf.SizeClosed

/-!
# The conditions of an assignment, 1: where the numbers of an epoch live, and short names

* `Place σ env`: the parameters `env` are those that a new frame computes for `n ≥ 1` cells (`Env.std`), some number does not fit, `2 ^ 1000 (n + 2) ^ 60 ≤ Far σ = 2 ^ (L / 2)`, and
  the number of random words is at most `Far σ / 2 ^ 60`. This is the only hypothesis on the
  machine in the theorems about one event. `Place.room`: every polynomial that they need is then at most `Far σ`.
* `Own.leaf.K_dom3 σ`, `Own.low.kit_dom2 σ env`, …: the domains that stand in `C.….Layers.tEdit.Safe`, read off from there (as `BlocksOps.lean` does it for the indices). Functions are asked at `σ.Half`.

Nothing here says that a state has the invariants of the size theorems (`EpochSize`); `SizeMain.lean` proves that for every tape.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1100

open Lean Meta Elab Command

namespace RangeLIS.Machine

/-- `take_edit`: names for the domains in the condition of one event at a term. -/
elab "take_edit" : command => liftTermElabM do
  let B := `RangeLIS.Machine.C.RangeLIS.BelowHalf
  lambdaTelescope (← getConstInfo (B ++ `Frame.Layers.tEdit.Safe)).value! fun xs b => do
    let σ := xs[0]!
    let half ← withLocalDeclD `a (mkConst ``Int) fun a => do mkLambdaFVars #[a] (← mkAppM ``Setting.Half #[σ, a])
    let ds ← xs.filterM fun x => return OwnTac.isDom (← x.fvarId!.getUserName)
    let b := b.replaceFVars ds (ds.map fun _ => half)
    for (g, f) in [(`leaf, `Frame.leafEdit.Safe), (`low, `Frame.lowEdit.Safe), (`high, `Route.High.push.Safe)] do
      let as ← OwnTac.argsOf b (B ++ f)
      for a in as, n in ← OwnTac.binders (B ++ f) do
        if OwnTac.isDom n then
          if a.hasLooseBVars then throwError "{g} {n}: bound variables"
          let used := (#[xs[1]!]).filter fun x => a.containsFVar x.fvarId!
          OwnTac.addAbbrev (`RangeLIS.Machine.Own ++ g ++ n) (← mkLambdaFVars (#[σ] ++ used) a)

take_edit

namespace BelowSafe

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame
open BlocksSafe (Room Far)
open Scale (side)

/-- The bound for all numbers in the states of an epoch (`SizeClosed.lean`). -/
def Lam (n : ℕ) : ℤ := 2 ^ 64 * ((n : ℤ) + 2) ^ 5

theorem lam_one (n : ℕ) : 1 ≤ Lam n := by
  have : (1 : ℤ) ≤ ((n : ℤ) + 2) ^ 5 := one_le_pow₀ (by omega)
  unfold Lam; omega

/-- **An epoch on a machine.** -/
structure Place (σ : Setting) (env : Env) : Prop where
  pos : 1 ≤ env.n
  std : ∃ (Y : ℕ) (ws : List ℕ), env = Env.std env.n (side env.n) Y ws ∧ Y ≤ 24 * env.n ∧ ∀ w ∈ ws, w < 128 * (env.n + 2)
  real : ∃ y, σ.fits y = false
  /-- the number of random words, which is the number of layers of a high term, is not bounded by a power of `n` alone -/
  votes : 2 ^ 60 * (env.ws.length : ℤ) ≤ Far σ
  far : 2 ^ 1000 * ((env.n : ℤ) + 2) ^ 60 ≤ Far σ

variable {σ : Setting} {env : Env}

/-- **All bounds of the size theorems at once.** -/
theorem Place.words (h : Place σ env) : Words.Room env (Lam env.n) := by
  obtain ⟨Y, ws, e, hY, hw⟩ := h.std
  rw [e]
  exact room h.pos hY hw

theorem Place.large (h : Place σ env) : env.Large := by
  obtain ⟨Y, ws, e, hY, -⟩ := h.std
  rw [e]
  exact std_large h.pos hY ws

theorem poly_le {x F : ℤ} (hx : 1 ≤ x) (a b c d : ℕ) (hF : (2 : ℤ) ^ (a + b) * x ^ (c + d) ≤ F) : 2 ^ a * x ^ c ≤ F :=
  le_trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right a b)) (pow_le_pow_right₀ hx (Nat.le_add_right c d)) (pow_nonneg (by omega) _) (pow_nonneg (by norm_num) _)) hF

theorem lam_poly (x : ℤ) (a b c d e : ℕ) : (2 : ℤ) ^ a * (2 ^ b * (2 ^ c * x ^ 5) ^ 2) ^ d * (2 ^ b * (2 ^ c * x ^ 5) ^ 2) ^ e = 2 ^ (a + (b + 2 * c) * (d + e)) * x ^ (10 * (d + e)) := by
  rw [mul_assoc, ← pow_add, mul_pow (2 ^ c) (x ^ 5) 2, ← mul_assoc (2 ^ b), ← pow_mul, ← pow_mul, ← pow_add, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
  congr 2 <;> ring

set_option maxRecDepth 10000 in
/-- **Polynomials in the bounds fit**, with much to spare. -/
theorem Place.room (h : Place σ env) : Room σ (2 ^ 40 * Lam env.n ^ 2) (2 ^ 40 * Lam env.n ^ 2) := by
  have l2 : 1 ≤ Lam env.n ^ 2 := one_le_pow₀ (lam_one env.n)
  have a : 2 ^ 40 * Lam env.n ^ 2 + 1 ≤ 2 ^ 41 * Lam env.n ^ 2 := by omega
  have p : 0 ≤ 2 ^ 40 * Lam env.n ^ 2 + 1 := by omega
  refine ⟨h.real, by omega, by omega, le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p a 4) (pow_nonneg (by norm_num) _)) a p
    (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (p.trans a) _))) ?_⟩
  have e := lam_poly ((env.n : ℤ) + 2) 20 41 64 4 1
  rw [pow_one] at e
  unfold Lam
  rw [e]
  exact poly_le (by omega) (20 + (41 + 2 * 64) * (4 + 1)) 135 (10 * (4 + 1)) 10 h.far

theorem lam_le (n : ℕ) : Lam n ≤ 2 ^ 40 * Lam n ^ 2 := by
  have l := lam_one n
  have : Lam n * 1 ≤ Lam n * Lam n := mul_le_mul_of_nonneg_left l (by omega)
  have e : Lam n ^ 2 = Lam n * Lam n := by ring
  omega

/-- For numbers that are stored: `2 ^ 60 Lam n ≤ Far σ`. -/
theorem Place.lin (h : Place σ env) : 2 ^ 60 * Lam env.n ≤ Far σ ∧ 1 ≤ Lam env.n := by
  have a := h.room.lin.1; have b := lam_le env.n; have c := lam_one env.n
  have : Lam env.n * 1 ≤ Lam env.n * Lam env.n := mul_le_mul_of_nonneg_left c (by omega)
  have e : Lam env.n ^ 2 = Lam env.n * Lam env.n := by ring
  exact ⟨by omega, c⟩

end BelowSafe

end RangeLIS.Machine
