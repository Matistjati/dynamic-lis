import RangeLIS.Machine.HandProd
import RangeLIS.CubeBlock.StripStat

/-!
# The depth of a product is paid for

The build of a strip (`stripOps`, `Strip*.lean`) computes `B = bits n`, the depth of its products, and later `2 ^ B`, which the cost model does not count. On the machine this takes `B` steps, so a certificate needs
`2 ^ B ≤ 2 ^ (L - 1)`. As a condition on `n` this fails for large `n`, also in a setting where every number fits. But `bits n` makes `B + 1` counted steps, so `B + 1 ≤ lim`: `Paid σ B`. Here this fact is given to
the conditions of what comes after `bits n`. (`Paid` has a name of its own since the translator leaves out facts that speak of `lim`.)

`stripOps_paid`: `stripOps` with `bits n >>= f` under the name `paidBits n f`; it is the same term (`rfl`). It has to be imported before `stripOps` is translated.
`Paid.tiny`: in a setting where fewer steps are counted than a word has bits, `2 ^ B` is small enough. The machine of the theorem is not such a setting (there `lim` is much more than `L`, and `Tiny σ (2 ^ B)` has to be shown); only an artificial setting is one, for proofs about jobs that are stopped before their end.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open V DynLIS.CubeBlock RangeLIS.Steps

variable {σ : Setting} {α β : Type}

theorem bits_cost (m : ℕ) : (K6.bits m).cost = (K6.bits m).val + 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [K6.bits]
    by_cases h : m = 0
    · simp [h]
    · simp only [h, dite_false, cost_bind, val_bind, cost_tick, cost_pure, val_pure, ih (m / 2) (by omega)]
      omega

/-- `B` counted steps have been made. -/
def Paid (σ : Setting) (B : ℕ) : Prop := B + 1 ≤ σ.lim

theorem Paid.tiny {B : ℕ} (h : Paid σ B) (short : σ.lim < σ.L) : Hand.Tiny σ (2 ^ B) :=
  Nat.pow_le_pow_right (by norm_num) (by unfold Paid at h; omega)

/-- `bits m >>= f`. -/
def paidBits (m : ℕ) (f : ℕ → Steps β) : Steps β := K6.bits m >>= f

@[cert_eqn] theorem stripOps_paid {δ : Type} (O : DomOps δ) : stripOps O =
    { build := fun n X Y p q Z => paidBits n fun B => do
        let cs ← K6.stat B X Y p q 0 X Z
        let T ← K6.buildT O n B X Y p q 0 X Z
        return (⟨n, X, Y, p, q, T⟩, cs)
      read := fun S s t => K6.kread O S.p S.q S.tree.pq s t
      toggle := fun S z => do
        let x ← K6.togT O S.n S.X S.Y S.p S.q z 0 S.X S.tree
        return ({ S with tree := x.1 }, x.2.1, x.2.2) } := rfl

@[cert] theorem paidRule {B : Ty β} {n K m k₁ k₂ : ℕ} {ρ cm cf : V} {f : ℕ → Steps β} (hm : Cert σ n K ρ (K6.bits m) cm (Ty.steps (Ty.nat σ)) k₁)
    (hf : ∀ x w c, x = (K6.bits m).val → Paid σ x → (Ty.nat σ).R n x w → Cert σ n K (V.pair (V.pair w c) ρ) (f x) cf (Ty.steps B) k₂) :
    Cert σ n K ρ (paidBits m f) (seq (both cm ident) (seq (both cf (path [false, true])) Rule.addCost)) (Ty.steps B) (k₁ + k₂ + 45) := fun hn hc => by
  have hc' : (K6.bits m).cost + (f (K6.bits m).val).cost ≤ n := hc
  have paid : Paid σ (K6.bits m).val := by have := bits_cost m; unfold Paid; omega
  exact Rule.bind (A := Ty.nat σ) (f := fun x => f x) hm (fun x w c e h => hf x w c e (e ▸ paid) h) hn hc

end RangeLIS.Machine
