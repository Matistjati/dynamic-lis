import RangeLIS.Machine.HandPass
import RangeLIS.BelowHalf.FileService
import RangeLIS.Machine.HeapSpace

/-!
# The loop over the phases of an assignment: the clause for its certificate

`Index.pushS` tells the index all phases of an assignment. The generated program calls itself inside a `bind`, so the states before all earlier phases would stay on the stack. In its place stands
one program `p` written by hand, a tail call with the count in an accumulator, on the argument `(f, (s, zs))`: `f` the code of the function `push`, `s` the state, `zs` the list of phases. It returns `(s', count)`.

* `CertClause p c₀ c₁`: what `BelowFinal.lean` needs of it in place of `C.RangeLIS.BelowHalf.Index.pushS.cert`. Only the certificate of `push` is asked for. `HandPush.lean` proves it (`pushLoop_cert`).
* `Dom`: the states before the phases are in the domain of `push`. `codes`: the code of a list.

Only definitions, nothing is proved here. The memory of the loop is not in this file: `pushLoop_space` (`HandPush.lean`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowLoop

open V RangeLIS.BelowHalf

/-- The states before the phases, one after the other, are in the domain of `push`. -/
def Dom {τ : Type} (I : Index τ) (D : I.State → Phase → Prop) : I.State → List Phase → Prop
  | _, [] => True
  | s, z :: zs => D s z ∧ Dom I D (I.push s z).val zs

/-- The certificate. `P`: how a phase is stored (in `BelowLayers.lean` it is `C.RangeLIS.BelowHalf.Phase.ty σ`, which the translator makes there). `n` bounds the count of the whole loop, so the accumulator is at most `n ≤ σ.lim` and fits. -/
def CertClause (p : V) (c₀ c₁ : ℕ) : Prop :=
  ∀ {σ : Setting} {τ : Type} (I : Index τ) (s : I.State) (zs : List Phase) {A : Ty I.State} [Free A] [Flat A] {P : Ty Phase} [Free P] [Flat P] {fk fK : ℕ} {D : I.State → Phase → Prop} {K n : ℕ} {ρ cf cs cz : V} {kf ks kz : ℕ},
    Cert σ n K ρ I.push cf (Ty.fn σ fk fK A (fun _ => True) fun s => Ty.fn σ fk fK P (fun z => D s z) fun _ => A.steps) kf →
    Cert σ n K ρ s cs A ks → Cert σ n K ρ zs cz P.list kz →
    c₁ * (fk + fK + 1) ≤ K → Dom I D s zs →
    Cert σ n K ρ (I.pushS s zs) (seq (both cf (both cs cz)) p) A.steps (kf + ks + kz + c₀)

/-- The code of a list. -/
def codes : List V → V
  | [] => int 0
  | z :: zs => pair z (codes zs)

end RangeLIS.Machine.BelowLoop
