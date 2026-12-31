import RangeLIS.Machine.HandLoopMain
import RangeLIS.Machine.BelowLoop

/-!
# `Index.pushS` with the loop that keeps nothing

`pushLoop_cert` is the clause `CertClause` of `BelowLoop.lean`, and `pushSRule` the same as a rule for the translator, which takes it before the generated certificate. `pushLoop_space`: its memory on the heap machine.
The Lean function is not changed: `Index.pushS I = foldS I.push` (`pushS_eq`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open V RangeLIS.BelowHalf

theorem pushS_eq {τ : Type} (I : Index τ) (zs : List Phase) : ∀ s : I.State, I.pushS s zs = Loop.foldS I.push s zs := by
  induction zs with
  | nil => exact fun _ => rfl
  | cons z zs ih => exact fun s => by simp only [Index.pushS, Loop.foldS, ih]

theorem dom_eq {τ : Type} (I : Index τ) (D : I.State → Phase → Prop) (zs : List Phase) : ∀ s : I.State, BelowLoop.Dom I D s zs ↔ Loop.Dom I.push D s zs := by
  induction zs with
  | nil => exact fun _ => Iff.rfl
  | cons z zs ih => exact fun s => and_congr_right fun _ => ih _

/-- **The clause for the certificate.** -/
theorem pushLoop_cert : BelowLoop.CertClause Loop.prog 130 270 := by
  intro σ τ I s zs A _ _ P _ _ fk fK D K n ρ cf cs cz kf ks kz h₁ h₂ h₃ hK dom
  exact (Loop.fold_cert h₁ h₂ h₃ (by omega) ((dom_eq I D zs s).1 dom)).eq (pushS_eq I zs s)

theorem codes_eq : ∀ zs : List V, BelowLoop.codes zs = Loop.codes zs
  | [] => rfl
  | z :: zs => congrArg (V.pair z) (codes_eq zs)

/-- **The memory of the loop**, with the hypotheses about the start in the words of `Statement.lean`: `F`, `Z`, `S` pairs for the function, the phases, the first state. See `HandLoopMain.lean` for
`Push` (one turn) and for why `Inv` must be stable under `Keeps`. -/
theorem pushLoop_space {M : Final.Machine} {h : Final.Heap} {pw cw fw sw zw x y : Final.Word} {f s : V} {zs : List V} {Inv Mid : ℕ → Final.Heap → Final.Word → Prop} {cost T₁ T₂ : ℕ → ℕ}
    {S F Z : ℕ} (P : Loop.Push M h cw fw zs Inv Mid cost T₁ T₂ S) (hp : Sim.Rep h pw Loop.prog) (hc : Sim.Rep h cw call) (hf : Sim.Rep h fw f) (hs : Sim.Rep h sw s) (hz : Sim.Rep h zw (BelowLoop.codes zs))
    (hx : h.at x = some (fw, y)) (hy : h.at y = some (sw, zw)) (rf : Final.Within h [fw] F) (rz : Final.Within h [zw] Z) (rs : Final.Within h [sw] S) (iv : Inv 0 h sw)
    (le : zs.length + 1 + ∑ k ∈ Finset.range zs.length, cost k < 2 ^ M.L) :
    ∃ h' r w', Final.Runs M (S + F + Z + 2 * Loop.own) (∑ k ∈ Finset.range zs.length, (T₁ k + T₂ k + 270) + 130) h pw x h' r ∧ Sim.Ext h h' ∧
      h'.at r = some (w', .num (zs.length + 1 + ∑ k ∈ Finset.range zs.length, cost k : ℕ)) ∧ Inv zs.length h' w' := by
  have one : ∀ {w : Final.Word} {v : V} {B : ℕ}, Sim.Rep h w v → Final.Within h [w] B → Under.Reaches h [w] B := fun r i =>
    Under.reaches_of i (by simpa using Under.Keeps.of_ext r (Sim.Ext.refl h))
  exact Loop.loop_space P hp hc hx hy (codes_eq zs ▸ hz) (one hf rf) (one hz rz) (one hs rs) iv le

variable {σ : Setting} {n K fk fK : ℕ} {ρ cf cs cz : V} {kf ks kz : ℕ} {τ St : Type} {A : Ty St} {P : Ty Phase}

/-- **The rule.** The program needs only `push`, the state and the list; `D`: the domain of the certificate of `push`, and the loop asks `push` only in it.
`h₀` is not used in the proof and its program is not in the result. It is there for the translator, which takes the hypotheses in this order: from `build` it learns how the state is stored. Without it the
translator does not find the certificate of the real `assign` (tested), only that of a small index. -/
@[cert] theorem pushSRule [Free A] {T : Ty τ} {bk bK : ℕ} {cb : V} {kb : ℕ} {Db : τ → ℕ → Array (Option ℕ) → Prop} {build : τ → ℕ → Array (Option ℕ) → Steps St} {push : St → Phase → Steps St}
    {ask : St → ℕ → ℕ → Steps ℕ} {s : St} {zs : List Phase} {D : St → Phase → Prop}
    (_h₀ : Cert σ n K ρ build cb (Ty.fn σ bk bK T (fun _ => True) fun t => Ty.fn σ bk bK (Ty.nat σ) (fun _ => True) fun m =>
      Ty.fn σ bk bK (Ty.array σ (Ty.nat σ).opt) (fun a => Db t m a) fun _ => A.steps) kb)
    (h₁ : Cert σ n K ρ push cf (Ty.fn σ fk fK A (fun _ => True) fun s => Ty.fn σ fk fK P (fun z => D s z) fun _ => A.steps) kf)
    (h₂ : Cert σ n K ρ s cs A ks) (h₃ : Cert σ n K ρ zs cz (Ty.list P) kz) (hK : 2 * fk + 270 + fK ≤ K) (ok : Loop.Dom push D s zs) :
    Cert σ n K ρ (Index.pushS (Index.mk St build push ask) s zs) (seq (both cf (both cs cz)) Loop.prog) A.steps (kf + ks + kz + 130) :=
  (Loop.fold_cert h₁ h₂ h₃ hK ok).eq (pushS_eq (Index.mk St build push ask) zs s)

end RangeLIS.Machine
