import RangeLIS.Machine.BelowFree
import RangeLIS.Machine.BelowUp
import RangeLIS.Machine.BelowTypes

/-!
# The three jobs of the frame that can be stopped

A phase in an epoch (`ePush`), a new epoch from the mirror (`eRenew`), a query in an epoch (`eAsk`). `push_job`, `renew_job`, `ask_job`: each has a program that satisfies `Job` (`BelowStop.lean`). The conditions
`Safe` in `σ` are asked for only if the cost is at most the limit.

`GState` is the state of an epoch under another name, so that the translator keeps it with `GState.ty`: right in `σ` and in every setting above `σ` in which all numbers fit.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

namespace RangeLIS.BelowHalf.Frame.Layers

/-- A new epoch, from the mirror. -/
def eRenew (e : Env) (M : Array (Option ℕ)) : Steps EState := renewS E e M

/-- The state of an epoch. -/
def GState : Type := EState

end RangeLIS.BelowHalf.Frame.Layers

open RangeLIS.BelowHalf.Frame.Layers in
keeps_functions eRenew
auto RangeLIS.BelowHalf.Frame.Layers.eRenew

namespace RangeLIS.Machine

free_lemmas C.RangeLIS.BelowHalf.Frame.Layers.eRenew.Safe

namespace Below

open V RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.BelowHalf.Frame.Layers
open C.RangeLIS.BelowHalf.Frame.Layers

@[cert_ty] def GState.ty (σ : Setting) : Ty GState := Ty.above (α := EState) epT σ
instance {σ : Setting} : Free (GState.ty σ) := ⟨fun _ => rfl⟩
instance {σ : Setting} : Flat (GState.ty σ) := ⟨id⟩

theorem up_mirror : Up fun σ => Ty.array σ (Ty.nat σ).opt := Up.array (A := fun σ => (Ty.nat σ).opt) (Up.opt up_nat)

theorem up_point : Up fun σ => (Ty.int σ).prod (Ty.int σ) := up_int.prod up_int

/-! ### The programs -/

noncomputable def pushP : V :=
  seq (both (path [false]) (both (path [true, false]) (both (path [true, true, false]) (path [true, true, true])))) ePush.code
noncomputable def askP : V :=
  seq (both (path [false]) (both (path [true, false]) (both (path [true, true, false]) (path [true, true, true])))) eAsk.code
noncomputable def renewP : V := seq (both (path [false]) (path [true])) eRenew.code

theorem push₁ : ePush.req_1 ≤ fk := by decide +kernel
theorem push₂ : ePush.req_2 (s_fk := fk) (s_fK := fK) ≤ fK := by decide +kernel
theorem ask₁ : eAsk.req_1 ≤ fk := by decide +kernel
theorem ask₂ : eAsk.req_2 (s_fk := fk) (s_fK := fK) ≤ fK := by decide +kernel
theorem renew₁ : eRenew.req_1 ≤ fk := by decide +kernel
theorem renew₂ : eRenew.req_2 (r_fk := fk) (r_fK := fK) ≤ fK := by decide +kernel

theorem push_small : pushP.small = true := by decide +kernel
theorem ask_small : askP.small = true := by decide +kernel
theorem renew_small : renewP.small = true := by decide +kernel

/-! ### The jobs -/

variable {σ : Setting} {n k : ℕ} {e : Env} {s : GState}

theorem dom_free {τ : Setting} (h : Free' τ) (z : ℤ) : dom τ z := Or.inr h.1

theorem push_job (tight : Tight σ) {z : WaveLIS.Point} {up : Bool} (safe : (ePush e s z up).cost ≤ k → ePush.Safe σ e s z up (dom σ) (dom σ)) (u : V)
    (hu : ((C.RangeLIS.BelowHalf.Frame.Env.ty σ).prod ((GState.ty σ).prod (((Ty.int σ).prod (Ty.int σ)).prod Ty.bool))).R n (e, (s, (z, up))) u) :
    u.Bdd (2 ^ (σ.L - 1)) ∧ Job epT σ k 100000000 100000000 pushP u (ePush e s z up) := by
  obtain ⟨ve, _, rfl, h1, vs, _, rfl, h2, vz, vu, rfl, h3, h4⟩ := hu
  have ref : Above σ (big σ 0) := big_above σ 0
  refine ⟨⟨(up_env (m := 0) tight ref h1).2, h2.2, (up_point (m := 0) tight ref h3).2, (up_bool (m := 0) tight ref h4).2⟩, fun τ ab near le => ?_⟩
  have sf : ePush.Safe τ e s z up (dom τ) (dom τ) := by
    rcases near with ⟨rfl, hc⟩ | fr
    · exact safe hc
    · exact ePush.Safe.free _ _ _ _ _ _ _ fr (dom_free fr) (dom_free fr)
  have c := ePush.cert ab.slow e s z up (s_fk := fk) (s_fK := fK) (s_dom0 := dom τ) (s_dom1 := dom τ) (n := (ePush e s z up).cost) (K := ePush.req (s_fk := fk) (s_fK := fK))
    (ρ := pair ve (pair vs (pair vz vu))) (input [false] rfl (up_env (m := 0) tight ab h1).1) (input [true, false] rfl (h2.1 τ ⟨ab, near.imp (·.1) id⟩))
    (input [true, true, false] rfl (up_point (m := 0) tight ab h3).1) (input [true, true, true] rfl h4) le_rfl push₁ push₂ sf
  obtain ⟨v, hv, ev⟩ := run_of c le
  exact ⟨v, hv, ev.mono (Nat.mul_le_mul_left _ (Nat.add_le_add (by decide +kernel) (Nat.mul_le_mul_right _ (by decide +kernel))))⟩

theorem ask_job (tight : Tight σ) {i j : ℤ} (safe : (eAsk e s i j).cost ≤ k → eAsk.Safe σ e s i j (dom σ) (dom σ)) (u : V)
    (hu : ((C.RangeLIS.BelowHalf.Frame.Env.ty σ).prod ((GState.ty σ).prod ((Ty.int σ).prod (Ty.int σ)))).R n (e, (s, (i, j))) u) :
    u.Bdd (2 ^ (σ.L - 1)) ∧ Job Ty.int σ k 100000000 100000000 askP u (eAsk e s i j) := by
  obtain ⟨ve, _, rfl, h1, vs, _, rfl, h2, vz, vu, rfl, h3, h4⟩ := hu
  have ref : Above σ (big σ 0) := big_above σ 0
  refine ⟨⟨(up_env (m := 0) tight ref h1).2, h2.2, (up_int (m := 0) tight ref h3).2, (up_int (m := 0) tight ref h4).2⟩, fun τ ab near le => ?_⟩
  have sf : eAsk.Safe τ e s i j (dom τ) (dom τ) := by
    rcases near with ⟨rfl, hc⟩ | fr
    · exact safe hc
    · exact eAsk.Safe.free _ _ _ _ _ _ _ fr (dom_free fr) (dom_free fr)
  have c := eAsk.cert ab.slow e s i j (s_fk := fk) (s_fK := fK) (s_dom0 := dom τ) (s_dom1 := dom τ) (n := (eAsk e s i j).cost) (K := eAsk.req (s_fk := fk) (s_fK := fK))
    (ρ := pair ve (pair vs (pair vz vu))) (input [false] rfl (up_env (m := 0) tight ab h1).1) (input [true, false] rfl (h2.1 τ ⟨ab, near.imp (·.1) id⟩))
    (input [true, true, false] rfl (up_int (m := 0) tight ab h3).1) (input [true, true, true] rfl (up_int (m := 0) tight ab h4).1) le_rfl ask₁ ask₂ sf
  obtain ⟨v, hv, ev⟩ := run_of c le
  exact ⟨v, hv, ev.mono (Nat.mul_le_mul_left _ (Nat.add_le_add (by decide +kernel) (Nat.mul_le_mul_right _ (by decide +kernel))))⟩

theorem renew_job (tight : Tight σ) {N : Array (Option ℕ)} (safe : (eRenew e N).cost ≤ k → eRenew.Safe σ e N (dom σ) (dom σ)) (u : V)
    (hu : ((C.RangeLIS.BelowHalf.Frame.Env.ty σ).prod (Ty.array σ (Ty.nat σ).opt)).R n (e, N) u) :
    u.Bdd (2 ^ (σ.L - 1)) ∧ Job epT σ k 100000000 100000000 renewP u (eRenew e N) := by
  obtain ⟨ve, vm, rfl, h1, h2⟩ := hu
  have ref : Above σ (big σ 0) := big_above σ 0
  refine ⟨⟨(up_env (m := 0) tight ref h1).2, (up_mirror (m := 0) tight ref h2).2⟩, fun τ ab near le => ?_⟩
  have sf : eRenew.Safe τ e N (dom τ) (dom τ) := by
    rcases near with ⟨rfl, hc⟩ | fr
    · exact safe hc
    · exact eRenew.Safe.free _ _ _ _ _ fr (dom_free fr) (dom_free fr)
  have c := eRenew.cert ab.slow e N (r_fk := fk) (r_fK := fK) (dom_0 := dom τ) (dom_1 := dom τ) (n := (eRenew e N).cost) (K := eRenew.req (r_fk := fk) (r_fK := fK))
    (ρ := pair ve vm) (input [false] rfl (up_env (m := 0) tight ab h1).1) (input [true] rfl (up_mirror (m := 0) tight ab h2).1) le_rfl renew₁ renew₂ sf
  obtain ⟨v, hv, ev⟩ := run_of c le
  exact ⟨v, hv, ev.mono (Nat.mul_le_mul_left _ (Nat.add_le_add (by decide +kernel) (Nat.mul_le_mul_right _ (by decide +kernel))))⟩

end Below
end RangeLIS.Machine
