import RangeLIS.Short.LowStep
import RangeLIS.Short.CrossRun

/-!
# Short proof, low calculations, 9: birth, state, and the time of all commands

**Paper:** `sec:low-calculation`, `lem:prices`: "`≲ N S + q g² S x`"; the birth and each save sweep, for `≲ g² S x`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.LowT

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.Curve (full Entry Screen BoxTest Exact)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

variable {W : Truth} {r : Life} {E : Env} {A : GMaker} {Dv : SMaker} {K h k m b a₀ a a' a₂ : ℕ} {kit : LowKit} {Inv : Calc → Truth → ℕ → (ℕ → GView) → (ℕ → ℕ → Prop) → kit.St → Prop}

/-- What `over_ok` says. -/
def OverOk (a₂ : ℕ) : Prop := ∀ (n V k : ℕ) (d μ e : ℤ) (old new : List Curve.Rect) (M M' : Mat), d < μ → μ ≤ e → e - d ≤ n → V ≤ n → Told d μ e V old M → Told d μ e V new M' → Curve.Path (full d (μ - 1) μ e) k M M' → 1 ≤ k →
    let q := overT d μ e old new
    q.cost ≤ L n ^ a₂ * (1 + V) ∧ Exact q.val.2 (full d (μ - 1) μ e) (fun p j => M' p j - M p j) (L n ^ a₂) ∧
      q.val.1.Good (full d (μ - 1) μ e) (fun p j => M' p j - M p j) (L n ^ a₂) (L n ^ a₂ * k) (L n ^ a₂ * k)

/-- The name of the first source is not used without sources. -/
theorem seats_named (G : Given) (C : CalcData) : ∀ (Zs : List (List PaperText.Below.Pt)) (f : ℕ), seatsT A (named G) C false f Zs = seatsT A G C false f Zs
  | [], _ => rfl
  | Z :: Zs, f => by unfold seatsT; rw [seats_named G C Zs (f + 1)]; rfl

section
variable (Y : LowCtx kit Inv b a₀ a a' W r E A Dv K h)
include Y

/-- **The birth.** -/
theorem low_born : (∃ st, (lowBirth kit A Dv r.G).val = lowState kit A Dv W r 0 st none ∧ LowKeep kit Inv a₀ a₂ W r A 0 st none) ∧
    (lowBirth kit A Dv r.G).cost ≤ 20 * (1 + r.G.Z.length + r.G.N.g) + (10 + 4 * L W.n ^ a) * (K * (1 + r.G.Z.length + r.G.N.g)) + (lowCut W r).1.t + 2 * r.G.Z.length + 5 + K * (1 + r.G.Z.length + r.G.N.g * 2) +
      L W.n ^ a' * (K * ((lowCut W r).1.t + r.G.Z.length / r.G.N.S) + (1 + (lowCut W r).1.t) * (1 + lowV W r)) := by
  classical
  have R := Y.room.ok.right
  have sd : r.G.sd = W.seed := R.seed
  have g1 : 1 ≤ r.G.N.g := by have := Y.room.sizes.1; omega
  obtain ⟨-, c1⟩ := cut_ok (leg := false) (src := []) (i₀ := r.G.I.d) (i₁ := r.G.mid) (I := r.G.I) (g := r.G.N.g) Y.hW R.place.slab.2.1 g1 List.Pairwise.nil
  rw [← R.list] at c1
  have cz : (cutT r.G.N.g r.G.I r.G.Z false [] r.G.I.d r.G.mid).val = lowCut W r := by unfold lowCut; rw [R.list]
  obtain ⟨s1, -⟩ := seats_ok (A := A) Y.X.H
  have c2 := fan_born Y.X.A Y.X.K1 Y.X.R Y.X.H Y.X.hi Y.X.I 0
  obtain ⟨g1', g2⟩ := divG_val r.G
  obtain ⟨w1, w2, w3, w4⟩ := sweep_now Y (Nat.zero_le _)
  have vs := view_sum Y (Nat.zero_le _)
  have us : unsaved W r 0 = 0 := congrArg List.length (Curve.Ind.Place.own_self _)
  have f0 : ¬ r.fin 0 := fun ⟨_, q⟩ => by simp at q
  have dv : (chairT Dv (divG r.G)).val = divAt Dv W r 0 := by simp [divAt, chairAt, Chair.run, chairT]
  have dc := Y.legs.birth W _ ((div_sits (early_room Y.room)).life 0) ((div_sits (early_room Y.room)).cond 0 (Nat.zero_le _))
  have dc : (Dv.birth (divG r.G)).cost ≤ K * (1 + (divG r.G).Z.length + r.G.N.g * (1 + 1)) := dc
  have dl := div_len r.G
  have s1' : (seatsT A r.G (lowCut W r).1 false 0 (lowCut W r).2).val = seatsAt A W r 0 := by rw [← seats_named]; exact s1
  constructor
  · refine ⟨(sweepAt kit A Dv W r 0).val, ?_, w1, w2, w3, fun _ => rfl, fun f => absurd f f0⟩
    unfold lowBirth lowState
    rw [sd, us]
    simp only [val_bind, val_toArrayL, val_pure]
    rw [cz, s1', g1', dv]; rfl
  · unfold lowBirth
    rw [sd]
    simp only [cost_bind, val_bind, cost_toArrayL, val_toArrayL, cost_pure]
    rw [cz, s1', g1', dv, seats_len]
    have e0 : (early r).events 0 = 0 := rfl
    rw [e0, Nat.add_zero] at vs
    have w5 := w4.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right vs _))
    unfold sweepAt at w5
    have w5 : (kit.sweep W.seed.n (lowCut W r).1 r.G.I r.G.mid (dividerRead W.seed.n (divAt Dv W r 0).side.old) (viewAt (seatsAt A W r 0).toArray)).cost ≤ _ := w5
    have c2 : (seatsT A r.G (lowCut W r).1 false 0 (lowCut W r).2).cost ≤ (10 + 4 * L W.n ^ a + 2 * 0) * (K * (1 + r.G.Z.length + r.G.N.g * (r.G.src.length + 1))) := by rw [← seats_named]; exact (Nat.le_add_right _ _).trans c2
    rw [Y.src] at c2
    simp only [List.length_nil, Nat.zero_add, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at c2 c1
    have c3 : (chairT Dv (divG r.G)).cost ≤ K * (1 + r.G.Z.length + r.G.N.g * 2) := by
      refine le_trans (le_of_eq ?_) (dc.trans (Nat.mul_le_mul_left _ (by omega)))
      rfl
    omega

variable (hov : OverOk a₂)
include hov

theorem low_act {c : ℕ × Cmd} (hc : r.cs[k]? = some c) {st : kit.St} {last : Option (Entry × Screen × BoxTest)} (S : LowKeep kit Inv a₀ a₂ W r A k st last) :
    let x := (lowState kit A Dv W r k st last).act c.1 c.2
    (∃ st' last', x.val = lowState kit A Dv W r (k + 1) st' last' ∧ LowKeep kit Inv a₀ a₂ W r A (k + 1) st' last') ∧ 1 + x.cost ≤ lowB A Dv W r K a a' a₂ k := by
  obtain ⟨D, c⟩ := c
  cases c with
  | event v => exact act_event Y hov hc S
  | finish => exact act_finish Y hov hc S
  | renew => exact act_renew Y hov hc S

variable (V : Solvers)

/-- **The state of the program.** -/
theorem low_playing : ∀ {k : ℕ}, k ≤ r.cs.length → ∃ st last, r.splay (lowWith V kit A Dv) k = lowState kit A Dv W r k st last ∧ LowKeep kit Inv a₀ a₂ W r A k st last
  | 0, _ => by
    obtain ⟨⟨st, e, S⟩, -⟩ := low_born (a₂ := a₂) Y
    exact ⟨st, none, e, S⟩
  | k + 1, hk => by
    obtain ⟨st, last, e, S⟩ := low_playing (k := k) (by omega)
    obtain ⟨c, hc⟩ : ∃ c, r.cs[k]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨⟨st', last', e', S'⟩, -⟩ := low_act Y hov hc S
    refine ⟨st', last', ?_, S'⟩
    rw [← e']
    show (match r.cs[k]? with | some c => ((lowWith V kit A Dv).act (r.splay (lowWith V kit A Dv) k) c.1 c.2).val | none => r.splay (lowWith V kit A Dv) k) = _
    rw [hc, e]; rfl

theorem low_price (hk : k < r.cs.length) : r.sprice (lowWith V kit A Dv) k ≤ lowB A Dv W r K a a' a₂ k := by
  obtain ⟨st, last, e, S⟩ := low_playing Y hov V hk.le
  obtain ⟨c, hc⟩ : ∃ c, r.cs[k]? = some c := ⟨_, List.getElem?_eq_getElem hk⟩
  obtain ⟨-, q⟩ := low_act Y hov hc S
  refine le_trans (le_of_eq ?_) (Nat.le_of_succ_le (le_trans (le_of_eq (Nat.succ_eq_one_add _)) q))
  unfold Life.sprice
  rw [hc, e]; rfl
end

end RangeLIS.Short.LowT
