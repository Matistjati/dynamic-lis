import RangeLIS.Short.LowMain
import RangeLIS.Short.LegOkay

/-!
# Short proof, low calculations, 12: what the rectangle supplies

**Paper:** `lem:prices`, `sec:finish` for a low rectangle.

* after `finish`: the old scores from the desk of the last save, the new ones from the present desk, the change from the rectangles; the prices do not depend on the groups inside;
* in a period: **thm:calc**, with the inputs as the part `0`;
* without an event since the last save: nothing has changed.
-/

set_option autoImplicit false

namespace RangeLIS.Short.LowT

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.Curve (full Entry Screen BoxTest Exact)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

/-- What `thm_calc` says of a program, with its exponent. -/
def CalcOk (b a a' : ℕ) (scr : {τ : Type} → ℕ → CalcData → ℤ → ℤ → Desk τ → Parts → ℕ → Screen) : Prop :=
  ∀ (τ : Type) (n κ cφ cρ : ℕ) (C : Calc) (W : Truth) (K : Desk τ) (X : Parts) (u D : ℕ) (src : ℕ → List PaperText.Below.Pt), At b n (L n ^ a) κ cφ cρ C W K X u D src →
    let k := (C.I.own W u D).length
    (scr n C.toCalcData C.I.d C.I.e K X k).Good (C.shape C.I C.t) (fun i z => C.F D C.t i z - C.F u C.t i z) (L n ^ a' * κ) (L n ^ a' * ((C.t + cφ) * k)) (L n ^ a' * ((κ * (C.t * (C.t + cφ)) + cρ) * k))

variable {W : Truth} {r : Life} {E : Env} {A : GMaker} {Dv : SMaker} {K K' h k b a₀ a a' a₂ aI m κ : ℕ} {kit : LowKit} {Inv : Calc → Truth → ℕ → (ℕ → GView) → (ℕ → ℕ → Prop) → kit.St → Prop} {V : Solvers} {st : kit.St} {last : Option (Entry × Screen × BoxTest)}

section
variable (Y : LowCtx kit Inv b a₀ a a' W r E A Dv K h) (hk : k ≤ r.cs.length)
include Y hk

/-- **After `finish`.** -/
theorem side_done (S : LowKeep kit Inv a₀ a₂ W r A k st last) (f : r.fin k) :
    ((lowState kit A Dv W r k st last).side V).Good (lowS r) (transAt W r.G.I (r.saved k)) (transAt W r.G.I (r.date k)) (unsaved W r k) (L W.n ^ a₀ + L W.n ^ a₂) (L W.n ^ a₀ + L W.n ^ a₂)
      ((L W.n ^ a₀ + L W.n ^ a₂) * unsaved W r k) ((L W.n ^ a₀ + L W.n ^ a₂) * unsaved W r k) (r.fin k) := by
  classical
  have R := Y.room.ok.right
  obtain ⟨⟨old, q⟩, rfl, o1, o2, o3⟩ := S.done f
  have d1 : deskDate r k = r.date k := by unfold deskDate; rw [(early_dates R hk).2.1, if_pos f]
  have new := S.read
  rw [d1] at new
  refine ⟨fun p z g => (o1 p z g).imp id fun x => x.trans (Nat.le_add_right _ _), (low_path Y.hW R.place (saved_le R hk).2 _ _ _ _).near, ?_, fun _ p z g => (new p z g).imp id fun x => x.trans (Nat.le_add_right _ _),
    fun _ B hB => (o2 B hB).imp id fun x => x.trans (Nat.le_add_left _ _)⟩
  exact Curve.Little.good_mono o3 (fun _ _ _ => rfl) (Nat.le_add_left _ _) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

/-- The parts in a period. -/
theorem low_parts (TI : InputOk b aI V.input) (S : LowKeep kit Inv a₀ a₂ W r A k st last) (f : ¬ r.fin k) (pos1 : 1 ≤ unsaved W r k) : let κ := 4 * L W.n ^ aI * K
    ((lowState kit A Dv W r k st last).parts V).Good (lowQ W r) W (r.saved k) (r.date k) (1 + 2 * L W.n ^ a) κ (κ * r.G.N.g) (κ * κ * r.G.N.g ^ 2) False fun f => (partG W (early r) (lowCut W r).1 false (f - 1)).src := by
  classical
  intro κ
  have R := Y.room.ok.right
  have P := pos_le r k
  obtain ⟨e1, e2, e3, -, -⟩ := early_dates R hk
  rw [if_neg f] at e2
  have K1 := Y.X.K1
  have w1 : 1 ≤ L W.n ^ aI := L_pos _ _
  have kk : K ≤ κ := by show K ≤ 4 * L W.n ^ aI * K; exact Nat.le_mul_of_pos_left _ (by omega)
  have sv := (early_date R P).1
  rw [e2] at sv
  have dt := (saved_le R hk).2
  have dn := (Clock.date_now R hk).2
  have g1 : 1 ≤ r.G.N.g := by have := Y.room.sizes; omega
  constructor
  · intro f' h1 h2
    have G := Y.X.view_good P h1 h2
    simp only [e3, ite_false] at G
    rw [e1, e2] at G
    exact G.larger (by omega) kk (Nat.mul_le_mul_right _ kk) (Nat.mul_le_mul_right _ (Nat.mul_le_mul kk kk))
  · intro f' hf
    cases f' with
    | zero =>
      have rd := fun x x1 x2 => divider_now Y P (x := x) x1 x2
      rw [e2] at rd
      have df := div_diff (r := early r) (early_room Y.room) Y.legs Y.X.w1 K1 P e3
      rw [e1, e2] at df
      have G := inputs_side (now := r.now) TI Y.hW Y.ok Y.room.mid Y.all sv dt dn K1 g1 rd pos1 df
      have sd : r.G.sd.n = W.n := by rw [R.seed]; rfl
      show ((lowState kit A Dv W r k st last).inputs V).Good _ _ _ _ _ _ _ _ _
      unfold LowState.inputs lowState
      dsimp only
      rw [sd]
      exact G
    | succ f' =>
      show idleSide.Good _ _ _ _ _ _ _ _ _
      have e : ∀ i z, ¬ ((lowCut W r).1.newShape r.G.I (f' + 1)).Feas i z := fun i z q => by
        have q := Curve.feas_full.1 q
        have hf : f' + 1 ≤ (lowCut W r).1.t := hf
        rw [Y.all.2 _ hf, Y.all.2 _ (by omega : f' ≤ (lowCut W r).1.t)] at q
        omega
      exact idle_good e (near_empty e) (K1.trans kk)

/-- **In a period.** -/
theorem side_open (TI : InputOk b aI V.input) (TC : CalcOk b m κ V.screen) (h1 : 1 + 2 * L W.n ^ a ≤ L W.n ^ m) (h2 : L W.n ^ a' ≤ L W.n ^ m) {q : ℕ} (hq : ∀ n g t K k : ℕ, 1 ≤ K → 1 ≤ g → t ≤ 2 * g → let K' := K * L n ^ q
      L n ^ κ * K ≤ K' ∧ L n ^ κ * ((t + K * g) * k) ≤ K' * g * k ∧ L n ^ κ * ((K * (t * (t + K * g)) + K * K * g ^ 2) * k) ≤ K' * K' * g ^ 2 * k)
    (hK' : 4 * L W.n ^ aI * K * L W.n ^ q ≤ K') (S : LowKeep kit Inv a₀ a₂ W r A k st last) (f : ¬ r.fin k) :
    ((lowState kit A Dv W r k st last).side V).Good (lowS r) (transAt W r.G.I (r.saved k)) (transAt W r.G.I (r.date k)) (unsaved W r k) (L W.n ^ a₀ + L W.n ^ a₂) K' (K' * r.G.N.g * unsaved W r k) (K' * K' * r.G.N.g ^ 2 * unsaved W r k) (r.fin k) := by
  classical
  have R := Y.room.ok.right
  have P := pos_le r k
  obtain rfl := S.calm f
  have K1 := Y.X.K1
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁, κ₁ = 4 * L W.n ^ aI * K := ⟨_, rfl⟩
  have k1 : 1 ≤ κ₁ := by rw [hκ₁]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (L_pos _ _)) K1
  rw [← hκ₁] at hK'
  have KK : 1 ≤ K' := (Nat.mul_pos k1 (L_pos _ _)).trans_le hK'
  have d1 : deskDate r k = r.saved k := by unfold deskDate; rw [(early_dates R hk).2.1, if_neg f]
  have old := S.read
  rw [d1] at old
  have old : (kit.read st).Reads (lowS r) (transAt W r.G.I (r.saved k)) (L W.n ^ a₀ + L W.n ^ a₂) := fun p z g => (old p z g).imp id fun x => x.trans (Nat.le_add_right _ _)
  have pa := low_path Y.hW R.place (saved_le R hk).2 r.G.I.d (r.G.mid - 1) r.G.mid r.G.I.e
  by_cases z : unsaved W r k = 0
  · have o : r.G.I.own W (r.saved k) (r.date k) = [] := List.eq_nil_of_length_eq_zero z
    have same : transAt W r.G.I (r.date k) = transAt W r.G.I (r.saved k) := (trans_flat (pop_flat Y.hW (saved_le R hk).2 o)).symm
    unfold lowState LowState.side
    simp only [z, ite_true]
    rw [same]
    simp only [Nat.mul_zero]
    exact calm_good (κ := K') (φ := 0) (ρ := 0) old pa.rising.1 KK
  · have pos1 : 1 ≤ unsaved W r k := by omega
    have g1 : 1 ≤ r.G.N.g := by have := Y.room.sizes; omega
    have sn : r.G.sd.n = W.n := by rw [R.seed]; rfl
    have lb := R.place.labels
    have mid := Y.room.mid
    have I' := Y.laws.weak _ _ _ (rawAt A W r (pos r k)) (viewAt (seatsAt A W r (pos r k)).toArray) _ (fun f j => (((viewAt (seatsAt A W r (pos r k)).toArray) f).term j).val ≠ none) st S.inv (Here.view_follow rfl _) (fun f j q => by
      obtain ⟨h1, h2⟩ := fan_out q
      exact ⟨h1, h2, (Here.view_names h1 h2 j).1 q⟩)
    have dsk := Y.laws.desk _ _ _ _ _ _ I' (Y.X.view_reads (Q := lowQ W r) rfl rfl P) (fun f j _ _ q => q)
    rw [d1] at dsk
    have pts := low_parts Y hk (V := V) TI S f pos1
    dsimp only at pts
    rw [← hκ₁] at pts
    have sv := (early_date R P).1
    have e2 := (early_dates R hk).2.1
    rw [if_neg f] at e2
    rw [e2] at sv
    have dt := (saved_le R hk).2
    have dn := (Clock.date_now R hk).2
    have at_ : At b W.n (L W.n ^ m) κ₁ (κ₁ * r.G.N.g) (κ₁ * κ₁ * r.G.N.g ^ 2) (lowQ W r) W (kit.desk st (viewAt (seatsAt A W r (pos r k)).toArray)) ((lowState kit A Dv W r k st none).parts V) (r.saved k) (r.date k) _ :=
      ⟨⟨Y.hW, rfl, Y.big⟩, calc_until Y.ok (sv.trans dt) dn, ⟨sv, dt⟩, ⟨Y.few, by
        show (lowCut W r).1.i₁ - (lowCut W r).1.fst (lowCut W r).1.t ≤ _
        rw [Y.all.1, Y.all.2 _ le_rfl]; omega, k1⟩, desk_larger dsk h2, parts_larger pts h1⟩
    have G := TC _ _ _ _ _ _ _ _ _ _ _ _ at_
    obtain ⟨f1, f2, f3⟩ := hq W.n r.G.N.g (lowCut W r).1.t κ₁ (unsaved W r k) k1 g1 (Y.X.H.few.trans (by show r.G.N.g ≤ _; omega))
    have sh : (lowQ W r).shape (lowQ W r).I (lowQ W r).t = full r.G.I.d r.G.mid r.G.I.d r.G.I.e := by
      show full ((lowCut W r).1.fst (lowCut W r).1.t) (lowCut W r).1.i₁ r.G.I.d r.G.I.e = _
      rw [Y.all.1, Y.all.2 _ le_rfl]
    dsimp only at G
    rw [sh] at G
    have G := G.cut (a := r.G.I.d) (b := r.G.mid - 1) (c := r.G.mid) (d := r.G.I.e) le_rfl (by omega) (by omega) le_rfl le_rfl le_rfl
    have val := (low_calc Y.hW R.place R.span Y.X.H.cuts mid Y.all).2
    have kq : κ₁ * L W.n ^ q * (κ₁ * L W.n ^ q) * r.G.N.g ^ 2 ≤ K' * K' * r.G.N.g ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hK' hK')
    unfold lowState LowState.side
    dsimp only
    rw [if_neg z, sn]
    refine ⟨old, pa.near, ?_, fun q => absurd q f, fun q => absurd q f⟩
    refine Curve.Little.good_mono G (fun i z g => ?_) (f1.trans hK') (f2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK'))) (f3.trans (Nat.mul_le_mul_right _ kq))
    have g := Curve.feas_full.1 g
    beta_reduce
    rw [← val _ (sv.trans dt) dn i z (by omega) (by omega) (by omega) (by omega), ← val _ sv (dt.trans dn) i z (by omega) (by omega) (by omega) (by omega)]
    rfl
end

end RangeLIS.Short.LowT
