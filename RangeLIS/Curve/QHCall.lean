import RangeLIS.Curve.QHCallReal
import RangeLIS.Curve.WEParts
import RangeLIS.Curve.WESearch

/-!
# `CallsPart`: the prices of the calls of the searches

**Paper:** `lem:row-screen`, `cor:row-long`.

`call_costs`: in a true life every call of `start`, `move`, `set` costs at most `K'` times its units (`CallCosts`): the hypotheses of the three programs hold at every command (`QHCallAll.lean`, with the invariant `Searched`), and their prices are in the units of `CallCosts` (`QHCallReady.lean`).
`calls_part`: the hypothesis `CallsPart` of the join, for all tools with the searches `names B`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open RangeLIS.PaperText.Below (Ev bits)
open RangeLIS.BelowHalf.Store (tableGood)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (compose sense composeMake deskAt depthAt meaning CallCosts CallsPart LogOk CutOk SmallOk)
open DynLIS.CubeOuter (Price)

/-- There is a price for the two programs at a birth. -/
theorem exists_pays : ∃ P : Price, Pays P := by
  refine ⟨⟨clipBirthGood.1.c + flatPickPrf.1.c, clipBirthGood.1.e + flatPickPrf.1.e⟩, fun n κ => ?_⟩
  have h : 1 ≤ DynLIS.CubeOuter.lg n := by unfold DynLIS.CubeOuter.lg; omega
  have a := Nat.pow_le_pow_right h (Nat.le_add_right clipBirthGood.1.e flatPickPrf.1.e)
  have b := Nat.pow_le_pow_right h (Nat.le_add_left flatPickPrf.1.e clipBirthGood.1.e)
  unfold Price.unit
  dsimp only
  calc _ ≤ clipBirthGood.1.c * (κ + 1) * DynLIS.CubeOuter.lg n ^ (clipBirthGood.1.e + flatPickPrf.1.e) + flatPickPrf.1.c * (κ + 1) * DynLIS.CubeOuter.lg n ^ (clipBirthGood.1.e + flatPickPrf.1.e) :=
        Nat.add_le_add ((le_of_eq (by ring)).trans (Nat.mul_le_mul_left _ a)) ((le_of_eq (by ring)).trans (Nat.mul_le_mul_left _ b))
    _ = _ := by ring

/-- The factor of all calls. -/
def allC (P : Price) (e n K : ℕ) : ℕ := 2 * callC P birthGood.1 refitGood.1 reweighGood.1 jointGood.1 e n K + 2 * callC P tableGood.1 refitGood.1 reweighGood.1 jointGood.1 e n K + K

theorem allC_mild (P : Price) (e : ℕ) : Mild (allC P e) := (((Mild.const 2).mul (callC_mild P _ _ _ _ e)).add ((Mild.const 2).mul (callC_mild P _ _ _ _ e))).add Mild.self

variable {T₀ : Tools} {B : ℕ} {N : Ind.Num} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Ind.Truth} {r : Script (composeMake (withNames T₀ B) B N A A')} {κ₀ K k D m : ℕ} {P : Price} {g : Gen}

/-- Artificial names: an event asks nothing. -/
theorem move_quick (x : Desk₀) (g : Gen) (D : ℕ) (v : Ev) (n : St) (h : n.real = false) : (moveT x g D v n).cost = 1 := by
  unfold moveT; simp [h]

theorem lab_nums (hW : W.Ok B) (hκ : κ₀ ≤ K) : Nums (labN Z Z' W r κ₀ K P k D g) P B W.n K where
  size := rfl
  base := hκ
  const := le_rfl
  read := show K + 4 * κ₀ ≤ 5 * K by omega
  own := Nat.add_le_add (show K + 4 * κ₀ ≤ 5 * K by omega) (unit_le P le_rfl (show K + 4 * κ₀ ≤ 5 * K by omega))
  room := le_rfl
  events := hW.short

/-- **The prices of all calls** in a true life. -/
theorem call_costs (h : Body (sense (withNames T₀ B) B) N K Z Z' W r) (hr : r.Right ((sense (withNames T₀ B) B).of N Z Z') W N.S κ₀) (hW : W.Ok B) (hc : Calls W r) (hP : Pays P) (hκ : κ₀ ≤ K) (hK : 1 ≤ K) (hS : 1 ≤ N.S ∧ N.S ≤ W.n) :
    CallCosts W r (allC P B W.n K) where
  start m D c hm π hπ g hg hor := by
    have h' := upto_at hr hm
    have hb : r.I.date W g.birth = D := by
      rcases hor with q | ⟨⟨L, rfl⟩, q, -⟩
      · exact q.2
      · have e : D = r.I.D₀ := by
          rcases (hr.exposed m D L hm).2 with a | ⟨π', a, -⟩
          · exact a.2.2
          · rw [q] at a; cases a
        have := life_ends (I := r.I) (W := W) h.frame.good h'.le.2.1 le_rfl hg
        omega
    have R := ready_start (P := P) h hr hW hc le_rfl le_rfl h' hm hπ hg hb
    refine (R.cost (P₄ := refitGood.1) (P₅ := reweighGood.1) (P₆ := jointGood.1) clipBirthGood.2 birthGood.2 flatPickPrf.2 hP (lab_nums hW hκ) (h.frame.slopes (m + 1) D h').1 (fun C => rfl) (fun C hC hh => ?_) r.φ.real).trans (Nat.mul_le_mul_right _ (by unfold allC; omega))
    have H := h.term h' le_rfl hg hC
    rw [if_pos (show (Script.kit (Φ := compose (withNames T₀ B) B) (N := N) (A := A) (A' := A') r W (m + 1)).high C = true from hh)] at H
    obtain ⟨H₀, st⟩ := H.stand
    exact List.ne_nil_of_length_pos st.some.1
  move m v e hm ne g hg hs hb n hn := by
    have h' := upto_at hr hm
    cases real : r.φ.real with
    | true =>
      rw [starts_event hm] at ne
      have hS := searched_of h hr hW hc hP h' m (Nat.le_succ m) v (Nat.le_succ v) (pre_event hr hm)
      have R := ready_move (P := P) h hr hW le_rfl le_rfl h' hm real ne hg hb hS hn
      have cnt : r.φ.count = (r.φ.n₁ + 1 - r.φ.n₀).toNat := by unfold Fam.count; rw [if_pos real]
      rw [cnt]
      refine (R.cost (P₂ := birthGood.1) (P₅ := reweighGood.1) (P₆ := jointGood.1) (Y := depthAt W r (m + 1)) flatPickPrf.2 refitGood.2 (fun n κ => (Nat.le_add_left _ _).trans (hP n κ)) (lab_nums hW hκ) (fun C => rfl) (fun C => rfl) (fun C => rfl) fun C γ l hl => ?_).trans
        (Nat.mul_le_mul_right _ (by unfold allC; omega))
      have hl : ((Script.kit (Φ := compose (withNames T₀ B) B) (N := N) (A := A) (A' := A') r W (m + 1)).stand C)[γ]? = some l := hl
      constructor
      · show (onLay _ C γ 0 StandLayer.p₁ + 1 - onLay _ C γ 0 StandLayer.p₀).toNat = _
        rw [onLay_eq hl, onLay_eq hl]
      · show Ind.refOf ((taleOf W r.I _ _ (r.I.date W g.birth) C).ad γ) v = _
        have ead : (taleOf W r.I (Script.kit (Φ := compose (withNames T₀ B) B) (N := N) (A := A) (A' := A') r W (m + 1)) (depthAt W r (m + 1)) (r.I.date W g.birth) C).ad γ = (depthAt W r (m + 1)).at_ C l := by simp only [taleOf, onLay_eq hl]
        exact congrArg (fun f => Ind.refOf f v) ead
    | false =>
      have q := (real_play hr hn).trans real
      have one := move_quick (deskAt W r m) g (v + 1) e n q
      refine (show _ ≤ _ from one.le).trans (Nat.mul_pos (lt_of_lt_of_le hK (by unfold allC; omega)) (by omega))
  set m D L hm ne g hg n hn := by
    intro L' _
    have h' := upto_at hr hm
    have hS' := searched_of h hr hW hc hP h' m (Nat.le_succ m) D le_rfl (pre_change hr (show (Cmd.expose L).change = true from rfl) hm)
    have R := ready_set (P := P) h hr hW le_rfl le_rfl h' hm ne hg hS' hn
    have few : g.terms.length ≤ termsC W.n K := (h.terms_le hK hS.1 h' le_rfl hg).trans (Nat.mul_le_mul_left _ hS.2)
    exact (R.cost (P₄ := refitGood.1) reweighGood.2 jointGood.2 tableGood.2 (lab_nums hW hκ) few).trans (Nat.mul_le_mul_right _ (by unfold allC; omega))

theorem costs_mono {T : Tools} {r : Script (composeMake T B N A A')} {K₁ K₂ : ℕ} (h : CallCosts W r K₁) (le : K₁ ≤ K₂) : CallCosts W r K₂ where
  start m D c hm π hπ g hg hor := (h.start m D c hm π hπ g hg hor).trans (Nat.mul_le_mul_right _ le)
  move m v e hm ne g hg hs hb n hn := (h.move m v e hm ne g hg hs hb n hn).trans (Nat.mul_le_mul_right _ le)
  set m D L hm ne g hg n hn := fun c => (h.set m D L hm ne g hg n hn c).trans (Nat.mul_le_mul_right _ le)

/-- **The prices of the calls of the searches**: the hypothesis `CallsPart` of the join, for the tools `T₀` with the searches `names B`. -/
theorem calls_part (T₀ : Tools) (B : ℕ) (hl : LogOk B T₀.log) (hc : CutOk B T₀.cut) (hs : SmallOk B T₀.small) : CallsPart B (withNames T₀ B) := by
  obtain ⟨b₁, h1⟩ := searched_life hl hc hs
  obtain ⟨P, hP⟩ := exists_pays
  obtain ⟨b₂, h2⟩ := allC_mild P B
  refine ⟨b₁ + b₂, fun p st κ₀ K K' A A' Z Z' W r hB hS h => ?_⟩
  obtain ⟨calls, -⟩ := h1 p st κ₀ K K' A A' Z Z' W r (hB.less (by omega)) hS h.1
  have hr := hS.right
  have same := hB.place.num.same.1
  rw [← same] at hr
  have hbit : 1 ≤ bits p.n := Nat.clog_pos (by norm_num) (by unfold PaperText.Below.NN; omega)
  have hK : 1 ≤ K := (Nat.one_le_pow _ _ (by omega)).trans (hB.read.1.trans hB.read.2)
  have one := hB.par.one
  refine costs_mono (call_costs h.1 hr hS.truth.1 calls hP hB.read.2 hK (by rw [same, hS.truth.2]; exact ⟨one.1, one.2.2.2⟩)) ?_
  have g := hB.less (show b₂ ≤ b₁ + b₂ by omega)
  rw [hS.truth.2]
  exact (h2 p.n K hK).trans g.up

end RangeLIS.Curve.Quest
