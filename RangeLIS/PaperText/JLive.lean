import RangeLIS.PaperText.JMain
import RangeLIS.PaperText.ELiveTime

/-!
# `lem:live` in the words of the text, for the procedures of the text

`lem_liveT` is `lem_live` (`ELiveTime.lean`) with the programs `liveStartT`, `readT`, `changeT` and the version `LiveT` of three stores in place of the programs of the library.  The translation of the words (`shapeOf`, `top_iff`, `ends_iff`, …) is that
of `ELiveTime.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.E

open RangeLIS.PaperText.Below RangeLIS.BelowHalf
open RangeLIS.BelowHalf.Meet (Shape Rising Top Wins Sits Edit MaskEnds)

variable {F : Frame} {ω : ℤ → ℤ} {σ : ℤ → ℤ → ℤ} {G : ℤ → ℤ} {s z : ℤ}

/-- **`lem:live`** for the procedures *Start* and `Change` of the text: "in which each of the following takes `Õ(1)` time: to start it; to find `g(z)` and the least and the greatest best row at a column `z`; to carry out a change, and to return the
interval `J` of the columns at which `g` changes. A change makes a new version. Every old version can be read and changed again".  One operation costs `P.unit n κ = c · lg n ^ e · (κ + 1)` steps with the fixed price `P = liveGoodT.1`, if one call of a
reader costs `κ`.  `V` is any version for the weights `ω` and the scores `σ`; it is an input that stays as it is. -/
theorem _root_.RangeLIS.PaperText.Below.lem_liveT (hF : F.Mono) (hfull : F.Full) (hr : F.r₀ ≤ F.r₁) {n κ : ℕ} {B : Dual.Base}
    {σ₀ : ℤ → ℤ → ℤ} {ω₀ G₀ g₀ u₀ : ℤ → ℤ} (hB : B.Good κ (shapeOf F) σ₀ ω₀ G₀ g₀ u₀) (h1 : B.hi - B.lo ≤ n) (h2 : B.x1 - B.x0 ≤ n) :
    let P : DynLIS.CubeOuter.Price := liveGoodT.1
    (IsT B (shapeOf F) G₀ g₀ u₀ (liveStartT B).val σ₀ ω₀ G₀ ∧ (liveStartT B).cost ≤ P.unit n 0) ∧
    ∀ (V : LiveT) (σ : ℤ → ℤ → ℤ) (ω G : ℤ → ℤ) (m : ℤ → ℤ → Steps ℤ), IsT B (shapeOf F) G₀ g₀ u₀ V σ ω G →
      Dual.ReadsMat m κ (shapeOf F) σ →
      (∀ z, F.Col z → let r := readT B m V z
        r.val = (F.g ω σ z, F.lo ω σ z, F.hi ω σ z) ∧ r.cost ≤ P.unit n κ) ∧
      (∀ (up : Bool) (x y : ℤ), let τ : ℤ := Dual.sign up
        let ω' : ℤ → ℤ := fun s => if x ≤ s ∧ s ≤ y then ω s + τ else ω s
        let r := changeT B m m V (Dual.Event.weight B up x y)
        (∃ G', IsT B (shapeOf F) G₀ g₀ u₀ r.val.1 σ ω' G') ∧ (∀ z, F.Col z → (z ∈ J F ω σ ω' σ ↔ r.val.2.1 ≤ z ∧ z ≤ r.val.2.2)) ∧ r.cost ≤ P.unit n κ) ∧
      ∀ (E : Dual.Event) (σ' : ℤ → ℤ → ℤ) (m' : ℤ → ℤ → Steps ℤ) (κ₀ κ₁ : ℤ → ℤ), let hi := if E.up then σ' else σ
        let lw := if E.up then σ else σ'
        F.ByPatch hi lw → E.wt = none → Dual.ReadsMat m' κ (shapeOf F) σ' →
        E.Reads κ (shapeOf F) (F.patch hi lw) κ₀ (fun s => κ₁ s + 1) →
        let r := changeT B m m' V E
        (∃ G', IsT B (shapeOf F) G₀ g₀ u₀ r.val.1 σ' ω G') ∧ (∀ z, F.Col z → (z ∈ J F ω σ ω σ' ↔ r.val.2.1 ≤ z ∧ z ≤ r.val.2.2)) ∧ r.cost ≤ P.unit n κ := by
  intro P
  have hP : LiveGoodT P := liveGoodT.2
  obtain ⟨start, run⟩ := hP n κ B (shapeOf F) σ₀ ω₀ G₀ g₀ u₀ hB h1 h2
  refine ⟨start, fun V σ ω G m hV hm => ?_⟩
  obtain ⟨ask, wt, ed⟩ := run V σ ω G m hV hm
  have hG := (top_iff hfull hF hr).1 hV.top
  have sg : ∀ up : Bool, Dual.sign up ≠ 0 := by intro up; cases up <;> decide
  -- the returned interval is `J`
  have key : ∀ (ω' : ℤ → ℤ) (σ' : ℤ → ℤ → ℤ) (c : ℤ) (k : ℕ) (r : Steps (LiveT × (ℤ × ℤ))), c ≠ 0 →
      MovesT B (shapeOf F) G₀ g₀ u₀ r σ' ω' G c k →
      (∃ G', IsT B (shapeOf F) G₀ g₀ u₀ r.val.1 σ' ω' G') ∧ (∀ z, F.Col z → (z ∈ J F ω σ ω' σ' ↔ r.val.2.1 ≤ z ∧ z ≤ r.val.2.2)) ∧ r.cost ≤ k := by
    intro ω' σ' c k r hc hr'
    refine ⟨⟨_, hr'.1⟩, fun z hz => ?_, hr'.2.2⟩
    have e := (top_iff hfull hF hr).1 hr'.1.top z hz
    beta_reduce at e
    rw [mem_J hfull, ← e, ← hG z hz]
    by_cases q : r.val.2.1 ≤ z ∧ z ≤ r.val.2.2
    · rw [ite_eq_left q]; exact ⟨fun _ => q, fun _ => ⟨hz, by omega⟩⟩
    · rw [ite_eq_right q]; exact ⟨fun a => absurd rfl a.2, fun a => absurd a q⟩
  refine ⟨fun z hz => ?_, fun up x y => ?_, ?_⟩
  · obtain ⟨a, b, c, d⟩ := ask z ((shape_col hfull hF hr z).2 hz)
    have set : {s | Wins (shapeOf F) ω σ G s z} = {s | F.Best ω σ s z} := Set.ext fun s => wins_iff hG s z
    rw [set] at b c
    exact ⟨Prod.ext (a.trans (hG z hz)) (Prod.ext (b.unique (Frame.lo_least (hfull.has hz))) (c.unique (Frame.hi_greatest (hfull.has hz)))), d⟩
  · exact key _ _ _ _ _ (sg up) (wt up x y)
  · intro E σ' m' κ₀ κ₁ hi lw hp hw hm' hE
    refine key _ _ _ _ _ (sg E.up) (ed E σ' m' (F.patch hi lw) _ _ hw hm' ((rising_iff hF).2 ?_) hE ?_)
    · by_cases q : E.up
      · have := hp.crossUp; simp only [hi, q, ite_true] at this; exact this
      · have := hp.crossDn; simp only [lw, q] at this; exact this
    · by_cases q : E.up
      · have := edit_iff hp; simp only [hi, lw, q, ite_true] at this ⊢; exact this
      · have := edit_iff hp; simp only [hi, lw, q] at this ⊢; exact this

end RangeLIS.PaperText.E
