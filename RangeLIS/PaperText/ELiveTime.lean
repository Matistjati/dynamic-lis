import RangeLIS.PaperText.ELive
import RangeLIS.PaperText.EStart
import RangeLIS.BelowHalf.LiveFinal

/-!
# `E*.lean`, part 14: `lem:live`, the time: translation to the counted structure `RangeLIS.BelowHalf.Dual` of the library

The library has rows `lo ≤ z < hi` and arguments `adm lo ≤ x < stop` (`Meet.Shape`), half-open and without a doubled grid. `shapeOf F` is the same shape for a frame of the text. Every word of the
library contract `Dual.LiveGood` is one of the text: `Rising` is `eq:crossing`, `Top` says that `G` is `g`, `Wins` is "best row", `Sits` is `z ∈ I(s)`, `Edit` with the patch is "the scores change by a
patch", `MaskEnds` are the functions of `lem:ends` with `β = c₁ + 1`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

open RangeLIS.BelowHalf (Dual.LiveGood)
open RangeLIS.BelowHalf.Meet (Shape Rising Top Wins Sits Edit MaskEnds)

/-- the frame of the text as a shape of the library -/
def shapeOf (F : Frame) : Shape := ⟨F.r₀, F.r₁ + 1, F.c₁ + 1, fun s => max (F.a s) F.c₀⟩

variable {F : Frame} {ω : ℤ → ℤ} {σ : ℤ → ℤ → ℤ} {G : ℤ → ℤ} {s z : ℤ}

theorem shape_row (s : ℤ) : (shapeOf F).Row s ↔ F.Row s := by unfold Shape.Row shapeOf Frame.Row; dsimp only; omega

theorem shape_feas (s z : ℤ) : (shapeOf F).Feas s z ↔ F.Feas s z := by unfold Shape.Feas Shape.Row shapeOf Frame.Feas Frame.Row Frame.Col; dsimp only; omega

theorem shape_col (hfull : F.Full) (hF : F.Mono) (hr : F.r₀ ≤ F.r₁) (z : ℤ) : (shapeOf F).Col z ↔ F.Col z := by
  unfold Shape.Col shapeOf Frame.Col
  constructor
  · intro h; simp only at h; omega
  · intro h
    obtain ⟨s, hs⟩ := hfull.2 F.c₀ ⟨le_rfl, h.1.trans h.2⟩
    have := hF F.r₀ s ⟨le_rfl, hr⟩ hs.1 hs.1.1
    have := hs.2.2
    simp only; omega

theorem shape_good (hfull : F.Full) (hF : F.Mono) : (shapeOf F).Good := by
  refine ⟨fun s t hs ht l => ?_, fun s hs => ?_⟩
  · have := hF s t ((shape_row s).1 hs) ((shape_row t).1 ht) l
    unfold shapeOf; simp only; omega
  · obtain ⟨z, hz⟩ := hfull.1 s ((shape_row s).1 hs)
    have := hz.2.1; have := hz.2.2
    unfold Frame.Col at *
    unfold shapeOf; simp only; omega

theorem rising_iff (hF : F.Mono) : Rising (shapeOf F) σ ↔ F.Crossing σ := by
  constructor
  · intro h i i' j j' hi hj h1 h2
    have fi : F.Feas i j := h2.down hF h1.1 hi.le
    refine ⟨fi, h2.later hj.le h1.2.1, h i i' j j' ((shape_row i).2 h1.1) hi.le ((shape_feas i' j).2 h2) hj.le ?_⟩
    have := h1.2.1.2
    unfold shapeOf; simp only; omega
  · intro h s t j k hs hst ht hjk hk
    have ht := (shape_feas t j).1 ht
    have hs := (shape_row s).1 hs
    have fs : F.Feas s j := ht.down hF hs hst
    have ck : F.Col k := ⟨ht.2.1.1.trans hjk, by unfold shapeOf at hk; simp only at hk; omega⟩
    have := h.drop hst hjk fs ht ck
    omega

theorem top_iff (hfull : F.Full) (hF : F.Mono) (hr : F.r₀ ≤ F.r₁) : Top (shapeOf F) ω σ G ↔ ∀ z, F.Col z → G z = F.g ω σ z := by
  constructor
  · intro h z hz
    obtain ⟨s, hs, e⟩ := h.hit z ((shape_col hfull hF hr z).2 hz)
    have b : F.Best ω σ s z := ⟨(shape_feas s z).1 hs, fun r hr => (h.le r z ((shape_feas r z).2 hr)).trans e.ge⟩
    rw [b.g_eq, e]
  · intro h
    refine ⟨fun s z hs => ?_, fun z hz => ?_⟩
    · have hs := (shape_feas s z).1 hs
      rw [h z hs.2.1]; exact Frame.le_g hs
    · have hz := (shape_col hfull hF hr z).1 hz
      obtain ⟨s, hs⟩ := Frame.exists_best (hfull.has hz) ω σ
      exact ⟨s, (shape_feas s z).2 hs.1, by rw [h z hz, hs.g_eq]⟩

theorem wins_iff (hG : ∀ z, F.Col z → G z = F.g ω σ z) (s z : ℤ) : Wins (shapeOf F) ω σ G s z ↔ F.Best ω σ s z := by
  rw [Wins, shape_feas, Frame.best_iff]
  exact and_congr_right fun hf => by rw [hG z hf.2.1]

theorem sits_iff (hfull : F.Full) (hG : ∀ z, F.Col z → G z = F.g ω σ z) (s z : ℤ) : Sits (shapeOf F) σ G s z ↔ z ∈ I F ω σ s := by
  rw [Sits, shape_feas]
  constructor
  · rintro ⟨hf, h⟩
    refine (mem_I_iff hfull).2 ⟨hf, ?_⟩
    obtain ⟨y, hy, e⟩ := (h_least (ω := ω) (σ := σ) hfull hf.1).1
    have := h y ((shape_feas s y).2 hy)
    rw [hG z hf.2.1, hG y hy.2.1] at this
    rw [e]; exact this
  · intro m
    refine ⟨m.1, fun y hy => ?_⟩
    have hy := (shape_feas s y).1 hy
    have := h_le (ω := ω) (σ := σ) hfull hy
    rw [← m.2] at this
    rw [hG z m.1.2.1, hG y hy.2.1]; exact this

theorem edit_iff {up dn : ℤ → ℤ → ℤ} (hp : F.ByPatch up dn) : Edit (shapeOf F) dn up (F.patch up dn) := by
  classical
  refine ⟨fun s z h => (shape_feas s z).2 h.1, fun s t j k z x h1 h2 a b c d => hp.mask s j t k h1 h2 (a.trans b) (c.trans d) z x a b c d, fun s z h => ?_, fun s z h n => ?_⟩
  · rw [hp.up_eq h.1, ite_eq_left h]
  · rw [hp.up_eq ((shape_feas s z).1 h), ite_eq_right n, add_zero]

/-- the ends of the library, with the second one exclusive, are exactly the functions with the properties of `lem:ends` -/
theorem ends_iff {up dn : ℤ → ℤ → ℤ} {κ₀ κ₁ : ℤ → ℤ} : MaskEnds (shapeOf F) (F.patch up dn) κ₀ (fun s => κ₁ s + 1) ↔ RowEnds F up dn κ₀ κ₁ := by
  constructor
  · intro h
    have m : ∀ s, F.Row s → ∀ z, F.patch up dn s z ↔ κ₀ s ≤ z ∧ z ≤ κ₁ s := fun s hs z => (h.mem s ((shape_row s).2 hs) z).trans (by omega)
    refine ⟨m, fun s hs => ⟨fun e => ?_, fun e z q => ?_⟩, fun s t r r' l => ⟨h.low s t ((shape_row s).2 r) ((shape_row t).2 r') l, ?_⟩⟩
    · have a := h.le s ((shape_row s).2 hs)
      by_contra c
      exact e (κ₀ s) ((m s hs _).2 ⟨le_rfl, by omega⟩)
    · have := (m s hs z).1 q
      omega
    · have := h.high s t ((shape_row s).2 r) ((shape_row t).2 r') l
      beta_reduce at this; omega
  · intro h
    refine ⟨fun s hs z => (h.iff ((shape_row s).1 hs) z).trans (by omega), fun s hs => by have := h.pred ((shape_row s).1 hs); omega,
      fun s t r r' l => (h.anti s t ((shape_row s).1 r) ((shape_row t).1 r') l).1, fun s t r r' l => ?_⟩
    have := (h.anti s t ((shape_row s).1 r) ((shape_row t).1 r') l).2
    omega

/-- **`lem:live`**, time part. From the library theorem `Dual.liveGood` with its fixed price `P`; one operation costs `P.unit n κ = c · lg n ^ e · (κ + 1)` steps, if one call of a
reader (single scores, initial best rows, ends of the patch) costs `κ`. In the words of the text: "in which each of the following takes `Õ(1)` time: to start it; to find `g(z)` and the least and
the greatest best row at a column `z`; to carry out a change, and to return the interval `J` of the columns at which `g` changes. A change makes a new version. Every old version can be read and changed
again": `V` is a version for the weights `ω` and the scores `σ`, and it is an input that stays as it is.
Difference to the text: the program reads the initial `g`, slack and witness by the functions of `B` (`Base.Good`); that these are found from the best rows in intervals is `lem_live_start` and, counted, `lem_live_base` (`ELiveBase.lean`), which gives such a `B` from the selector of `lem_shared` for every input, also for one that begins at a later row (then `F` is its frame `rowsFrom`).
The patch is given by the readers `E`, right in the sense `Event.Reads`. The ends of its rows are `κ₀`, `κ₁`: **any** functions with the properties of `lem:ends` (that is what `Event.Reads` asks for, by
`ends_iff`), so also the clipped ones for a patch that is restricted to the frame `F`, "and we use nothing else". Likewise for the columns. -/
theorem _root_.RangeLIS.PaperText.lem_live (hF : F.Mono) (hfull : F.Full) (hr : F.r₀ ≤ F.r₁) {n κ : ℕ} {B : RangeLIS.BelowHalf.Dual.Base}
    {σ₀ : ℤ → ℤ → ℤ} {ω₀ G₀ g₀ u₀ : ℤ → ℤ} (hB : B.Good κ (shapeOf F) σ₀ ω₀ G₀ g₀ u₀) (h1 : B.hi - B.lo ≤ n) (h2 : B.x1 - B.x0 ≤ n) :
    let P : DynLIS.CubeOuter.Price := RangeLIS.BelowHalf.Dual.liveGood.1
    (RangeLIS.BelowHalf.Dual.Is B (shapeOf F) ω₀ G₀ g₀ u₀ (RangeLIS.BelowHalf.Dual.start B).val σ₀ ω₀ G₀ ∧ (RangeLIS.BelowHalf.Dual.start B).cost ≤ P.unit n 0) ∧
    ∀ (V : RangeLIS.BelowHalf.Dual.Roots) (σ : ℤ → ℤ → ℤ) (ω G : ℤ → ℤ) (m : ℤ → ℤ → Steps ℤ), RangeLIS.BelowHalf.Dual.Is B (shapeOf F) ω₀ G₀ g₀ u₀ V σ ω G →
      RangeLIS.BelowHalf.Dual.ReadsMat m κ (shapeOf F) σ →
      (∀ z, F.Col z → let r := RangeLIS.BelowHalf.Dual.ask B m V z
        r.val = (F.g ω σ z, F.lo ω σ z, F.hi ω σ z) ∧ r.cost ≤ P.unit n κ) ∧
      (∀ (up : Bool) (x y : ℤ), let τ : ℤ := RangeLIS.BelowHalf.Dual.sign up
        let ω' : ℤ → ℤ := fun s => if x ≤ s ∧ s ≤ y then ω s + τ else ω s
        let r := RangeLIS.BelowHalf.Dual.edit B m m V (RangeLIS.BelowHalf.Dual.Event.weight B up x y)
        (∃ G', RangeLIS.BelowHalf.Dual.Is B (shapeOf F) ω₀ G₀ g₀ u₀ r.val.1 σ ω' G') ∧ (∀ z, F.Col z → (z ∈ J F ω σ ω' σ ↔ r.val.2.1 ≤ z ∧ z ≤ r.val.2.2)) ∧ r.cost ≤ P.unit n κ) ∧
      ∀ (E : RangeLIS.BelowHalf.Dual.Event) (σ' : ℤ → ℤ → ℤ) (m' : ℤ → ℤ → Steps ℤ) (κ₀ κ₁ : ℤ → ℤ), let hi := if E.up then σ' else σ
        let lw := if E.up then σ else σ'
        F.ByPatch hi lw → E.wt = none → RangeLIS.BelowHalf.Dual.ReadsMat m' κ (shapeOf F) σ' →
        E.Reads κ (shapeOf F) (F.patch hi lw) κ₀ (fun s => κ₁ s + 1) →
        let r := RangeLIS.BelowHalf.Dual.edit B m m' V E
        (∃ G', RangeLIS.BelowHalf.Dual.Is B (shapeOf F) ω₀ G₀ g₀ u₀ r.val.1 σ' ω G') ∧ (∀ z, F.Col z → (z ∈ J F ω σ ω σ' ↔ r.val.2.1 ≤ z ∧ z ≤ r.val.2.2)) ∧ r.cost ≤ P.unit n κ := by
  intro P
  have hP : Dual.LiveGood P := RangeLIS.BelowHalf.Dual.liveGood.2
  obtain ⟨start, run⟩ := hP n κ B (shapeOf F) σ₀ ω₀ G₀ g₀ u₀ hB h1 h2
  refine ⟨start, fun V σ ω G m hV hm => ?_⟩
  obtain ⟨ask, wt, ed⟩ := run V σ ω G m hV hm
  have hG := (top_iff hfull hF hr).1 hV.top
  have sg : ∀ up : Bool, RangeLIS.BelowHalf.Dual.sign up ≠ 0 := by intro up; cases up <;> decide
  -- the returned interval is `J`
  have key : ∀ (ω' : ℤ → ℤ) (σ' : ℤ → ℤ → ℤ) (c : ℤ) (k : ℕ) (r : Steps (RangeLIS.BelowHalf.Dual.Roots × (ℤ × ℤ))), c ≠ 0 →
      RangeLIS.BelowHalf.Dual.Moves B (shapeOf F) ω₀ G₀ g₀ u₀ r σ' ω' G c k →
      (∃ G', RangeLIS.BelowHalf.Dual.Is B (shapeOf F) ω₀ G₀ g₀ u₀ r.val.1 σ' ω' G') ∧ (∀ z, F.Col z → (z ∈ J F ω σ ω' σ' ↔ r.val.2.1 ≤ z ∧ z ≤ r.val.2.2)) ∧ r.cost ≤ k := by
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

end E
end RangeLIS.PaperText
