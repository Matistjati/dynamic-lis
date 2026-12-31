import RangeLIS.Curve.DoorLife
import RangeLIS.Curve.CLoops

/-!
# The small tool through a life

**Paper:** `lem:query`, `lem:assignments`.

* `Acts`: the story has the events of the place, one after the other.
* `life_open`: the birth and the events; the selectors are paid by `Right.add` and `Right.move` (E2, E3).
* **`life_is`**: `SmallTool.at` for `smallTool K` is `DoneIs` for `quadAt`, with its cost; the closing alone costs `≲ 1 + m + Q_s`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf.Piece (Keep)
open RangeLIS.Curve.Few (quadAt moveCost Right)
open RangeLIS.PaperText.Below (Ev)
open Ind.Comp (lifeL lifeL_event lifeL_close lifeT_eq storeL)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS R : Price} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ last i : ℕ} {W : Ind.Truth} {J : Ind.Place}

/-- At most one event of the place between two dates. -/
theorem own_one (W : Ind.Truth) (J : Ind.Place) (s : ℕ) : J.own W s (s + 1) = [] ∨ ∃ e, J.own W s (s + 1) = [e] := by
  have len : (PaperText.Below.evsAt W.X W.n W.es J.g s (s + 1)).length ≤ 1 := by
    unfold PaperText.Below.evsAt; split_ifs <;> simp only [List.length_map, List.length_drop, List.length_take] <;> omega
  have len' : (J.own W s (s + 1)).length ≤ 1 := (List.length_filter_le _ _).trans len
  match h : J.own W s (s + 1), len' with
  | [], _ => exact .inl rfl
  | [e], _ => exact .inr ⟨e, rfl⟩
  | _ :: _ :: _, len => simp only [List.length_cons] at len; omega

/-- **The story has the events of the place.** -/
def Acts (W : Ind.Truth) (J : Ind.Place) (act : ℕ → Act) (s₀ last : ℕ) : Prop := ∀ t, s₀ ≤ t → t < last → act t = actOn W J t

/-- The clock of the place is that of the story. -/
theorem Acts.clock (h : Acts W J act s₀ last) : ∀ i, s₀ + i ≤ last → evs (evAll act) s₀ (s₀ + i) = (J.own W s₀ (s₀ + i)).length
  | 0, _ => by
    have : (W.es.take s₀).drop s₀ = [] := List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
    rw [Nat.add_zero, evs_self]; unfold Ind.Place.own PaperText.Below.evsAt; split_ifs <;> simp [this]
  | i + 1, hi => by
    rw [← Nat.add_assoc, evs_succ _ (Nat.le_add_right _ _), h.clock i (by omega), Ind.Place.own_split (Nat.le_add_right s₀ i) (Nat.le_succ _), List.length_append]
    congr 1
    unfold evAll
    rw [h _ (Nat.le_add_right _ _) (by omega)]
    unfold actOn
    rcases own_one W J (s₀ + i) with e | ⟨e, e'⟩
    · rw [Nat.succ_eq_add_one, e]; rfl
    · rw [Nat.succ_eq_add_one, e']; rfl

/-- The birth, one event, and the closing, as `SmallTool.at` runs them. -/
abbrev lifeB (K : Kit σs σl) (p : Ind.Plot) : Steps (SmallSt σs σl × List (Small σs σl)) := do let r ← smallBuildT K p; return (r.1, r.2.map Prod.snd)
abbrev lifeF (K : Kit σs σl) (D : ℕ) (e : Ev) (x : SmallSt σs σl × List (Small σs σl)) : Steps (SmallSt σs σl × List (Small σs σl)) := do
  let r ← smallEventT K D e x.1; let l ← storeL r.2 x.2; return (r.1, l)
abbrev lifeC (_ : ℕ) (x : SmallSt σs σl × List (Small σs σl)) : Steps (SmallSt σs σl × List (Small σs σl)) := do let r ← smallCloseT x.1; let l ← storeL r.2 x.2; return (r.1, l)

theorem at_eq (K : Kit σs σl) (W : Ind.Truth) (I : Ind.Place) (p : Ind.Plot) (v : ℕ) (shut : Bool) : (smallTool K).at W I p v shut = lifeL (lifeB K p) (lifeF K) lifeC ((I.sub p.dom p.D).dated W p.D v) (if shut then some v else none) :=
  lifeT_eq (lifeB K p) (lifeF K) lifeC W I p.dom p.D v shut

/-- The price of the birth for one point, and of an event for one unit of `S`; `u`: the price of the selectors. -/
def Site.bear (PL PS : Price) (q : Site) (u : ℕ) : ℕ := (parts PL PS).birth triangleGood.1 q + u + (4 * q.fan + 4 * q.fan * q.wrap + q.pen * q.fan + 2 * q.wrap)
def Site.move (PL PS : Price) (q : Site) (u : ℕ) : ℕ := (parts PL PS).step q + q.fan * (2 * q.wrap + 4) + 6 + u

theorem life_open (hK : Quick K V PL PS) (hG : Given q Z act s₀ last) (hA : Acts W J act s₀ last) {p : Ind.Plot} (hq : siteAt p = q) (hZ : Z s₀ = p.pts) (hD : p.D = s₀) :
    ∀ i, s₀ + i ≤ last → let x := lifeL (lifeB K p) (lifeF K) lifeC (J.dated W s₀ (s₀ + i)) none
      StIs q Z act s₀ (s₀ + i) (quadAt K q s₀ (Z s₀) act i) x.val.1 x.val.2 ∧
        x.cost ≤ (Few.quadBuildT K q s₀ (Z s₀)).cost + (4 * q.fan + 4 * q.fan * q.wrap + q.pen * q.fan + 2 * q.wrap) * ((Z s₀).length + 1) + 1 +
          ((parts PL PS).step q + q.fan * (2 * q.wrap + 4) + 6) * q.S * evs (evAll act) s₀ (s₀ + i) + ∑ m ∈ Finset.range i, moveCost K q s₀ (Z s₀) act m
  | 0, _ => by
    obtain ⟨a, -, b⟩ := st_start hK hG hq hZ hD
    have e : J.dated W s₀ (s₀ + 0) = [] := dated_self s₀
    dsimp only
    rw [e]
    refine ⟨by simpa only [lifeL, lifeB, Ind.Comp.runT, val_bind, val_pure, Nat.add_zero] using a, ?_⟩
    simp only [lifeL, lifeB, Ind.Comp.runT, cost_bind, cost_pure, cost_tick, val_bind, val_pure, Nat.add_zero, evs_self, Nat.mul_zero, Finset.range_zero, Finset.sum_empty]
    omega
  | i + 1, hi => by
    obtain ⟨a, b⟩ := life_open hK hG hA hq hZ hD i (by omega)
    have S1 : 1 ≤ q.S := hG.site.spot.scale.1
    have h := hA (s₀ + i) (Nat.le_add_right _ _) (by omega)
    dsimp only
    rw [← Nat.add_assoc, dated_succ (Nat.le_add_right s₀ i), Finset.sum_range_succ, evs_succ _ (Nat.le_add_right _ _)]
    rcases own_one W J (s₀ + i) with e | ⟨v, e⟩
    · have h0 : act (s₀ + i) = none := by rw [h]; unfold actOn; rw [e]; rfl
      rw [e, List.map_nil, List.append_nil]
      have q1 : quadAt K q s₀ (Z s₀) act (i + 1) = quadAt K q s₀ (Z s₀) act i := by simp only [quadAt, h0]
      have m1 : moveCost K q s₀ (Z s₀) act i = 0 := by simp only [moveCost, h0]
      have c1 : evAll act (s₀ + i) = 0 := by simp [evAll, h0]
      rw [q1, m1, c1]
      exact ⟨a.rest h0, b⟩
    · have h1 : act (s₀ + i) = some (v.ins, v.c) := by rw [h]; unfold actOn; rw [e]; rfl
      have c1 : evAll act (s₀ + i) = 1 := by simp [evAll, h1]
      rw [e, List.map_singleton, c1]
      obtain ⟨l1, l2⟩ := lifeL_event (birth := lifeB K p) (f := lifeF K) (close := lifeC) (J.dated W s₀ (s₀ + i)) (s₀ + i + 1, v)
      obtain ⟨s1, s2⟩ := st_event hK hG (by omega) h1 a (v := v) ⟨rfl, rfl⟩
      rw [l1, l2]
      refine ⟨by simpa only [lifeF, val_bind, val_pure] using s1, ?_⟩
      simp only [lifeF, cost_bind, cost_pure]
      have k : ((parts PL PS).step q + q.fan * (2 * q.wrap + 4) + 6) * q.S * (evs (evAll act) s₀ (s₀ + i) + 1) = ((parts PL PS).step q + q.fan * (2 * q.wrap + 4) + 6) * q.S * evs (evAll act) s₀ (s₀ + i) +
          ((parts PL PS).step q + q.fan * (2 * q.wrap + 4) + 5) * q.S + q.S := by ring
      rw [k]
      omega

/-- What the birth and the events have cost together. -/
theorem life_price (hK : Quick K V PL PS) (hR : Right K R 3) (hG : Given q Z act s₀ last) (hi : s₀ + i ≤ last) {x c : ℕ} (hc : evs (evAll act) s₀ (s₀ + i) = c)
    (h : x ≤ (Few.quadBuildT K q s₀ (Z s₀)).cost + (4 * q.fan + 4 * q.fan * q.wrap + q.pen * q.fan + 2 * q.wrap) * ((Z s₀).length + 1) + 1 + ((parts PL PS).step q + q.fan * (2 * q.wrap + 4) + 6) * q.S * c + ∑ m ∈ Finset.range i, moveCost K q s₀ (Z s₀) act m) :
    x ≤ (q.bear PL PS (q.unit R 3) + 1) * ((Z s₀).length + 1) + q.move PL PS (q.unit R 3) * q.S * c := by
  have m := hR.move q Z act s₀ last hG i hi
  have ad := hR.add q Z act s₀ last hG
  have tb := (tri_build (parts_good hK) triangleGood.2 hG).2
  have qb : (Few.quadBuildT K q s₀ (Z s₀)).cost = (triBuildT K q s₀ (Z s₀)).cost + (Few.addT K q s₀ (triBuildT K q s₀ (Z s₀)).val).cost := by simp only [Few.quadBuildT, cost_bind, cost_pure, Nat.add_zero]
  rw [hc] at m
  generalize (triBuildT K q s₀ (Z s₀)).cost = y1 at *
  generalize (Few.addT K q s₀ (triBuildT K q s₀ (Z s₀)).val).cost = y2 at *
  generalize (Few.quadBuildT K q s₀ (Z s₀)).cost = y3 at *
  generalize ∑ m ∈ Finset.range i, moveCost K q s₀ (Z s₀) act m = y4 at *
  have e1 : (q.bear PL PS (q.unit R 3) + 1) * ((Z s₀).length + 1) = (parts PL PS).birth triangleGood.1 q * ((Z s₀).length + 1) + q.unit R 3 * ((Z s₀).length + 1) +
      (4 * q.fan + 4 * q.fan * q.wrap + q.pen * q.fan + 2 * q.wrap) * ((Z s₀).length + 1) + ((Z s₀).length + 1) := by unfold Site.bear; ring
  have e2 : q.move PL PS (q.unit R 3) * q.S * c = ((parts PL PS).step q + q.fan * (2 * q.wrap + 4) + 6) * q.S * c + q.unit R 3 * q.S * c := by unfold Site.move; ring
  rw [e1, e2]
  omega

/-- The closing after the events. -/
theorem life_shut (hK : Quick K V PL PS) (hG : Given q Z act s₀ last) (hi : s₀ + i ≤ last) {p : Ind.Plot} {L : List (ℕ × Ev)} (v : ℕ)
    (h : StIs q Z act s₀ (s₀ + i) (quadAt K q s₀ (Z s₀) act i) (lifeL (lifeB K p) (lifeF K) lifeC L none).val.1 (lifeL (lifeB K p) (lifeF K) lifeC L none).val.2) :
    DoneIs ((parts PL PS).PF.unit q.n 0) q Z act s₀ (s₀ + i) true (quadAt K q s₀ (Z s₀) act i) (lifeL (lifeB K p) (lifeF K) lifeC L (some v)).val.2 ∧
      (lifeL (lifeB K p) (lifeF K) lifeC L (some v)).cost ≤ (lifeL (lifeB K p) (lifeF K) lifeC L none).cost + q.closing (parts PL PS).PF * ((Z s₀).length + evs (evAll act) s₀ (s₀ + i) + 1) := by
  obtain ⟨l1, l2⟩ := lifeL_close (birth := lifeB K p) (f := lifeF K) (close := lifeC) L v
  obtain ⟨s1, s2⟩ := st_close hK hG hi h
  rw [l1, l2]
  generalize (lifeL (lifeB K p) (lifeF K) lifeC L none).val = y at *
  refine ⟨s1, Nat.add_le_add_left ?_ _⟩
  have : (lifeC v y).cost = (smallCloseT y.1).cost + ((storeL (smallCloseT y.1).val.2 y.2).cost + 0) := rfl
  rw [this]
  omega

/-- What a life costs: `m` points, `c` events. -/
def lifeCost (PL PS R : Price) (q : Site) (m c : ℕ) : ℕ := (q.bear PL PS (q.unit R 3) + 1) * (m + 1) + q.move PL PS (q.unit R 3) * q.S * c

/-- **`SmallTool.at`** at the date `s₀ + i`: the terms are those of `quadAt`, and what the life has cost. -/
theorem life_is (hK : Quick K V PL PS) (hR : Right K R 3) {I : Ind.Place} {p : Ind.Plot} (hG : Given q Z act p.D last) (hA : Acts W (I.sub p.dom p.D) act p.D last) (hq : siteAt p = q) (hZ : Z p.D = p.pts) (hi : p.D + i ≤ last) :
    let c := ((I.sub p.dom p.D).own W p.D (p.D + i)).length; let κ := (parts PL PS).PF.unit q.n 0; let D := quadAt K q p.D (Z p.D) act i
    (DoneIs κ q Z act p.D (p.D + i) false D ((smallTool K).at W I p (p.D + i) false).val.2 ∧ ((smallTool K).at W I p (p.D + i) false).cost ≤ lifeCost PL PS R q (Z p.D).length c) ∧
    DoneIs κ q Z act p.D (p.D + i) true D ((smallTool K).at W I p (p.D + i) true).val.2 ∧ ((smallTool K).at W I p (p.D + i) true).cost ≤ ((smallTool K).at W I p (p.D + i) false).cost + q.closing (parts PL PS).PF * ((Z p.D).length + c + 1) := by
  obtain ⟨a, b⟩ := life_open hK hG hA hq hZ rfl i hi
  have ck := hA.clock i hi
  have base := life_price hK hR hG hi ck (ck ▸ b)
  obtain ⟨s1, s2⟩ := life_shut hK hG hi (p.D + i) a
  rw [ck] at s2
  have e1 : (smallTool K).at W I p (p.D + i) false = lifeL (lifeB K p) (lifeF K) lifeC ((I.sub p.dom p.D).dated W p.D (p.D + i)) none := at_eq K W I p _ false
  have e2 : (smallTool K).at W I p (p.D + i) true = lifeL (lifeB K p) (lifeF K) lifeC ((I.sub p.dom p.D).dated W p.D (p.D + i)) (some (p.D + i)) := at_eq K W I p _ true
  dsimp only
  rw [e1, e2]
  exact ⟨⟨a.done, base⟩, s1, s2⟩

end RangeLIS.Curve.Little
