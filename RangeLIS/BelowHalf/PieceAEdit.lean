module

public import RangeLIS.BelowHalf.PieceALegs
public import RangeLIS.BelowHalf.PieceCEdit

/-!
# Part 7, the geometry of a small piece: the edit of one term

* `layer_edit`: one layer of a high term: the new leg index and the changed leg, for `T + m / T` units (`leg_fits`: a leg index has at most `4 m / T` parts).
* `high_edit`: a high term, all layers. With `short_edit`: **`oneEdit`**, every term that sees the point.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store
open DynLIS.CubeOuter (lg Price)
open DynLIS.CubeBlock.K3 (Cheap)

variable {σs σl : Type} {q : Spot} {K : Inner σs σl} {V : Keep σs σl} {PL PS PM : Price} {Z Z' : List Point} {z : Point} {up : Bool} {t : Term}

/-- The parts of a leg index, with the price of an edit. -/
theorem parts_le {x T m N : ℕ} (hT : 1 ≤ T) (h : x * T ≤ 4 * m) (hm : m ≤ N) : T + x ≤ 4 * (T + N / T) := by
  have a : x ≤ 4 * N / T := (Nat.le_div_iff_mul_le hT).2 (h.trans (by omega))
  have b : 4 * N / T < 4 * (N / T) + 4 := by
    rw [Nat.div_lt_iff_lt_mul hT]
    have := Nat.lt_div_mul_add (a := N) hT
    have e : (4 * (N / T) + 4) * T = 4 * (N / T * T + T) := by ring
    omega
  omega

/-- **One layer.** -/
theorem layer_edit (H : Imported K V PL PS) (hM : MaskGood PM) (hq : q.Good) (ht : q.Takes t) {κ : ℕ} (hκ : PM.unit q.n 0 ≤ κ) (h : Turns up z Z Z') (hZ : q.Holds Z) (hZ' : q.Holds Z')
    (hs : t.Sees z.2) {L : LayerSt} (hr : Rim q t L.ps) (h0 : 0 < L.ps.size ∧ L.ps.size ≤ q.n) {m N k a : ℕ} (hm : m ≤ N) (hf : (L.ps.size + 1) * (1 + 2 ^ k) * q.T ≤ 4 * m) {s : σl} (ha : a < q.T)
    (hi : V.legs q s (winOf t k) (band Z t.l t.w) L.ps.toList a) : let r := editLeg K q t z up (some L) (some s)
    ∃ s' E, r.val = some (s', E) ∧ V.legs q s' (winOf t k) (band Z' t.l t.w) L.ps.toList (a + 1) ∧ LegTick q t κ up Z Z' L.ps E ∧
      r.cost ≤ (PL.unit q.n 0 + PM.unit q.n 0 + 2) * (4 * (q.T + N / q.T)) := by
  have hz := ((top_holds (up := up) hZ hZ').inside z (edit_low h).2).2
  have hh := hq.heights
  obtain ⟨-, b2, b3, b4, b5⟩ := (H.legs q hq.scale.1).2.2 s (winOf t k) _ L.ps.toList a _ z up hi ha ((winOf_holds t k _).2 hs) ⟨by omega, by omega⟩ (grew_of h hZ hZ' hs)
  have told := told_of hr h hZ hZ' b3 b4
  obtain ⟨c1, c2⟩ := leg_edit hM hq ht hr h0.1 h0.2 hκ h hZ hZ' told
  have p := parts_le hq.scale.1 hf hm
  have w : L.ps.size + 1 ≤ (L.ps.size + 1) * (1 + 2 ^ k) := Nat.le_mul_of_pos_right _ (Nat.add_pos_left Nat.one_pos _)
  refine ⟨_, _, rfl, b2, c1, ?_⟩
  simp only [editLeg, cost_bind, cost_pure]
  rw [Array.length_toList, show (winOf t k).k = k from rfl] at b5
  have u1 : PL.unit q.n 0 * (q.T + (L.ps.size + 1) * (1 + 2 ^ k)) ≤ PL.unit q.n 0 * (4 * (q.T + N / q.T)) := Nat.mul_le_mul_left _ p
  have u2 : (PM.unit q.n 0 + 2) * (L.ps.size + 1) ≤ (PM.unit q.n 0 + 2) * (4 * (q.T + N / q.T)) := Nat.mul_le_mul_left _ (by omega)
  have e : (PL.unit q.n 0 + PM.unit q.n 0 + 2) * (4 * (q.T + N / q.T)) = PL.unit q.n 0 * (4 * (q.T + N / q.T)) + (PM.unit q.n 0 + 2) * (4 * (q.T + N / q.T)) := by ring
  omega

theorem getD_list {α β : Type} (f : α → Option β) (l : List α) (j : ℕ) : (l.map f).toArray.getD j none = (l[j]?).bind f := by
  by_cases hj : j < l.length
  · simp [Array.getD, hj]
  · simp [Array.getD, hj]

/-- **A high term.** -/
theorem high_edit (H : Imported K V PL PS) (hM : MaskGood PM) (hq : q.Good) (ht : q.Takes t) {κ : ℕ} (hκ : PM.unit q.n 0 ≤ κ) (h : Turns up z Z Z') (hZ : q.Holds Z) (hZ' : q.Holds Z')
    (hs : t.Sees z.2) {Ls : Array (Option LayerSt)} {Gs : Array (Option σl)} (hr : Rims q t (.high Ls)) (h0 : ∀ j L, Ls.getD j none = some L → 0 < L.ps.size ∧ L.ps.size ≤ q.n) {m N age : ℕ}
    (hm : m ≤ N) (hage : age < q.T) (ho : Own V q t m (band Z t.l t.w) age (.high Ls) (.high Gs)) : let r := editTerm K q t z up (.high Ls) (.high Gs)
    Own V q t m (band Z' t.l t.w) (age + 1) (.high Ls) r.val.1 ∧ TermTick q t κ up Z Z' (.high Ls) r.val.2 ∧
      r.cost ≤ (4 * (PL.unit q.n 0 + PM.unit q.n 0 + 2) + 10) * ((Ls.size + 1) * (q.T + N / q.T)) := by
  obtain ⟨o1, k, o2⟩ := ho
  have hT := hq.scale.1
  have X1 : 1 ≤ q.T + N / q.T := hT.trans (Nat.le_add_right _ _)
  have one : ∀ j L, Ls.getD j none = some L → ∃ s, Gs.getD j none = some s ∧ ∃ s' E, (editLeg K q t z up (some L) (some s)).val = some (s', E) ∧
      (∃ a ≤ age + 1, V.legs q s' (winOf t k) (band Z' t.l t.w) L.ps.toList a) ∧ LegTick q t κ up Z Z' L.ps E ∧
      (editLeg K q t z up (some L) (some s)).cost ≤ (PL.unit q.n 0 + PM.unit q.n 0 + 2) * (4 * (q.T + N / q.T)) := fun j L hL => by
    obtain ⟨f, s, hs', a, ha, hi⟩ := o2 j L hL
    obtain ⟨s', E, e1, e2, e3, e4⟩ := layer_edit H hM hq ht hκ h hZ hZ' hs (hr Ls rfl j L hL) (h0 j L hL) hm f (lt_of_le_of_lt ha hage) hi
    exact ⟨s, hs', s', E, e1, ⟨a + 1, by omega, e2⟩, e3, e4⟩
  have cst : ∀ j, (editLeg K q t z up (Ls.getD j none) (Gs.getD j none)).cost ≤ (PL.unit q.n 0 + PM.unit q.n 0 + 2) * (4 * (q.T + N / q.T)) := fun j => by
    cases hL : Ls.getD j none with
    | none =>
      have : 1 ≤ (PL.unit q.n 0 + PM.unit q.n 0 + 2) * (4 * (q.T + N / q.T)) := Nat.mul_pos (by omega) (by omega)
      cases Gs.getD j none <;> simpa [editLeg] using this
    | some L => obtain ⟨s, e, -, -, -, -, -, c⟩ := one j L hL; rw [e]; exact c
  have ec := eachFrom_cost (fun j => editLeg K q t z up (Ls.getD j none) (Gs.getD j none)) Ls.size 0 fun i _ _ => cst i
  have at' : ∀ j L, Ls.getD j none = some L → ((List.range' 0 Ls.size).map fun i => (editLeg K q t z up (Ls.getD i none) (Gs.getD i none)).val)[j]? =
      some (editLeg K q t z up (Ls.getD j none) (Gs.getD j none)).val := fun j L hL => by
    have hj : j < Ls.size := (Array.getElem?_eq_some_iff.1 (getD_some hL)).1
    simp [hj]
  simp only [editTerm, val_bind, val_pure, val_mapL, val_toArrayL, cost_bind, cost_pure, cost_mapL, cost_toArrayL, eachFrom_val, List.length_map, List.length_range'] at ec ⊢
  refine ⟨⟨by simp, k, fun j L hL => ?_⟩, ⟨⟨_, step_of ht h hZ hZ'⟩, fun j L hL => ?_⟩, ?_⟩
  · obtain ⟨s, hs', s', E, e1, e2, -⟩ := one j L hL
    refine ⟨(o2 j L hL).1, s', ?_, e2⟩
    rw [getD_list, at' j L hL, hL, hs', e1]; rfl
  · obtain ⟨s, hs', s', E, e1, -, e3, -⟩ := one j L hL
    refine ⟨E, ?_, e3⟩
    rw [getD_list, at' j L hL, hL, hs', e1]; rfl
  · generalize PL.unit q.n 0 + PM.unit q.n 0 + 2 = u at *
    generalize q.T + N / q.T = X at *
    generalize Ls.size = d at *
    have e1 : d * (u * (4 * X) + 1) + 1 = 4 * (u * (d * X)) + d + 1 := by ring
    have e2 : (4 * u + 10) * ((d + 1) * X) = 4 * (u * (d * X)) + 4 * (u * X) + 10 * (d * X) + 10 * X := by ring
    have e3 : d ≤ d * X := Nat.le_mul_of_pos_right _ X1
    omega

/-- **Every term that sees the point.** -/
def oneEdit (PL PS : Price) : {P : Price // ∀ {σs σl : Type} (K : Inner σs σl) (V : Keep σs σl), Imported K V PL PS → OneEdit K V P} := by
  obtain ⟨PM, hM⟩ := maskGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => PM.unit n κ + (4 * (PL.unit n 0 + PM.unit n 0 + 2) + 10) + (PS.unit n 0 + 1 + PM.unit n 0) * (PS.unit n 0 + 1) := by cheap
  refine ⟨P, fun K V H A κ₀ κ e B G Z Z' z up age hA hκ st _ fx hZ hZ' ht hs hage ho => ?_⟩
  have p := hP A.q.n 0
  beta_reduce at p
  have hq := hA.spot
  have hT := hq.scale.1
  have hm : e.pts.length ≤ A.Z₀.length := by rw [st.pts]; exact List.length_filter_le _ _
  have rims := rims_of hA.holds st fx
  obtain ⟨B, G₀⟩ := B
  have X1 : A.q.T ≤ A.q.T + A.Z₀.length / A.q.T := Nat.le_add_right _ _
  have d1 : A.q.ws.length + 1 ≤ (A.q.ws.length + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  match B, G with
  | .short T, .short s =>
    obtain ⟨a1, a2, a3⟩ := short_edit (κ := κ) H hM hq st.takes (by omega) ht hZ hZ' hs hage ho
    refine ⟨a1, a2, a3.trans ?_⟩
    calc _ ≤ (PS.unit A.q.n 0 + 1 + PM.unit A.q.n 0) * ((PS.unit A.q.n 0 + 1) * A.q.T) := Nat.mul_le_mul_left _ (by rw [Nat.add_mul]; omega)
      _ = (PS.unit A.q.n 0 + 1 + PM.unit A.q.n 0) * (PS.unit A.q.n 0 + 1) * A.q.T := by ring
      _ ≤ _ := Nat.mul_le_mul ((show _ ≤ P.unit A.q.n 0 by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))) X1
  | .high Ls, .high Gs =>
    have sz : Ls.size = A.q.ws.length := by
      have so : Sorted e.pts := by rw [st.pts]; exact sorted_band hA.holds.sorted _ _
      have := fx.1
      rw [this, Setup.layers, (layersS_spec (B := A.q.B) so A.q.ws).2, List.length_map]
    obtain ⟨a1, a2, a3⟩ := high_edit (κ := κ) H hM hq st.takes (by omega) ht hZ hZ' hs rims (fun j L hL => by have := fx.2 j; simp only [hL] at this; exact this.2.size) hm hage ho
    refine ⟨a1, a2, a3.trans ?_⟩
    rw [sz, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) d1)
  | .short _, .high _ => exact ho.elim
  | .high _, .short _ => exact ho.elim

end RangeLIS.BelowHalf.Piece
