import RangeLIS.Curve.DoorEvent
import RangeLIS.Curve.DoorFix

/-!
# The small tool: the closing

**Paper:** `lem:query`, `lem:assignments`.

* `DoneIs … shut D l`: the list of terms after a life; `shut`: with the solvers of T3 for the last date.
* `last_one`: the solvers of one term; **`st_close`**: `smallCloseT` with `storeL`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (band)
open RangeLIS.BelowHalf.Piece (Keep)
open RangeLIS.BelowHalf.Store (Table tableGood)
open RangeLIS.Curve.Few (quadAt moveCost)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS : Price} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ last i : ℕ}

/-- The solvers for the points `Y`, with the depth of their search. -/
def Shuts (q : Site) (c : High σl) (Y : List Point) (κ : ℕ) (F : List Fixed) : Prop := Ends q c Y κ F ∧ List.Forall₂ (fun (l : Lay) (f : Fixed) => f.d = Nat.log 2 l.ps.size + 1) c.lays F

/-- **The terms after a life** until the date `now`. -/
structure DoneIs (κ : ℕ) (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now : ℕ) (shut : Bool) (D : Few.Quad σs σl) (l : List (Small σs σl)) : Prop where
  len : l.length = (terms q (Z s₀)).length
  each : ∀ e ∈ terms q (Z s₀), ∃ x, l[e.id]? = some x ∧ WrapIs q Z act s₀ now D e x ∧ (shut = true → ∀ h, x = .inl h → Shuts q h.c (Z now) κ h.last)

theorem StIs.done {κ now : ℕ} {D : Few.Quad σs σl} {Y : SmallSt σs σl} {l : List (Small σs σl)} (h : StIs q Z act s₀ now D Y l) : DoneIs κ q Z act s₀ now false D l :=
  let ⟨_, _, a, _, _, b⟩ := h
  ⟨a, fun e he => let ⟨x, _, x2, x3⟩ := b e he; ⟨x, x2, x3, fun h => by cases h⟩⟩

/-! ### The closing -/

/-- The price of the solvers of one term, for one point. -/
def Site.ends (PF : Price) (q : Site) : ℕ := Log.price₂.1.unit q.n 0 + 2 * lg q.n + 3 + (PF.unit q.n 0 * (8 * q.M + 1) + 2) * (q.ws.length + 1)

theorem Slight.ends (PF : Price) : Slight (Site.ends PF) :=
  (((Slight.price _).add ((Slight.const 2).mul .log)).add (.const 3)).add ((((Slight.price PF).mul (((Slight.const 8).mul .bins).add (.const 1))).add (.const 2)).mul (Slight.draws.add (.const 1)))

theorem last_one (hK : Quick K V PL PS) (hG : Given q Z act s₀ last) (hi : s₀ + i ≤ last) {e : Item} (he : e ∈ terms q (Z s₀)) {h : SmallHigh σs σl} (hw : WrapIs q Z act s₀ (s₀ + i) (quadAt K q s₀ (Z s₀) act i) e (.inl h)) :
    Shuts q h.c (Z (s₀ + i)) ((parts PL PS).PF.unit q.n 0) (lastOf h).val ∧ (lastOf h).cost ≤ q.ends (parts PL PS).PF * ((band (Z (s₀ + i)) e.term.l e.term.w).length + (band (Z s₀) e.term.l e.term.w).length + 1) := by
  obtain ⟨h1, -, h2, -, -, date, ver, hp⟩ := hw
  obtain ⟨t1, -⟩ := quad_tab hK hG hi
  have Y := hG.story.holds (Nat.le_add_right s₀ i) hi
  have Y₀ := hG.story.holds le_rfl hG.story.span
  obtain ⟨x, x1, x2⟩ := (tri_state (parts_good hK) hG i hi).cell (tree_facts hG) he
  rw [← t1, h2, Option.some_inj] at x1
  subst x1
  obtain ⟨-, ht, k, date', ver', hh⟩ := x2
  obtain ⟨p1, p2, p3, p4⟩ := pts_top hp hG.story hi
  obtain ⟨l1, l2, -⟩ := Trie.list_spec p3 []
  rw [List.append_nil, p4] at l1
  rw [p4] at l2
  have T := term_in hG he
  obtain ⟨r1, r2⟩ := retire_spec (P := parts PL PS) (parts_good hK).fixed hG.site Y Y₀ hh.lays (by rw [ht]; exact ⟨T.site, T.labels⟩)
  have e1 : (lastOf h).val = (highRetireT q h.c (band (Z (s₀ + i)) h.c.t.l h.c.t.w)).val := by simp only [lastOf, val_bind, val_pure, val_toArrayL, List.toList_toArray, p1, Option.getD_some, l1, h1, ht]
  have e2 : (lastOf h).cost = h.P.top.cost + (((ver h.P.size).listT []).cost + ((highRetireT q h.c (band (Z (s₀ + i)) h.c.t.l h.c.t.w)).cost + (q.ws.length + 1))) := by
    have len : (highRetireT q h.c (band (Z (s₀ + i)) h.c.t.l h.c.t.w)).val.length = q.ws.length := by unfold highRetireT; rw [val_traverseL, List.length_map, hh.count]
    rw [ht] at len
    simp only [lastOf, cost_bind, cost_pure, cost_toArrayL, Nat.add_zero, len, p1, Option.getD_some, l1, h1, ht]
  refine ⟨⟨by rw [e1]; exact r1, ?_⟩, ?_⟩
  · rw [e1]
    simp only [highRetireT]
    rw [val_traverseL, List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun l _ => by rw [fixed_d, Array.length_toList]
  rw [e2]
  rw [ht, hh.count] at r2
  rw [ht]
  generalize (band (Z (s₀ + i)) e.term.l e.term.w).length = m at *
  generalize (band (Z s₀) e.term.l e.term.w).length = m₀ at *
  have d := hG.site.deep_le
  have g1 : (2 * q.deep + 1) * m ≤ (2 * lg q.n + 1) * m := Nat.mul_le_mul_right _ (by omega)
  have g2 : (parts PL PS).PF.unit q.n 0 * (m + 8 * q.M * m₀ + 1) + 1 ≤ ((parts PL PS).PF.unit q.n 0 * (8 * q.M + 1) + 1) * (m + m₀ + 1) := by
    have : m + 8 * q.M * m₀ + 1 ≤ (8 * q.M + 1) * (m + m₀ + 1) := by nlinarith [Nat.zero_le (q.M * m)]
    calc _ ≤ (parts PL PS).PF.unit q.n 0 * ((8 * q.M + 1) * (m + m₀ + 1)) + 1 * (m + m₀ + 1) := Nat.add_le_add (Nat.mul_le_mul_left _ this) (by omega)
      _ = _ := by ring
  have g3 := Nat.mul_le_mul_right (q.ws.length + 1) g2
  have g4 : q.ends (parts PL PS).PF * (m + m₀ + 1) = (Log.price₂.1.unit q.n 0 + 2 * lg q.n + 3) * (m + m₀ + 1) + ((parts PL PS).PF.unit q.n 0 * (8 * q.M + 1) + 1) * (m + m₀ + 1) * (q.ws.length + 1) + (m + m₀ + 1) * (q.ws.length + 1) := by unfold Site.ends; ring
  have g6 : q.ws.length + 1 ≤ (m + m₀ + 1) * (q.ws.length + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have g5 : Log.price₂.1.unit q.n 0 + (2 * lg q.n + 1) * m + 1 ≤ (Log.price₂.1.unit q.n 0 + 2 * lg q.n + 3) * (m + m₀ + 1) := by nlinarith [Nat.zero_le (Log.price₂.1.unit q.n 0 * (m + m₀)), Nat.zero_le (lg q.n * m₀)]
  rw [g4]
  omega

/-- The price of the closing, for one point or one event. -/
def Site.closing (PF : Price) (q : Site) : ℕ := 2 * (q.ends PF * q.fan) + 4 * q.fan * (q.ends PF + q.look + 4) + 4 * q.fan + 6

theorem Slight.closing (PF : Price) : Slight (Site.closing PF) :=
  ((((Slight.const 2).mul ((Slight.ends PF).mul .fan)).add (((Slight.const 4).mul .fan).mul (((Slight.ends PF).add .look).add (.const 4)))).add ((Slight.const 4).mul .fan)).add (.const 6)

/-- **The closing.** -/
theorem st_close (hK : Quick K V PL PS) (hG : Given q Z act s₀ last) (hi : s₀ + i ≤ last) {Y : SmallSt σs σl} {l : List (Small σs σl)} (h : StIs q Z act s₀ (s₀ + i) (quadAt K q s₀ (Z s₀) act i) Y l) :
    let r := smallCloseT Y; let l' := Ind.Comp.storeL r.val.2 l
    DoneIs ((parts PL PS).PF.unit q.n 0) q Z act s₀ (s₀ + i) true (quadAt K q s₀ (Z s₀) act i) l'.val ∧ r.cost + l'.cost + 1 ≤ q.closing (parts PL PS).PF * ((Z s₀).length + evs (evAll act) s₀ (s₀ + i) + 1) := by
  obtain ⟨hs, hD, len, F, f1, f2⟩ := h
  obtain ⟨t1, t2, -⟩ := quad_tab hK hG hi
  have tf := tree_facts hG
  have look : tableGood.1.unit (terms q (Z s₀)).length 0 ≤ q.look := (far tableGood.1).2 q.n _ tf.poly
  have it := items_spec (quadAt K q s₀ (Z s₀) act i).tri.part []
  rw [t2, List.append_nil] at it
  have one : ∀ e ∈ terms q (Z s₀), ∀ h, F e.id = some (.inl h) → WrapIs q Z act s₀ (s₀ + i) (quadAt K q s₀ (Z s₀) act i) e (.inl h) := fun e he h hh => by
    obtain ⟨x, x1, -, x3⟩ := f2 e he
    rw [hh, Option.some_inj] at x1; subst x1; exact x3
  obtain ⟨g1, g2⟩ := shut_spec (A := fun e => q.ends (parts PL PS).PF * ((band (Z (s₀ + i)) e.term.l e.term.w).length + (band (Z s₀) e.term.l e.term.w).length + 1)) f1 (terms q (Z s₀)) tf.listed.small fun e he h hh => (last_one hK hG hi he (one e he h hh)).2
  obtain ⟨j1, j2, j3, j4⟩ := store_spec (shutT (terms q (Z s₀)) Y.W).val l (by
    rw [g1, List.pairwise_filterMap]
    refine tf.listed.apart.imp fun {x y} hxy u hu w hw => ?_
    obtain ⟨u', -, rfl⟩ := Option.map_eq_some_iff.1 hu
    obtain ⟨w', -, rfl⟩ := Option.map_eq_some_iff.1 hw
    exact hxy)
  have v1 : (smallCloseT Y).val.2 = (shutT (terms q (Z s₀)) Y.W).val := by simp only [smallCloseT, val_bind, val_pure, hD, t2, it.1]
  have v2 : (smallCloseT Y).cost = (itemsT (partOf q (Z s₀)) []).cost + ((shutT (terms q (Z s₀)) Y.W).cost + 0) := by simp only [smallCloseT, cost_bind, cost_pure, hD, t2, it.1]
  dsimp only
  rw [v1, v2]
  refine ⟨⟨j1.trans len, fun e he => ?_⟩, ?_⟩
  · obtain ⟨x, x1, x2, x3⟩ := f2 e he
    cases x with
    | inl h =>
      refine ⟨_, j3 (e.id, .inl ⟨h.q, h.c, h.E, h.P, h.turned, (lastOf h).val.toArray⟩) (by rw [g1]; exact List.mem_filterMap.2 ⟨e, he, by beta_reduce; rw [x1]; rfl⟩) (by rw [len]; exact (place_of hG he).1), x3, fun _ h' hh => ?_⟩
      cases hh
      exact (last_one hK hG hi he x3).1
    | inr f =>
      refine ⟨.inr f, ?_, x3, fun _ h' hh => by cases hh⟩
      rw [j2 _ fun w hw hn => ?_, x2]
      rw [g1] at hw
      obtain ⟨y, hy, hy'⟩ := List.mem_filterMap.1 hw
      obtain ⟨u', hu, rfl⟩ := Option.map_eq_some_iff.1 hy'
      have p1 := (place_of hG hy).2
      rw [show y.id = e.id from hn, (place_of hG he).2, Option.some_inj] at p1
      subst p1
      rw [x1] at hu; cases hu
  · have s1 : ((terms q (Z s₀)).map fun e => q.ends (parts PL PS).PF * ((band (Z (s₀ + i)) e.term.l e.term.w).length + (band (Z s₀) e.term.l e.term.w).length + 1)).sum ≤
        q.ends (parts PL PS).PF * (q.fan * (Z (s₀ + i)).length + q.fan * (Z s₀).length + (terms q (Z s₀)).length) := by
      rw [List.sum_map_mul_left, List.sum_map_add, List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add (tf.mass _) (tf.mass _)) _)
    have few := tf.few
    have i2 := it.2
    change _ ≤ (terms q (Z s₀)).length + _ + 1 at i2
    change (terms q (Z s₀)).length + _ ≤ _ at few
    have size := hG.story.size (Nat.le_add_right s₀ i) hi
    have e3 : (shutT (terms q (Z s₀)) Y.W).val.length ≤ (terms q (Z s₀)).length := by rw [g1]; exact List.length_filterMap_le _ _
    rw [j4]
    generalize evs (evAll act) s₀ (s₀ + i) = c at *
    generalize (Z (s₀ + i)).length = m at *
    generalize (Z s₀).length = m₀ at *
    generalize (terms q (Z s₀)).length = N at *
    have k1 : q.ends (parts PL PS).PF * (q.fan * m + q.fan * m₀ + N) + N * (tableGood.1.unit N 0 + 1) + 3 * N ≤ q.ends (parts PL PS).PF * (q.fan * (m₀ + c) + q.fan * m₀) + N * (q.ends (parts PL PS).PF + q.look + 4) := by
      have a1 : q.ends (parts PL PS).PF * (q.fan * m + q.fan * m₀ + N) = q.ends (parts PL PS).PF * (q.fan * m + q.fan * m₀) + N * q.ends (parts PL PS).PF := by ring
      have a2 : q.ends (parts PL PS).PF * (q.fan * m + q.fan * m₀) ≤ q.ends (parts PL PS).PF * (q.fan * (m₀ + c) + q.fan * m₀) := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ size) _)
      have a3 : N * (tableGood.1.unit N 0 + 1) ≤ N * (q.look + 1) := Nat.mul_le_mul_left _ (by omega)
      have a4 : N * (q.ends (parts PL PS).PF + q.look + 4) = N * q.ends (parts PL PS).PF + N * (q.look + 1) + 3 * N := by ring
      omega
    have k2 : N * (q.ends (parts PL PS).PF + q.look + 4) ≤ 4 * q.fan * (m₀ + 1) * (q.ends (parts PL PS).PF + q.look + 4) := Nat.mul_le_mul_right _ (by omega)
    have k3 : q.ends (parts PL PS).PF * (q.fan * (m₀ + c) + q.fan * m₀) + 4 * q.fan * (m₀ + 1) * (q.ends (parts PL PS).PF + q.look + 4) + 4 * q.fan * (m₀ + 1) + 6 ≤ q.closing (parts PL PS).PF * (m₀ + c + 1) := by
      have b1 : q.closing (parts PL PS).PF * (m₀ + c + 1) = q.ends (parts PL PS).PF * q.fan * (2 * (m₀ + c + 1)) + 4 * q.fan * (q.ends (parts PL PS).PF + q.look + 4) * (m₀ + c + 1) + 4 * q.fan * (m₀ + c + 1) + 6 * (m₀ + c + 1) := by unfold Site.closing; ring
      have b2 : q.ends (parts PL PS).PF * (q.fan * (m₀ + c) + q.fan * m₀) = q.ends (parts PL PS).PF * q.fan * (m₀ + c + m₀) := by ring
      have b3 : q.ends (parts PL PS).PF * q.fan * (m₀ + c + m₀) ≤ q.ends (parts PL PS).PF * q.fan * (2 * (m₀ + c + 1)) := Nat.mul_le_mul_left _ (by omega)
      have b4 : 4 * q.fan * (m₀ + 1) * (q.ends (parts PL PS).PF + q.look + 4) = 4 * q.fan * (q.ends (parts PL PS).PF + q.look + 4) * (m₀ + 1) := by ring
      have b6 : 4 * q.fan * (m₀ + 1) ≤ 4 * q.fan * (m₀ + c + 1) := Nat.mul_le_mul_left _ (by omega)
      have b5 : 4 * q.fan * (q.ends (parts PL PS).PF + q.look + 4) * (m₀ + 1) ≤ 4 * q.fan * (q.ends (parts PL PS).PF + q.look + 4) * (m₀ + c + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    omega

end RangeLIS.Curve.Little
