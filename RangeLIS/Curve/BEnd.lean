import RangeLIS.Curve.BSpread

/-!
# B4, the retirement of a small triangle

**Paper:** `lem:small`, `lem:small-lists`.

**`tri_end`**: "At retirement an additional T3 selector and T1 index cost `≲ 1+m+Q_s`, by (11)."
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (Term band)
open RangeLIS.BelowHalf.Piece (Turns Keep band_self)
open RangeLIS.BelowHalf.Store (Table tableGood)
open RangeLIS.BelowHalf.Route (Shelf)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {P : Parts} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now : ℕ}

/-- One event is one point more or one less. -/
theorem Story.size (h : Story q Z act s₀ now) : ∀ {s : ℕ}, s₀ ≤ s → s ≤ now → (Z s).length ≤ (Z s₀).length + evs (evAll act) s₀ s := by
  intro s h0
  induction s, h0 using Nat.le_induction with
  | base => intro _; omega
  | succ s h0 ih =>
    intro hs
    have a := ih (by omega)
    rw [evs_succ _ h0]
    cases ha : act s with
    | none => have tr := h.turn s h0 hs; rw [ha] at tr; rw [show Z (s + 1) = Z s from tr]; omega
    | some x =>
      have tr := h.at_ h0 hs ha
      have e : evAll act s = 1 := by unfold evAll; rw [ha]; rfl
      cases hx : x.1 with
      | true => rw [hx] at tr; have := List.length_erase_add_one tr.1; rw [← tr.2] at this; omega
      | false => rw [hx] at tr; rw [tr.2]; exact (List.length_erase_le ..).trans (by omega)

/-- The price of the retirement, for one point. -/
def Parts.shut (P : Parts) (T C : Price) (q : Site) : ℕ :=
  (2 * lg q.n + 3) + T.unit q.n 0 + 2 * C.unit q.n 0 + (3 * q.many + 9) * (3 * (lg q.n + 1)) + q.look + 8 * q.fan * q.look + ((P.PF.unit q.n 0 + 1) * (q.ws.length + 1)) * (q.fan * (1 + 8 * q.M) + 4 * q.fan) + 4 * q.fan + 1

theorem Parts.shut_slight (P : Parts) (T C : Price) : Slight (P.shut T C) := by
  unfold Parts.shut
  have a := Slight.log; have b := Slight.fan; have c := Slight.many; have d := Slight.look; have w := Slight.draws; have m := Slight.bins
  have k := Slight.const
  exact ((((((((((k 2).mul a).add (k 3)).add (.price T)).add ((k 2).mul (.price C))).add ((((k 3).mul c).add (k 9)).mul ((k 3).mul (a.add (k 1))))).add d).add (((k 8).mul b).mul d)).add
    ((((Slight.price P.PF).add (k 1)).mul (w.add (k 1))).mul ((b.mul ((k 1).add ((k 8).mul m))).add ((k 4).mul b)))).add ((k 4).mul b)).add (k 1)

set_option maxHeartbeats 1000000 in
/-- **The retirement of a triangle** at the date `s₀ + i`. -/
theorem tri_end (hP : P.Good K V) {T C : Price} (hT : TriangleGood T) (hC : ChangeGood C) (hG : Given q Z act s₀ now) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ now) {D : Tri σs σl} (h : TriIs P K V q Z act s₀ s D) : let R := triEndT q D
    (R.val.last = (triangleT (Z s) q.b q.d q.e).val) ∧ Exact R.val.index.testT (full q.d q.e q.d q.e) (fun x j => Story.T q Z s x j - Story.T q Z s₀ x j) (C.unit q.n 0) ∧
      (∀ e ∈ (partOf q (Z s₀)).entries, ∀ c, D.cell e = some (.high c) → ∃ F, (R.val.fix.get e.id).val = some F ∧ Ends q c (Z s) (P.PF.unit q.n 0) F) ∧ R.cost ≤ P.shut T C q * ((Z s₀).length + q.quota + 1) := by
  have tf := tree_facts hG
  have hq := hG.site
  have l := hq.labels
  have Y₀ := hG.story.holds le_rfl hG.story.span
  have Y := hG.story.holds h1 h2
  obtain ⟨k, k1, k2⟩ := h.pts
  have few : evs (evAll act) s₀ s ≤ q.quota := (evs_mono (evAll act) h1 h2).trans hG.lasts.few
  have size := hG.story.size h1 h2
  obtain ⟨s1, s2⟩ := Shelf.list_spec hq.slab.1 k2 Y.sorted fun z hz => (Y.inside z hz).1
  obtain ⟨-, -, -, -, t5⟩ := hT q.n (Z s) q.a q.b q.d q.e (hG.story.pts s h1 h2).1 hq.slab.1 l.2.1 (by omega) Y.size
  obtain ⟨c1, c2⟩ := hC q.n (Z s₀) (Z s) q.a q.b q.d q.e (hG.story.pts s₀ le_rfl hG.story.span).1 (hG.story.pts s h1 h2).1 hq.slab.1 l.2.1 (by omega) Y₀.size Y.size
  obtain ⟨p1, p2⟩ := spread_spec (Z s) (partOf_spec hG) (lg q.n) [] tf.deep
  rw [show band (Z s) q.d q.e = Z s from band_self Y] at p1 p2
  rw [List.append_nil] at p1
  obtain ⟨F, f1, f2⟩ := h.cells
  set es := (partOf q (Z s₀)).entries with hes
  set N := es.length with hN
  have lo : D.cells.lo = 0 ∧ D.cells.hi = N := ⟨f1.lo_eq, f1.hi_eq⟩
  obtain ⟨⟨a1, a2⟩, -⟩ := tableGood.2 (List Fixed) N 0 N (Int.natCast_nonneg _) (by omega)
  have tl : tableGood.1.unit N 0 ≤ q.look := (far tableGood.1).2 q.n N tf.poly
  have cl := close_spec (N := N) (A := (P.PF.unit q.n 0 + 1) * (q.ws.length + 1)) f1 (fun e => band (Z s) e.term.l e.term.w) (fun e => (band (Z s) e.term.l e.term.w).length + 8 * q.M * (band (Z s₀) e.term.l e.term.w).length)
    (fun e c f => Ends q c (Z s) (P.PF.unit q.n 0) f) es _ _ a1 tf.listed fun e he c hc => by
      obtain ⟨x, x1, x2⟩ := f2 e he
      rw [hc, Option.some_inj] at x1; subst x1
      obtain ⟨-, b, k', date, ver, H⟩ := x2
      have T := term_in hG he
      obtain ⟨r1, r2⟩ := retire_spec (P := P) hP.fixed hq Y Y₀ H.lays (by rw [b]; exact ⟨T.site, T.labels⟩)
      rw [b, H.count] at r2
      rw [b] at r1
      refine ⟨r1, r2.trans ?_⟩
      have w1 : 1 ≤ (band (Z s) e.term.l e.term.w).length + 8 * q.M * (band (Z s₀) e.term.l e.term.w).length + 1 := Nat.le_add_left 1 _
      generalize (band (Z s) e.term.l e.term.w).length + 8 * q.M * (band (Z s₀) e.term.l e.term.w).length + 1 = w at *
      calc _ ≤ ((P.PF.unit q.n 0 + 1) * w) * (q.ws.length + 1) := Nat.mul_le_mul_right _ (by rw [Nat.add_mul, Nat.one_mul]; omega)
        _ = _ := by ring
  obtain ⟨G, g1, g2, -, g4⟩ := cl
  have get : ∀ e ∈ es, D.cell e = F e.id := fun e he => ((tableGood.2 (Cell σs σl) N 0 N (Int.natCast_nonneg _) (by omega)).2 _ F f1 e.id (Int.natCast_nonneg _) (by exact_mod_cast tf.listed.small e he)).1.1
  have v : (triEndT q D).val = ⟨(triangleT (Z s) q.b q.d q.e).val, (changeT q.d q.e (triangleT (Z s) q.b q.d q.e).val.2 (triangleT (Z s₀) q.b q.d q.e).val.2).val, (closeT q D.cells (es.map fun e => (e, band (Z s) e.term.l e.term.w)) (Table.start 0 (N : ℤ)).val).val⟩ := by
    simp only [triEndT, val_bind, val_pure, s1, h.birth, h.part, p1, lo.1, lo.2]
  have w : (triEndT q D).cost = (Shelf.list D.pts).cost + ((triangleT (Z s) q.b q.d q.e).cost + ((changeT q.d q.e (triangleT (Z s) q.b q.d q.e).val.2 (triangleT (Z s₀) q.b q.d q.e).val.2).cost +
      ((spreadT (partOf q (Z s₀)) (Z s) []).cost + ((Table.start (α := List Fixed) 0 (N : ℤ)).cost + ((closeT q D.cells (es.map fun e => (e, band (Z s) e.term.l e.term.w)) (Table.start 0 (N : ℤ)).val).cost + 0))))) := by
    simp only [triEndT, cost_bind, cost_pure, s1, h.birth, h.part, p1, lo.1, lo.2]
  dsimp only
  rw [v, w]
  refine ⟨rfl, c1, fun e he c hc => ?_, ?_⟩
  · rw [get e he] at hc
    obtain ⟨f, f3, f4⟩ := g2 e he c hc
    exact ⟨f, ((tableGood.2 (List Fixed) N 0 N (Int.natCast_nonneg _) (by omega)).2 _ G g1 e.id (Int.natCast_nonneg _) (by exact_mod_cast tf.listed.small e he)).1.1.trans f3, f4⟩
  · have S1 : 1 ≤ q.S := hq.spot.scale.1
    have sp : (partOf q (Z s₀)).splits ≤ lg q.n * (Z s₀).length := (Nat.le_mul_of_pos_left _ S1).trans tf.splits
    have mass : (es.map fun e => (band (Z s) e.term.l e.term.w).length + 8 * q.M * (band (Z s₀) e.term.l e.term.w).length).sum ≤ q.fan * (1 + 8 * q.M) * ((Z s₀).length + q.quota + 1) := by
      rw [List.sum_map_add, List.sum_map_mul_left]
      have b1 := tf.mass (Z s); have b2 := tf.mass (Z s₀)
      calc _ ≤ q.fan * (Z s).length + 8 * q.M * (q.fan * (Z s₀).length) := Nat.add_le_add b1 (Nat.mul_le_mul_left _ b2)
        _ ≤ q.fan * ((Z s₀).length + q.quota + 1) + 8 * q.M * (q.fan * ((Z s₀).length + q.quota + 1)) := by gcongr <;> omega
        _ = _ := by ring
    have n1 : N ≤ 4 * q.fan * ((Z s₀).length + q.quota + 1) := (Nat.le_add_right N _).trans (tf.few.trans (Nat.mul_le_mul_left _ (by omega)))
    unfold Parts.shut
    generalize hA : (P.PF.unit q.n 0 + 1) * (q.ws.length + 1) = A at *
    generalize hX : (Z s₀).length + q.quota + 1 = X at *
    have y1 : (Shelf.list D.pts).cost ≤ (2 * lg q.n + 3) * X := s2.trans (by
      have : (2 * lg q.n + 2) * k ≤ (2 * lg q.n + 2) * X := Nat.mul_le_mul_left _ (by omega)
      have e : (2 * lg q.n + 3) * X = (2 * lg q.n + 2) * X + X := by ring
      omega)
    have y2 := t5.trans (Nat.mul_le_mul_left _ (show (Z s).length + 1 ≤ X by omega))
    have y3 := c2.trans (Nat.mul_le_mul_left _ (show (Z s₀).length + (Z s).length + 1 ≤ 2 * X by omega))
    have y4 := p2.trans (Nat.mul_le_mul_left _ (show (lg q.n + 1) * (Z s).length + 2 * (partOf q (Z s₀)).splits + 1 ≤ 3 * (lg q.n + 1) * X by
      have z1 : (lg q.n + 1) * (Z s).length ≤ (lg q.n + 1) * X := Nat.mul_le_mul_left _ (by omega)
      have z2 : lg q.n * (Z s₀).length ≤ lg q.n * X := Nat.mul_le_mul_left _ (by omega)
      have e : 3 * (lg q.n + 1) * X = (lg q.n + 1) * X + 2 * (lg q.n * X) + 2 * X := by ring
      omega))
    have y5 := g4.trans (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left A mass) (Nat.mul_le_mul n1 (show A + 2 * tableGood.1.unit N 0 + 1 ≤ A + 2 * q.look + 1 by omega))) 1)
    have y6 : (Table.start (α := List Fixed) 0 (N : ℤ)).cost ≤ q.look * X := (a2.trans tl).trans (Nat.le_mul_of_pos_right _ (by omega))
    calc _ ≤ (2 * lg q.n + 3) * X + (T.unit q.n 0 * X + (C.unit q.n 0 * (2 * X) + ((3 * q.many + 9) * (3 * (lg q.n + 1) * X) + (q.look * X + (A * (q.fan * (1 + 8 * q.M) * X) + 4 * q.fan * X * (A + 2 * q.look + 1) + 1 * X))))) := by omega
      _ = _ := by ring

end RangeLIS.Curve.Little
