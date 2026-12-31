import RangeLIS.Curve.ERightQuad

/-!
# E3, first change: E2 on every small triangle of the exterior

**Paper:** `lem:right`, `lem:pick`.  `right_good` belongs to `lem:right`.

* `quad_is`: the state `QuadIs` along the dates, with the cost of all events so far.
* `work_le`: the selectors of all terms together: `≲ S` for each event, as a height is in the span of `≲ 1` terms.
* **`addGood`**, **`moveGood`**, **`fewGood`**; **`right_good`**: `∃ P, Right K P 3`; **`right_history`**: `InHistory`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Few

open Steps WaveLIS
open RangeLIS.BelowHalf (incidentS incidentS_spec)
open RangeLIS.BelowHalf.Piece (tab_spec Keep)
open RangeLIS.Curve.Little
open RangeLIS.Curve.Rates (SelectorGood)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS P PE PF PR : Price} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now last κ : ℕ} {W : Item → ℕ}

/-! ### Along the dates -/

theorem quad_is (hP : SelectorGood P) (hK : Quick K V PL PS) (hE : EdgeTreeGood PE) (hF : FixedGood PF) (hR : RectGood PR) (hG : Given q Z act s₀ last) : ∀ i, s₀ + i ≤ last → let D := quadAt K q s₀ (Z s₀) act i
    D.tri = triAt K q s₀ (Z s₀) act i ∧ ∃ W, QuadIs K V q Z act s₀ ((highPrice PL PE PF PR).1.unit q.n 0) (s₀ + i) D W ∧
      ∑ m ∈ Finset.range i, moveCost K q s₀ (Z s₀) act m ≤ rim q * evs (evAll act) s₀ (s₀ + i) + ((partOf q (Z s₀)).entries.map W).sum
  | 0, _ => ⟨by simp only [quadAt, triAt, quadBuildT, val_bind, val_pure], fun _ => 0, (quad_start hP hK hE hF PR hG).1, by simp⟩
  | i + 1, hi => by
    obtain ⟨t, W, a, b⟩ := quad_is hP hK hE hF hR hG i (by omega)
    rw [Finset.sum_range_succ, ← Nat.add_assoc, evs_succ _ (Nat.le_add_right _ _)]
    cases h : act (s₀ + i) with
    | none =>
      have e1 : quadAt K q s₀ (Z s₀) act (i + 1) = quadAt K q s₀ (Z s₀) act i := by simp only [quadAt, h]
      have e2 : triAt K q s₀ (Z s₀) act (i + 1) = triAt K q s₀ (Z s₀) act i := by simp only [triAt, h]
      have e3 : moveCost K q s₀ (Z s₀) act i = 0 := by simp only [moveCost, h]
      have e4 : evAll act (s₀ + i) = 0 := by simp [evAll, h]
      rw [e1, e2, e3, e4]
      exact ⟨t, W, quad_rest a h, b⟩
    | some x =>
      obtain ⟨W', c1, c2, c3⟩ := quad_next hK hE hR hG (by omega) a h
      have e1 : quadAt K q s₀ (Z s₀) act (i + 1) = (quadEventT K q (s₀ + i + 1) x.1 x.2 (quadAt K q s₀ (Z s₀) act i)).val := by simp only [quadAt, h]
      have e2 : triAt K q s₀ (Z s₀) act (i + 1) = (triEventT K q (s₀ + i + 1) x.1 x.2 (triAt K q s₀ (Z s₀) act i)).val := by simp only [triAt, h]
      have e3 : moveCost K q s₀ (Z s₀) act i = (moveT K q (s₀ + i + 1) x.2 (quadAt K q s₀ (Z s₀) act (i + 1)).tri (quadAt K q s₀ (Z s₀) act i).fast).cost := by simp only [moveCost, h]
      have e4 : evAll act (s₀ + i) = 1 := by simp [evAll, h]
      rw [← e1] at c1 c2 c3
      rw [← e3] at c3
      refine ⟨by rw [c2, t, e2], W', c1, ?_⟩
      rw [e4, Nat.mul_add, Nat.mul_one]
      omega

/-! ### The work of all terms -/

theorem sum_ind (l : List Item) (p : Item → Bool) : (l.map fun e => if p e then 1 else 0).sum = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [List.map_cons, List.sum_cons, ih, List.filter_cons]; split_ifs <;> simp [Nat.add_comm]

theorem list_evs (f : Item → ℕ → ℕ) (u t : ℕ) : ∀ l : List Item, (l.map fun e => evs (f e) u t).sum = evs (fun s => (l.map fun e => f e s).sum) u t
  | [] => by simp [evs]
  | e :: l => by
    simp only [List.map_cons, List.sum_cons, list_evs f u t l]
    exact Finset.sum_add_distrib.symm

/-- "A height is in the span of `≲ 1` terms." -/
theorem sees_few (hG : Given q Z act s₀ now) (s : ℕ) : ((partOf q (Z s₀)).entries.map fun e => evT e.term act s).sum ≤ (q.many * lg q.n + 1) * evAll act s := by
  cases h : act s with
  | none => simp [evT, evAll, h]
  | some a =>
    obtain ⟨n1, n2, -⟩ := incidentS_spec (partOf_spec hG) a.2.2 (fit_two hG.site)
    have : ((partOf q (Z s₀)).entries.map fun e => evT e.term act s) = (partOf q (Z s₀)).entries.map fun e => if decide (e.term.Sees a.2.2) then 1 else 0 := by
      refine List.map_congr_left fun e _ => ?_
      simp only [evT, h, decide_eq_true_eq]
    rw [this, sum_ind, ← n1]
    simpa [evAll, h] using n2

theorem work_le (hP : SelectorGood P) (hK : Quick K V PL PS) (hG : Given q Z act s₀ last) (hn : now ≤ last) {D : Quad σs σl} (h : QuadIs K V q Z act s₀ κ now D W) :
    ((partOf q (Z s₀)).entries.map W).sum ≤ (P.unit q.n (PL.unit q.n 0 + 1) + 1) * (12 * (q.M * (q.ws.length + 1))) * q.S * ((q.many * lg q.n + 1) * evs (evAll act) s₀ now) := by
  obtain ⟨-, FC, FE, -, -, h⟩ := h
  set U := (P.unit q.n (PL.unit q.n 0 + 1) + 1) * (12 * (q.M * (q.ws.length + 1))) * q.S with hU
  have one : ((partOf q (Z s₀)).entries.map W).sum ≤ ((partOf q (Z s₀)).entries.map fun e => U * evs (evT e.term act) s₀ now).sum := List.sum_le_sum fun e he => by
    by_cases hk : e.term.kind = .high
    · obtain ⟨c, E, -, -, x⟩ := (h e he).1 hk
      exact cell_bound hP hK hG hn x
    · rw [((h e he).2 hk).2]; exact Nat.zero_le _
  refine one.trans ?_
  rw [List.sum_map_mul_left, list_evs]
  refine Nat.mul_le_mul_left _ ((evs_le (fun s => sees_few hG s) _ _).trans ?_)
  unfold evs
  rw [Finset.mul_sum]

/-! ### The three statements -/

/-- The number of terms of a crossing, as a price. -/
theorem many_le (hM : 1 ≤ q.M) : q.many + 1 ≤ (q.M * (q.ws.length + 1)) ^ 2 * ((lg q.n + 1) ^ 2 + 2) := by
  have a : q.M ^ 2 ≤ (q.M * (q.ws.length + 1)) ^ 2 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) 2
  have b : 1 ≤ (q.M * (q.ws.length + 1)) ^ 2 := Nat.one_le_pow _ _ (Nat.mul_pos hM (Nat.succ_pos _))
  have e : q.many + 1 = q.M ^ 2 * (lg q.n + 1) ^ 2 + 2 := by unfold Site.many BelowHalf.perNode; ring
  have c := Nat.mul_le_mul_right ((lg q.n + 1) ^ 2) a
  rw [e, Nat.mul_add]
  omega

/-- The price of everything: `u` for a question to a selector, `g` for a log, `L` for a tree. -/
def fullPrice (u g L : ℕ) : ℕ := (2 * (40 * L + 5 + 2 * g + 4 * (u + 1)) + 24 * L + 14) * ((L + 1) ^ 2 + 2) * (L + 1) + ((L + 1) ^ 2 + 2) * (L + 1) * (3 * g + 24 * L + 13 + 12 * (u + 1)) + (16 * L + 7 + 2 * g + 2 * u)

theorem unit_cube {Q : Price} {a b : ℕ} (hQ : a ≤ Q.unit q.n 0) (hb : b ≤ a * (q.M * (q.ws.length + 1)) ^ 3) : b ≤ q.unit Q 3 := hb.trans (Nat.mul_le_mul_right _ hQ)

theorem addGood (hP : SelectorGood P) (hK : Quick K V PL PS) (hE : EdgeTreeGood PE) (hF : FixedGood PF) (PR : Price) {Q : Price} (hQ : ∀ n, fullPrice (P.unit n (PL.unit n 0 + 1)) (Log.price₂.1.unit n 0) (lg n) ≤ Q.unit n 0) : AddGood K Q 3 := by
  intro q Z act s₀ now hG
  refine (quad_start hP hK hE hF PR hG).2.trans ?_
  have M1 : 1 ≤ q.M := by have := hG.site.bins; omega
  obtain ⟨t1, t2⟩ := many_terms hG
  have mass := (partOf_spec hG).mass_le (by unfold Site.many BelowHalf.perNode; omega) (lg q.n) (fit_two hG.site)
  rw [show BelowHalf.band (Z s₀) q.d q.e = Z s₀ from BelowHalf.Piece.band_self (hG.story.holds le_rfl hG.story.span)] at mass
  have mn := many_le (q := q) M1
  have X1 : 1 ≤ q.M * (q.ws.length + 1) := Nat.mul_pos M1 (Nat.succ_pos _)
  have hQ := hQ q.n
  unfold fullPrice at hQ
  unfold startPrice
  rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_add, List.map_const', List.map_const', List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul, Nat.mul_one]
  generalize P.unit q.n (PL.unit q.n 0 + 1) = u at *
  generalize Log.price₂.1.unit q.n 0 = g at *
  generalize lg q.n = L at *
  generalize ((partOf q (Z s₀)).entries.map fun e => e.pts.length).sum = ms at *
  generalize (partOf q (Z s₀)).entries.length = len at *
  generalize (partOf q (Z s₀)).splits = sp at *
  generalize (Z s₀).length = m at *
  generalize q.many = k at *
  set X := q.M * (q.ws.length + 1) with hX
  set c := 40 * L + 5 + 2 * g + 4 * (u + 1) with hc
  set G := (L + 1) ^ 2 + 2 with hGd
  set B := X ^ 2 * G * ((L + 1) * (m + 1)) with hB
  have g1 : 1 ≤ X ^ 2 * G := Nat.mul_pos (Nat.one_le_pow _ _ X1) (by omega)
  have b1 : ms ≤ B := mass.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  have lm : L * m + 1 ≤ (L + 1) * (m + 1) := by nlinarith
  have b2 : len ≤ B := by
    calc len ≤ (k + 1) * (L * m) + 1 := t2
      _ ≤ X ^ 2 * G * (L * m) + X ^ 2 * G := Nat.add_le_add (Nat.mul_le_mul_right _ mn) g1
      _ = X ^ 2 * G * (L * m + 1) := by ring
      _ ≤ B := Nat.mul_le_mul_left _ lm
  have b3 : sp ≤ B := t1.trans (((Nat.le_succ _).trans lm).trans (Nat.le_mul_of_pos_left _ g1))
  have b4 : 1 ≤ B := Nat.mul_pos g1 (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have b5 : B ≤ X * B := Nat.le_mul_of_pos_left _ X1
  have a1 : c * X * (ms + len) ≤ 2 * c * (X * B) := by
    calc _ ≤ c * X * (2 * B) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have a2 : len * (16 * L + 5) ≤ (16 * L + 5) * (X * B) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (b2.trans b5)
  have a3 : 8 * L + 3 ≤ (8 * L + 3) * (X * B) := Nat.le_mul_of_pos_right _ (b4.trans b5)
  have total : c * X * (ms + len) + len * (16 * L + 5) + (3 * len + 3 * sp + 8 * L + 3) ≤ (2 * c + 24 * L + 14) * (X * B) := by
    have : (2 * c + 24 * L + 14) * (X * B) = 2 * c * (X * B) + (16 * L + 5) * (X * B) + (8 * L + 3) * (X * B) + 6 * (X * B) := by ring
    omega
  refine total.trans ?_
  have e : (2 * c + 24 * L + 14) * (X * B) = (2 * c + 24 * L + 14) * G * (L + 1) * X ^ 3 * (m + 1) := by rw [hB]; ring
  rw [e]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

theorem moveGood (hP : SelectorGood P) (hK : Quick K V PL PS) (hE : EdgeTreeGood PE) (hF : FixedGood PF) (hR : RectGood PR) {Q : Price} (hQ : ∀ n, fullPrice (P.unit n (PL.unit n 0 + 1)) (Log.price₂.1.unit n 0) (lg n) ≤ Q.unit n 0) : MoveGood K Q 3 := by
  intro q Z act s₀ now hG i hi
  obtain ⟨-, W, a, b⟩ := quad_is hP hK hE hF hR hG i hi
  have w := work_le hP hK hG hi a
  have M1 : 1 ≤ q.M := by have := hG.site.bins; omega
  have S1 : 1 ≤ q.S := by have := hG.site.bins; omega
  have mn := many_le (q := q) M1
  have X1 : 1 ≤ q.M * (q.ws.length + 1) := Nat.mul_pos M1 (Nat.succ_pos _)
  have hQ := hQ q.n
  refine b.trans ((Nat.add_le_add_left w _).trans ?_)
  unfold fullPrice at hQ
  unfold rim
  generalize P.unit q.n (PL.unit q.n 0 + 1) = u at *
  generalize Log.price₂.1.unit q.n 0 = g at *
  generalize lg q.n = L at *
  generalize evs (evAll act) s₀ (s₀ + i) = N at *
  generalize q.many = k at *
  set X := q.M * (q.ws.length + 1) with hX
  set G := (L + 1) ^ 2 + 2 with hGd
  set B := X ^ 2 * G * (L + 1) with hB
  have b1 : k * L + 1 ≤ B := (show k * L + 1 ≤ (k + 1) * (L + 1) by nlinarith).trans (Nat.mul_le_mul_right _ mn)
  have b2 : (k + 1) * L ≤ B := Nat.mul_le_mul mn (Nat.le_succ _)
  have b3 : B ≤ X * B := Nat.le_mul_of_pos_left _ X1
  have a1 : 2 * (k + 1) * L + 4 + (k * L + 1) * (3 * g + 24 * L + 7) ≤ (3 * g + 24 * L + 13) * (X * B) := by
    have h1 := Nat.mul_le_mul_right (3 * g + 24 * L + 7) (b1.trans b3)
    have h2 : (3 * g + 24 * L + 13) * (X * B) = X * B * (3 * g + 24 * L + 7) + 6 * (X * B) := by ring
    have h3 : 2 * (k + 1) * L = 2 * ((k + 1) * L) := by ring
    omega
  have a2 : (u + 1) * (12 * X) * q.S * ((k * L + 1) * N) ≤ 12 * (u + 1) * (X * B) * (q.S * N) := by
    calc _ ≤ (u + 1) * (12 * X) * q.S * (B * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ b1)
      _ = _ := by ring
  have a3 : (2 * (k + 1) * L + 4 + (k * L + 1) * (3 * g + 24 * L + 7)) * N ≤ (3 * g + 24 * L + 13) * (X * B) * (q.S * N) := Nat.mul_le_mul a1 (Nat.le_mul_of_pos_left _ S1)
  refine (Nat.add_le_add a3 a2).trans ?_
  have e : (3 * g + 24 * L + 13) * (X * B) * (q.S * N) + 12 * (u + 1) * (X * B) * (q.S * N) = G * (L + 1) * (3 * g + 24 * L + 13 + 12 * (u + 1)) * X ^ 3 * q.S * N := by rw [hB]; ring
  rw [e]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

theorem fewGood (hP : SelectorGood P) (hK : Quick K V PL PS) (hE : EdgeTreeGood PE) (hF : FixedGood PF) (hR : RectGood PR) {Q : Price} (hQ : ∀ n, fullPrice (P.unit n (PL.unit n 0 + 1)) (Log.price₂.1.unit n 0) (lg n) ≤ Q.unit n 0) : FewGood K Q 3 := by
  intro q Z act s₀ now hG i hi D
  obtain ⟨t, W, a, -⟩ := quad_is hP hK hE hF hR hG i hi
  refine ⟨t, fun e he hk s h1 h2 x j hx y hy => ?_⟩
  obtain ⟨pa, FC, FE, HC, HE, h⟩ := a
  rw [show D.tri.part = partOf q (Z s₀) from pa] at he
  obtain ⟨c, E, x1, x2, x3⟩ := (h e he).1 hk
  have dp := deep hG
  have i2 := (ids q (Z s₀)).2.1 e he
  obtain ⟨⟨c1, c2⟩, -⟩ := (tab_spec (m := (partOf q (Z s₀)).entries.length)).2.2 _ _ HC e.id i2
  obtain ⟨⟨f1, f2⟩, -⟩ := (tab_spec (m := (partOf q (Z s₀)).entries.length)).2.2 _ _ HE e.id i2
  rw [x1] at c1; rw [x2] at f1
  change (D.tri.cells.get e.id).val = _ at c1; change (D.tri.cells.get e.id).cost ≤ _ at c2
  change (D.fast.get e.id).val = _ at f1; change (D.fast.get e.id).cost ≤ _ at f2
  obtain ⟨n1, n2⟩ := nums_spec c.lays.length 0
  have v : (D.layersT e).val = List.range' 0 c.lays.length := by simp only [Quad.layersT, val_bind, c1, val_lenL, n1]
  have w : (D.layersT e).cost = (D.tri.cells.get e.id).cost + ((c.lays.length + 1) + (c.lays.length + 1)) := by simp only [Quad.layersT, cost_bind, c1, val_lenL, cost_lenL, n2]
  obtain ⟨few, lay, near⟩ := cell_clause hP hK hG hi x3 he hk h1 h2 hx hy
  have M1 : 1 ≤ q.M := by have := hG.site.bins; omega
  have X1 : 1 ≤ q.M * (q.ws.length + 1) := Nat.mul_pos M1 (Nat.succ_pos _)
  have wX : q.ws.length + 1 ≤ q.M * (q.ws.length + 1) := Nat.le_mul_of_pos_left _ M1
  have hQ := hQ q.n
  unfold fullPrice at hQ
  have unit : (16 * lg q.n + 7 + 2 * Log.price₂.1.unit q.n 0 + 2 * P.unit q.n (PL.unit q.n 0 + 1)) * (q.M * (q.ws.length + 1)) ≤ q.unit Q 3 := unit_cube (a := _) (Nat.le_trans (Nat.le_add_left _ _) hQ) (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
  generalize hu : P.unit q.n (PL.unit q.n 0 + 1) = u at *
  generalize hg : Log.price₂.1.unit q.n 0 = g at *
  generalize hXd : q.M * (q.ws.length + 1) = X at *
  have big : (16 * lg q.n + 7) * X ≤ q.unit Q 3 := (Nat.mul_le_mul_right _ (by omega)).trans unit
  have big1 : (16 * lg q.n + 7) * X = 16 * (lg q.n * X) + 7 * X := by ring
  have big2 : lg q.n ≤ lg q.n * X := Nat.le_mul_of_pos_right _ X1
  refine ⟨by rw [w]; omega, by rw [v, List.length_range']; omega, pivots c.lays x j, firsts q c.lays (Z s), seconds q c.lays (Z s), by rw [v]; exact lay, fun γ hγ => ?_⟩
  rw [v, List.mem_range'_1] at hγ
  obtain ⟨r1, r2⟩ := near γ (by omega)
  have v' : (D.nearT K q e s γ x j).val = (E.nearT K q c s γ x j).val := by simp only [Quad.nearT, val_bind, c1, f1]
  have w' : (D.nearT K q e s γ x j).cost = (D.tri.cells.get e.id).cost + ((D.fast.get e.id).cost + (E.nearT K q c s γ x j).cost) := by simp only [Quad.nearT, cost_bind, c1, f1]
  refine ⟨by rw [v']; exact r1, ?_⟩
  refine le_trans ?_ (Nat.mul_le_mul_right (1 + y) unit)
  rw [w']
  have z1 : X ≤ X * (1 + y) := Nat.le_mul_of_pos_right _ (by omega)
  have z2 : lg q.n ≤ lg q.n * (X * (1 + y)) := Nat.le_mul_of_pos_right _ (X1.trans z1)
  have z3 : (16 * lg q.n + 7 + 2 * g + 2 * u) * X * (1 + y) = 16 * (lg q.n * (X * (1 + y))) + 4 * (X * (1 + y)) + (2 * g + 3 + 2 * u) * X * (1 + y) := by ring
  omega

/-! ### Together -/

/-- **E2 on every small triangle of the exterior**, from the imported programs of paper 2. -/
theorem right_good (hK : Quick K V PL PS) : ∃ Q, Right K Q 3 := by
  obtain ⟨P, hP⟩ := Rates.Proved.selectorGood
  obtain ⟨PE, hE⟩ := edgeTreeGood
  obtain ⟨PF, hF⟩ := fixedGood
  obtain ⟨PR, hR⟩ := rectGood
  obtain ⟨Q, hQ⟩ : Cheap fun n _ => fullPrice (P.unit n (PL.unit n 0 + 1)) (Log.price₂.1.unit n 0) (lg n) := by unfold fullPrice; cheap
  have hQ' := fun n => hQ n 0
  exact ⟨Q, addGood hP hK hE hF PR hQ', moveGood hP hK hE hF hR hQ', fewGood hP hK hE hF hR hQ'⟩

/-- **(1): what the exterior of RIGHT gets for each small generation**, at every date of its life. -/
theorem right_history (hK : Quick K V PL PS) : ∃ Q, InHistory K Q 3 := let ⟨Q, h⟩ := right_good hK; ⟨Q, in_history h⟩

end RangeLIS.Curve.Few
