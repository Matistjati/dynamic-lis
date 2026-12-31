import RangeLIS.PaperText.TLeafNest

/-!
# An event and a query in the inner partition of a leaf

* **`nest_edit`**: "This gives `Õ(S)` amortised per event and `Õ(√S)` per query."; here the event, for at most `2S²` points at the build.
* **`nest_ask`**: the query, with the search for the term ("The term of a query is found in `Õ(1)` time."): `Õ(1 + μ)`, where `μ` bounds all `x` with `x² S ≤ 800 m`.  With the hypothesis `Covered` (the sampled layers are good).
* **`nestGood`**: all three operations with one price.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Store
open WaveLIS (Point Sorted)
open RangeLIS.BelowHalf.Piece (Spot Setup Seat Turns Keep Imported Covered part_is tab_spec ids_nodup fit_lg hitC hitC_le nearC perNode_le band_same_off massC)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {σs σl τ : Type} {K : BelowHalf.Piece.Inner σs σl} {O : PickOps σl τ} {V : Keep σs σl} {inv : RowInvQ σl τ} {PL PS R : Price} {A : Setup} {x : NestQ σs σl τ} {Z Z' : List Point} {z : Point} {up : Bool}
  {age φ : ℕ}

/-! ### An event -/

/-- The price of an event in one term. -/
def nodeE (PL PS R : Price) (n : ℕ) : ℕ := 9 * PL.unit n 0 + 10 * pickU PL R n + PS.unit n 0 + 2

/-- The price of an event in the leaf, without the square for the number of layers. -/
def nestEditU (PL PS R : Price) (n : ℕ) : ℕ := hitC n + nearC n * (61 * lg n + nodeE PL PS R n) + 1

/-- **An event in the slab and the heights of the leaf**: `Õ(S)` on average. -/
theorem nest_edit (H : Imported K V PL PS) (hO : LayerPick O inv R) (hA : A.Good) (hm : A.Z₀.length ≤ 2 * A.q.T ^ 2) (hx : NestAt K V inv PL R A x Z age φ) (ha : age < A.q.T)
    (ht : Turns up z Z Z') (hZ' : A.q.Holds Z') : let r := nestEdit K O A.q x z up
    ∃ φ', NestAt K V inv PL R A r.val Z' (age + 1) φ' ∧ r.cost + φ' ≤ φ + nestEditU PL PS R A.q.n * (A.q.ws.length + 1) ^ 2 * A.q.T := by
  have hq := hA.spot
  obtain ⟨hZ, hp, m, F, J, hl, h1, rfl, h2⟩ := hx
  obtain ⟨i1, i2, i3⟩ := incidentS_spec (part_is hq hA.holds) z.2 (fit_lg hq)
  have nod := ids_nodup A.q A.Z₀
  set l := (A.q.part A.Z₀).entries with hl'
  set es := (incidentS z.2 (A.q.part A.Z₀)).val with hes
  have sub : ∀ e ∈ es, e ∈ l ∧ e.term.Sees z.2 := fun e he => by
    rw [i1] at he; exact ⟨List.mem_of_mem_filter he, of_decide_eq_true (List.mem_filter.1 he).2⟩
  obtain ⟨F', J', c1, c2, c3, c4⟩ := nodes_edit (K := K) (O := O) (q := A.q) (z := z) (up := up) (m := m) (C := nodeE PL PS R A.q.n * ((A.q.ws.length + 1) * A.q.T))
    (fun e N φ => NodeAt K V inv PL R A.q e (A.layers e) (band Z' e.term.l e.term.w) (age + 1) N φ) es x.nodes F J h1 (by rw [i1]; exact nod.sublist (List.filter_sublist.map _)) fun e he => by
      obtain ⟨he, see⟩ := sub e he
      obtain ⟨j, N, n1, n2⟩ := h2 e he
      obtain ⟨s1, s2⟩ := nest_seat hA he
      have few : e.pts.length ≤ 2 * A.q.T ^ 2 := by rw [s1.pts]; exact (List.length_filter_le _ _).trans hm
      exact ⟨j, N, n1, node_edit H hO hA s1 s2 few hZ hZ' ht see ha n2⟩
  have off : ∀ e ∈ l, ¬ e.term.Sees z.2 → ∀ e' ∈ es, e'.id ≠ e.id := fun e he hn e' he' h => by
    obtain rfl : e' = e := List.inj_on_of_nodup_map nod (sub e' he').1 he h
    exact hn (sub e' he').2
  have run : (nestEdit K O A.q x z up).val = ⟨x.p, (nodesEdit K O A.q z up es x.nodes).val⟩ := by simp only [nestEdit, val_bind, val_pure, hp, hes]
  have runC : (nestEdit K O A.q x z up).cost = (incidentS z.2 (A.q.part A.Z₀)).cost + (nodesEdit K O A.q z up es x.nodes).cost := by
    simp only [nestEdit, cost_bind, cost_pure, Nat.add_zero, hp, hes]
  have pots := sum_part (p := fun e => decide (e.term.Sees z.2)) (f := fun e => J' e.id) (g := fun e => J e.id) l fun e he hn => (c3 e.id (off e he (of_decide_eq_false hn))).2
  rw [← i1] at pots
  refine ⟨(l.map fun e => J' e.id).sum, ?_, ?_⟩
  · rw [run]
    refine ⟨hZ', hp, m, F', J', hl, c1, rfl, fun e he => ?_⟩
    obtain ⟨j, N, n1, n2⟩ := h2 e he
    refine ⟨j, ?_⟩
    by_cases see : e.term.Sees z.2
    · exact c2 e (by rw [i1]; exact List.mem_filter.2 ⟨he, decide_eq_true see⟩)
    · obtain ⟨d1, d2⟩ := c3 e.id (off e he see)
      refine ⟨N, d1.trans n1, ?_⟩
      rw [d2, band_same_off ht hZ.sorted hZ'.sorted see]
      exact node_off (Nat.le_succ _) n2
  · rw [runC]
    have a := i3.trans (hitC_le hq.bins.2)
    have b := i2.trans (perNode_le hq.bins.2)
    have g1 := DynLIS.CubeBlock.K3.one_le_lg A.q.n
    have pos : 1 ≤ (A.q.ws.length + 1) * A.q.T := Nat.mul_pos (Nat.succ_pos _) hq.scale.1
    have c5 : es.length * (2 * (lg m + 2) + 1 + nodeE PL PS R A.q.n * ((A.q.ws.length + 1) * A.q.T)) ≤ nearC A.q.n * (61 * lg A.q.n + nodeE PL PS R A.q.n) * ((A.q.ws.length + 1) * A.q.T) := by
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul b ?_
      rw [Nat.add_mul (61 * lg A.q.n)]
      exact Nat.add_le_add_right ((by omega : 2 * (lg m + 2) + 1 ≤ 61 * lg A.q.n).trans (Nat.le_mul_of_pos_right _ pos)) _
    have c6 : hitC A.q.n + 1 ≤ (hitC A.q.n + 1) * ((A.q.ws.length + 1) * A.q.T) := Nat.le_mul_of_pos_right _ pos
    have c7 : nestEditU PL PS R A.q.n * ((A.q.ws.length + 1) * A.q.T) ≤ nestEditU PL PS R A.q.n * (A.q.ws.length + 1) ^ 2 * A.q.T := by
      rw [Nat.mul_assoc _ _ A.q.T]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _))
    have c8 : nestEditU PL PS R A.q.n * ((A.q.ws.length + 1) * A.q.T) = (hitC A.q.n + 1) * ((A.q.ws.length + 1) * A.q.T) + nearC A.q.n * (61 * lg A.q.n + nodeE PL PS R A.q.n) * ((A.q.ws.length + 1) * A.q.T) := by
      unfold nestEditU; ring
    omega

/-- An event elsewhere. -/
theorem NestAt.older {age' : ℕ} (hx : NestAt K V inv PL R A x Z age φ) (h : age ≤ age') : NestAt K V inv PL R A x Z age' φ := by
  obtain ⟨hZ, hp, m, F, J, hl, h1, h2, h3⟩ := hx
  exact ⟨hZ, hp, m, F, J, hl, h1, h2, fun e he => let ⟨j, N, n1, n2⟩ := h3 e he; ⟨j, N, n1, node_off h n2⟩⟩

/-! ### A query -/

/-- The price of a query, without the square for the number of layers. -/
def nestAskU (PL PS R : Price) (n : ℕ) : ℕ := hitC n + 30 * lg n + (pickU PL R n + PS.unit n 0 + 2)

/-- **A query**: right if the sampled layers are good, `Õ(1 + μ)`. -/
theorem nest_ask (H : Imported K V PL PS) (hO : LayerPick O inv R) (hA : A.Good) (hx : NestAt K V inv PL R A x Z age φ) (hc : Covered A.q A.Z₀ Z) {i j : ℤ} (h1 : A.q.a ≤ i) (h2 : i ≤ j) (h3 : j ≤ A.q.b) {μ : ℕ}
    (hμ : ∀ y, y ^ 2 * A.q.T ≤ 800 * A.Z₀.length → y ≤ μ) : let r := nestAsk K O A.q x i j
    r.val = strip Z A.q.x₀ A.q.x₁ i j ∧ r.cost ≤ nestAskU PL PS R A.q.n * (A.q.ws.length + 1) ^ 2 * (1 + μ) := by
  have hq := hA.spot
  obtain ⟨hZ, hp, m, F, J, hl, t1, -, t2⟩ := hx
  obtain ⟨e, he, has, f1, f2⟩ := findS_spec (part_is hq hA.holds) h1 h2 h3 (fit_lg hq)
  have f2 := f2.trans (hitC_le hq.bins.2)
  obtain ⟨n0, N, n1, n2⟩ := t2 e he
  obtain ⟨⟨g1, g2⟩, -⟩ := (tab_spec (m := m)).2.2 _ _ t1 e.id n0
  rw [n1] at g1
  obtain ⟨s1, s2⟩ := nest_seat hA he
  obtain ⟨r1, r2⟩ := node_ask H hO hA s1 s2 hZ (hc e he) n2 has (μ := μ) fun y hy => hμ y (hy.trans (Nat.mul_le_mul_left _ (by rw [s1.pts]; exact List.length_filter_le _ _)))
  simp only [nestAsk, hp, val_bind, cost_bind, f1, g1]
  refine ⟨r1, ?_⟩
  have pos : 1 ≤ (A.q.ws.length + 1) * (1 + μ) := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have c6 : hitC A.q.n + 30 * lg A.q.n ≤ (hitC A.q.n + 30 * lg A.q.n) * ((A.q.ws.length + 1) * (1 + μ)) := Nat.le_mul_of_pos_right _ pos
  have c7 : nestAskU PL PS R A.q.n * ((A.q.ws.length + 1) * (1 + μ)) ≤ nestAskU PL PS R A.q.n * (A.q.ws.length + 1) ^ 2 * (1 + μ) := by
    rw [Nat.mul_assoc _ _ (1 + μ)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _))
  have c8 : nestAskU PL PS R A.q.n * ((A.q.ws.length + 1) * (1 + μ)) = (hitC A.q.n + 30 * lg A.q.n) * ((A.q.ws.length + 1) * (1 + μ)) + (pickU PL R A.q.n + PS.unit A.q.n 0 + 2) * ((A.q.ws.length + 1) * (1 + μ)) := by
    unfold nestAskU; ring
  omega

/-! ### One price -/

/-- **One price for the three operations.** -/
def nestP (PL PS R : Price) : {P : Price // ∀ n, nestNewU PL PS R n ≤ P.unit n 0 ∧ nestEditU PL PS R n ≤ P.unit n 0 ∧ nestAskU PL PS R n ≤ P.unit n 0} := by
  obtain ⟨P, hP⟩ : Cheap fun n _ => nestNewU PL PS R n + nestEditU PL PS R n + nestAskU PL PS R n := by
    unfold nestNewU nestEditU nestAskU nodeE nodeU pickU massC hitC nearC
    cheap
  exact ⟨P, fun n => by have := hP n 0; beta_reduce at this; omega⟩

end RangeLIS.PaperText.Below.Trade
