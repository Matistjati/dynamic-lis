import RangeLIS.Curve.BCells

/-!
# B4, a small triangle: its state after each event

**Paper:** `lem:small`, `lem:small-lists`.

**`TriIs`**: the terms are those of the birth; each has its cell in the table, right until the date (`CellIs`); the shelf has the present points; the birth transfer is stored.
**`tri_build`**, **`tri_event`**: `≲ 1 + m` and `≲ S`.  **`tri_state`**: true at every date of the life.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (Term band partS partS_cost incidentS incidentS_spec)
open RangeLIS.BelowHalf.Piece (Turns Keep band_self)
open RangeLIS.BelowHalf.Store (Table tableGood)
open RangeLIS.BelowHalf.Route (Shelf)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {P : Parts} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now : ℕ}

/-- **A small triangle until the date `now`.** -/
structure TriIs (P : Parts) (K : Kit σs σl) (V : Keep σs σl) (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ now : ℕ) (D : Tri σs σl) : Prop where
  start : D.s₀ = s₀
  part : D.part = partOf q (Z s₀)
  birth : D.birth = (triangleT (Z s₀) q.b q.d q.e).val
  cells : ∃ F, Table.Is 0 (partOf q (Z s₀)).entries.length D.cells F ∧ ∀ e ∈ (partOf q (Z s₀)).entries, ∃ x, F e.id = some x ∧ CellIs P K V q Z act s₀ now e x
  pts : ∃ k, k ≤ (Z s₀).length + evs (evAll act) s₀ now ∧ Shelf.Is q.n q.a q.b D.pts (Z now) k

/-- The numbers of the terms. -/
theorem TreeFacts.listed {Z₀ : List Point} {p : BelowHalf.Part} (h : TreeFacts q Z₀ p) : Listed p.entries.length p.entries := by
  have n : (p.entries.map BelowHalf.Entry.id).Nodup := by rw [h.ids]; exact List.nodup_range'
  refine ⟨List.pairwise_map.1 n, fun e he => ?_⟩
  have : e.id ∈ p.entries.map BelowHalf.Entry.id := List.mem_map_of_mem he
  rw [h.ids, List.mem_range'_1] at this
  omega

theorem Listed.sub {N : ℕ} {es es' : List Item} (h : Listed N es) (hs : es'.Sublist es) : Listed N es' := ⟨h.apart.sublist hs, fun e he => h.small e (hs.subset he)⟩

/-- The cell of a term. -/
theorem TriIs.cell {D : Tri σs σl} (h : TriIs P K V q Z act s₀ now D) (hT : TreeFacts q (Z s₀) (partOf q (Z s₀))) {e : Item} (he : e ∈ (partOf q (Z s₀)).entries) : ∃ x, D.cell e = some x ∧ CellIs P K V q Z act s₀ now e x := by
  obtain ⟨F, f1, f2⟩ := h.cells
  obtain ⟨x, x1, x2⟩ := f2 e he
  have g := ((tableGood.2 (Cell σs σl) (partOf q (Z s₀)).entries.length 0 (partOf q (Z s₀)).entries.length (Int.natCast_nonneg _) (by omega)).2 D.cells F f1 e.id (Int.natCast_nonneg _) (by exact_mod_cast hT.listed.small e he)).1
  exact ⟨x, by unfold Tri.cell; rw [g.1, x1], x2⟩

/-- One look into a table of a triangle. -/
def Site.look (q : Site) : ℕ := (far tableGood.1).1.unit q.n 0

theorem Slight.look : Slight Site.look := .price _

/-- The price of the birth, for one point. -/
def Parts.birth (P : Parts) (T : Price) (q : Site) : ℕ := BelowHalf.nodeCost q.M q.n * (9 * q.fan + 1) + 5 * q.fan * (P.cell q + q.look + 2) + q.look + lg q.n + 6 + T.unit q.n 0

theorem Slight.node : Slight fun q => BelowHalf.nodeCost q.M q.n := (((Slight.const 8).mul .many).add ((Slight.const 60).mul .log)).le fun _ _ => le_rfl

theorem Parts.birth_slight (P : Parts) (T : Price) : Slight (P.birth T) :=
  (((((Slight.node.mul (((Slight.const 9).mul .fan).add (.const 1))).add (((Slight.const 5).mul .fan).mul ((P.slight.add .look).add (.const 2)))).add .look).add .log).add (.const 6)).add (.price T)

/-- The table of the birth. -/
theorem tri_table (hP : P.Good K V) (hG : Given q Z act s₀ now) : ∃ F, Table.Is 0 (partOf q (Z s₀)).entries.length (triBuildT K q s₀ (Z s₀)).val.cells F ∧ ∀ e ∈ (partOf q (Z s₀)).entries, F e.id = some (cellBuildT K q s₀ e).val := by
  have nx := (BelowHalf.next_eq q.M q.quota q.S ((q.e - q.d).toNat + 1) q.d q.e 0 (Z s₀)).2
  set p := partS q.M q.quota q.S ((q.e - q.d).toNat + 1) q.d q.e 0 (Z s₀) with hp
  have pp : p.val.1 = partOf q (Z s₀) := rfl
  rw [pp, Nat.zero_add] at nx
  obtain ⟨i1, -⟩ := items_spec (partOf q (Z s₀)) []
  rw [List.append_nil] at i1
  obtain ⟨⟨t1, -⟩, -⟩ := tableGood.2 (Cell σs σl) (partOf q (Z s₀)).entries.length 0 (partOf q (Z s₀)).entries.length (Int.natCast_nonneg _) (by omega)
  obtain ⟨F, f1, f2, -, -⟩ := cells_build (K := K) (q := q) (s₀ := s₀) (partOf q (Z s₀)).entries _ _ t1 (tree_facts hG).listed fun e he => (cell_build hP hG he).2
  refine ⟨F, ?_, f2⟩
  have v : (triBuildT K q s₀ (Z s₀)).val.cells = (cellsBuildT K q s₀ (partOf q (Z s₀)).entries (Table.start 0 ((partOf q (Z s₀)).entries.length : ℤ)).val).val := by
    simp only [triBuildT, val_bind, val_pure, ← hp, pp, i1, nx]
  rw [v]; exact f1

/-- **The birth of a triangle.** -/
theorem tri_build (hP : P.Good K V) {T : Price} (hT : TriangleGood T) (hG : Given q Z act s₀ now) : TriIs P K V q Z act s₀ s₀ (triBuildT K q s₀ (Z s₀)).val ∧ (triBuildT K q s₀ (Z s₀)).cost ≤ P.birth T q * ((Z s₀).length + 1) := by
  have tf := tree_facts hG
  have hq := hG.site
  have hh := hG.story.holds le_rfl hG.story.span
  have l := hq.labels
  have g : (Z s₀).length ≤ q.n := hh.size
  have bs : band (Z s₀) q.d q.e = Z s₀ := band_self hh
  have pc := partS_cost (P := q.S) (N := q.n) (B := q.M) (S := q.quota) hq.bins.1 (by have := hq.quota_pos; omega) hh.sorted (fun z hz => (hh.inside z hz).1) hh.size ((q.e - q.d).toNat + 1) q.d q.e 0 (lg q.n) l.2.1 (Nat.lt_succ_self _) tf.deep
  rw [bs] at pc
  have nx := (BelowHalf.next_eq q.M q.quota q.S ((q.e - q.d).toNat + 1) q.d q.e 0 (Z s₀)).2
  set p := partS q.M q.quota q.S ((q.e - q.d).toNat + 1) q.d q.e 0 (Z s₀) with hp
  have pp : p.val.1 = partOf q (Z s₀) := rfl
  rw [pp, Nat.zero_add] at nx
  rw [pp] at pc
  obtain ⟨i1, i2⟩ := items_spec (partOf q (Z s₀)) []
  rw [List.append_nil] at i1
  set N := (partOf q (Z s₀)).entries.length with hN
  obtain ⟨⟨t1, t2⟩, -⟩ := tableGood.2 (Cell σs σl) N 0 N (Int.natCast_nonneg _) (by omega)
  have tl : tableGood.1.unit N 0 ≤ q.look := (far tableGood.1).2 q.n N tf.poly
  have cb := fun e (he : e ∈ (partOf q (Z s₀)).entries) => cell_build hP hG he
  obtain ⟨F, f1, f2, -, f4⟩ := cells_build (K := K) (q := q) (s₀ := s₀) (partOf q (Z s₀)).entries _ _ t1 tf.listed fun e he => (cb e he).2
  obtain ⟨s1, s2⟩ := Shelf.fill_spec (n := q.n) hq.slab.1 hq.slab.2 hh.sorted fun z hz => (hh.inside z hz).1
  obtain ⟨-, -, -, -, b5⟩ := hT q.n (Z s₀) q.a q.b q.d q.e (hG.story.pts s₀ le_rfl hG.story.span).1 hq.slab.1 l.2.1 (by omega) hh.size
  have v : (triBuildT K q s₀ (Z s₀)).val = ⟨s₀, partOf q (Z s₀), (cellsBuildT K q s₀ (partOf q (Z s₀)).entries (Table.start 0 (N : ℤ)).val).val, (Shelf.fill q.a q.b (Z s₀)).val, (triangleT (Z s₀) q.b q.d q.e).val⟩ := by
    simp only [triBuildT, val_bind, val_pure, ← hp, pp, i1, nx]
  have w : (triBuildT K q s₀ (Z s₀)).cost = p.cost + ((itemsT (partOf q (Z s₀)) []).cost + ((Table.start (α := Cell σs σl) 0 (N : ℤ)).cost + ((cellsBuildT K q s₀ (partOf q (Z s₀)).entries (Table.start 0 (N : ℤ)).val).cost + ((Shelf.fill q.a q.b (Z s₀)).cost + ((triangleT (Z s₀) q.b q.d q.e).cost + 0))))) := by
    simp only [triBuildT, cost_bind, cost_pure, ← hp, pp, i1, nx]
  rw [v, w]
  refine ⟨⟨rfl, rfl, rfl, ⟨F, f1, fun e he => ⟨_, f2 e he, (cb e he).1⟩⟩, _, Nat.le_add_right _ _, s1⟩, ?_⟩
  have ma : ((partOf q (Z s₀)).entries.map fun e => e.pts.length).sum ≤ q.fan * (Z s₀).length := by
    refine le_trans (le_of_eq ?_) (tf.mass (Z s₀))
    exact congrArg List.sum (List.map_congr_left fun e he => by rw [(term_in hG he).pts])
  have few := tf.few
  have F1 : lg q.n + 1 ≤ q.fan := by unfold Site.fan; nlinarith [Nat.zero_le (q.many * (lg q.n + 1))]
  unfold Parts.birth
  generalize hc : P.cell q = C at *
  generalize hf : q.fan = f at *
  generalize hd : BelowHalf.nodeCost q.M q.n = d at *
  generalize hu : tableGood.1.unit N 0 = u at *
  generalize hk : q.look = k at *
  generalize hr : T.unit q.n 0 = r at *
  generalize hm : (Z s₀).length = m at *
  have x1 : p.cost ≤ d * ((9 * f + 1) * (m + 1)) := pc.trans (Nat.mul_le_mul_left _ (by
    have : (lg q.n + 1) * m ≤ f * m := Nat.mul_le_mul_right _ F1
    nlinarith))
  have x2 : C * ((partOf q (Z s₀)).entries.map fun e => e.pts.length).sum ≤ C * (f * (m + 1)) := Nat.mul_le_mul_left _ (ma.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  have x3 : N * (C + u + 1) ≤ 4 * f * (m + 1) * (C + k + 1) := Nat.mul_le_mul (by omega) (by omega)
  have x4 := f4.trans (Nat.add_le_add_right (Nat.add_le_add x2 x3) 1)
  have x5 : 4 * f * (m + 1) ≤ 5 * f * (m + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have x6 : (d * (9 * f + 1) + 5 * f * (C + k + 2) + k + lg q.n + 6 + r) * (m + 1) = d * ((9 * f + 1) * (m + 1)) + (C * (f * (m + 1)) + 4 * f * (m + 1) * (C + k + 1)) + (f * k * (m + 1) + 2 * (f * (m + 1)) + 4 * f * (m + 1)) + k * (m + 1) + (lg q.n + 3) * (m + 1) + 3 * (m + 1) + r * (m + 1) := by ring
  have x7 : k ≤ k * (m + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rw [x6]
  have x8 := Nat.zero_le (f * k * (m + 1))
  omega

end RangeLIS.Curve.Little
