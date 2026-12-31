import RangeLIS.Curve.ERightTable

/-!
# E3, first change: one small triangle of the exterior, through its life

**Paper:** `lem:right`.

`QuadIs … now D W`: at the date `now` the triangle `D.tri` is that of B4, and each high term has right selectors (`CellIs`); `W e`: what the events of the selectors of `e` have cost.

* `quad_start`, `quad_rest`, `quad_next`; **`quad_is`**: true along the dates, with the costs of all events.
* **`addGood`**, **`moveGood`**, **`fewGood`**, and together `rightGood`: E2 on every small triangle of the exterior.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Few

open Steps WaveLIS
open RangeLIS.BelowHalf (incidentS incidentS_spec)
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.BelowHalf.Piece (tab_spec Keep)
open RangeLIS.Curve.Little
open RangeLIS.Curve.Rates (SelectorGood)
open DynLIS.CubeOuter (Price lg)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS P PE PF PR : Price} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now last κ : ℕ} {D : Quad σs σl} {W : Item → ℕ}

/-- **A small triangle of the exterior at the date `now`.** -/
structure QuadIs (K : Kit σs σl) (V : Keep σs σl) (q : Site) (Z : ℕ → List Point) (act : ℕ → Act) (s₀ κ now : ℕ) (D : Quad σs σl) (W : Item → ℕ) : Prop where
  part : D.tri.part = partOf q (Z s₀)
  tabs : ∃ FC FE, Table.Is 0 ((partOf q (Z s₀)).entries.length : ℤ) D.tri.cells FC ∧ Table.Is 0 ((partOf q (Z s₀)).entries.length : ℤ) D.fast FE ∧ ∀ e ∈ (partOf q (Z s₀)).entries,
    (e.term.kind = .high → ∃ c E, FC e.id = some (.high c) ∧ FE e.id = some E ∧ CellIs K V q e Z act s₀ κ now c E (W e)) ∧ (e.term.kind ≠ .high → (∃ o, FC e.id = some (.ord o)) ∧ W e = 0)

/-- The numbers of the terms: different, and in the table. -/
theorem ids (q : Site) (Z₀ : List Point) : ((partOf q Z₀).entries.map (·.id)).Nodup ∧ (∀ e ∈ (partOf q Z₀).entries, e.id ≤ (partOf q Z₀).entries.length) ∧
    (BelowHalf.partS q.M q.quota q.S ((q.e - q.d).toNat + 1) q.d q.e 0 Z₀).val.2 = (partOf q Z₀).entries.length := by
  obtain ⟨n1, n2⟩ := BelowHalf.next_eq q.M q.quota q.S ((q.e - q.d).toNat + 1) q.d q.e 0 Z₀
  change (partOf q Z₀).entries.map (·.id) = List.range' 0 (partOf q Z₀).entries.length at n1
  refine ⟨by rw [n1]; exact List.nodup_range', fun e he => ?_, by rw [n2, Nat.zero_add]; rfl⟩
  have := List.mem_map_of_mem (f := fun e : Item => e.id) he
  rw [n1, List.mem_range'_1] at this
  omega

/-! ### The birth -/

/-- The price of the birth of the selectors of a cell, per point. -/
def startPrice (P PL : Price) (q : Site) : ℕ := (40 * lg q.n + 5 + 2 * Log.price₂.1.unit q.n 0 + 4 * (P.unit q.n (PL.unit q.n 0 + 1) + 1)) * (q.M * (q.ws.length + 1))

theorem quad_start (hP : SelectorGood P) (hK : Quick K V PL PS) (hE : EdgeTreeGood PE) (hF : FixedGood PF) (PR : Price) (hG : Given q Z act s₀ now) :
    QuadIs K V q Z act s₀ ((highPrice PL PE PF PR).1.unit q.n 0) s₀ (quadBuildT K q s₀ (Z s₀)).val (fun _ => 0) ∧
      (addT K q s₀ (triBuildT K q s₀ (Z s₀)).val).cost ≤ ((partOf q (Z s₀)).entries.map fun e => startPrice P PL q * (e.pts.length + 1) + (16 * lg q.n + 5)).sum + (3 * (partOf q (Z s₀)).entries.length + 3 * (partOf q (Z s₀)).splits + 8 * lg q.n + 3) := by
  obtain ⟨i1, i2, i3⟩ := ids q (Z s₀)
  have dp := deep hG
  set p := partOf q (Z s₀) with hp
  obtain ⟨c1, -, -⟩ := tab_spec (α := Little.Cell σs σl) (m := p.entries.length)
  obtain ⟨t1, t2, -⟩ := tab_spec (α := Fast) (m := p.entries.length)
  obtain ⟨FC, HC, hC⟩ := cells_build K q s₀ c1 i2 i1
  set C := (cellsBuildT K q s₀ p.entries (Table.start 0 (p.entries.length : ℤ)).val).val with hCd
  obtain ⟨FE, HE, hE', cost⟩ := fasts_build K q s₀ HC t1 i2 i1
  have e1 : (itemsT p []).val = p.entries := by rw [(items_spec p []).1, List.append_nil]
  have b1 : (triBuildT K q s₀ (Z s₀)).val.part = p := by simp only [triBuildT, val_bind, val_pure]; rfl
  have b2 : (triBuildT K q s₀ (Z s₀)).val.cells = C := by
    simp only [triBuildT, val_bind, val_pure, i3]
    change (cellsBuildT K q s₀ (itemsT p []).val _).val = _
    rw [e1]
  have a1 : (addT K q s₀ (triBuildT K q s₀ (Z s₀)).val).val = (fastsT K q s₀ C p.entries (Table.start 0 (p.entries.length : ℤ)).val).val := by
    simp only [addT, val_bind, b1, b2, e1, HC.lo_eq, HC.hi_eq]
  have a2 : (addT K q s₀ (triBuildT K q s₀ (Z s₀)).val).cost = (itemsT p []).cost + ((Table.start (α := Fast) 0 (p.entries.length : ℤ)).cost + (fastsT K q s₀ C p.entries (Table.start 0 (p.entries.length : ℤ)).val).cost) := by
    simp only [addT, cost_bind, b1, b2, e1, HC.lo_eq, HC.hi_eq]
  have high : ∀ e ∈ p.entries, e.term.kind = .high → FC e.id = some (.high (highBuildT K q s₀ e).val) := fun e he hk => by
    rw [hC e he]; simp only [cellBuildT, if_pos (BelowHalf.Kind.isHigh_iff.2 hk), val_bind, val_pure]
  have ord : ∀ e ∈ p.entries, e.term.kind ≠ .high → FC e.id = some (.ord (ordBuildT K q s₀ e).val) := fun e he hk => by
    rw [hC e he]; simp only [cellBuildT, if_neg (mt BelowHalf.Kind.isHigh_iff.1 hk), val_bind, val_pure]
  refine ⟨⟨by simp only [quadBuildT, val_bind, val_pure]; exact b1, FC, FE, ?_, ?_, fun e he => ⟨fun hk => ⟨_, _, high e he hk, hE' e he _ (high e he hk), (cell_start hP hK hE hF PR hG he hk).1⟩, fun hk => ⟨⟨_, ord e he hk⟩, rfl⟩⟩⟩, ?_⟩
  · simp only [quadBuildT, val_bind, val_pure, b2]; exact HC
  · simp only [quadBuildT, val_bind, val_pure, a1]; exact HE
  · rw [a2]
    have i := (items_spec p []).2
    have s : (p.entries.map fun e => ((born K q s₀ e (FC e.id)).map Steps.cost).getD 0 + (2 * lg p.entries.length + 5)).sum ≤ (p.entries.map fun e => startPrice P PL q * (e.pts.length + 1) + (16 * lg q.n + 5)).sum := by
      refine List.sum_le_sum fun e he => Nat.add_le_add ?_ (by omega)
      by_cases hk : e.term.kind = .high
      · rw [high e he hk]
        exact (cell_start hP hK hE hF PR hG he hk).2
      · rw [ord e he hk]; exact Nat.zero_le _
    omega

/-! ### A date without an event -/

theorem quad_rest (h : QuadIs K V q Z act s₀ κ now D W) (h0 : act now = none) : QuadIs K V q Z act s₀ κ (now + 1) D W := by
  obtain ⟨p, FC, FE, a, b, c⟩ := h
  refine ⟨p, FC, FE, a, b, fun e he => ⟨fun hk => ?_, (c e he).2⟩⟩
  obtain ⟨x, E, x1, x2, x3⟩ := (c e he).1 hk
  exact ⟨x, E, x1, x2, cell_rest x3 (by simp only [evT, h0])⟩

/-! ### An event -/

/-- What an event costs the selectors beside their own work. -/
def rim (q : Site) : ℕ := 2 * (q.many + 1) * lg q.n + 4 + (q.many * lg q.n + 1) * (3 * Log.price₂.1.unit q.n 0 + 24 * lg q.n + 7)

theorem quad_next (hK : Quick K V PL PS) (hE : EdgeTreeGood PE) (hR : RectGood PR) (hG : Given q Z act s₀ last) (hn : now < last) (h : QuadIs K V q Z act s₀ ((highPrice PL PE PF PR).1.unit q.n 0) now D W) {a : Bool × Point} (ha : act now = some a) :
    let D' := (quadEventT K q (now + 1) a.1 a.2 D).val
    ∃ W', QuadIs K V q Z act s₀ ((highPrice PL PE PF PR).1.unit q.n 0) (now + 1) D' W' ∧ D'.tri = (triEventT K q (now + 1) a.1 a.2 D.tri).val ∧
      (moveT K q (now + 1) a.2 D'.tri D.fast).cost + ((partOf q (Z s₀)).entries.map W).sum ≤ rim q + ((partOf q (Z s₀)).entries.map W').sum := by
  intro D'
  obtain ⟨i1, i2, i3⟩ := ids q (Z s₀)
  have dp := deep hG
  obtain ⟨hp, FC, FE, HC, HE, hc⟩ := h
  obtain ⟨n1, n2, n3⟩ := incidentS_spec (partOf_spec hG) a.2.2 (fit_two hG.site)
  set p := partOf q (Z s₀) with hpd
  set I := (incidentS a.2.2 p).val with hI
  have sub : ∀ e ∈ I, e ∈ p.entries ∧ e.term.Sees a.2.2 := fun e he => by
    rw [n1, List.mem_filter] at he; exact ⟨he.1, of_decide_eq_true he.2⟩
  have j1 : (I.map (·.id)).Nodup := by rw [n1]; exact i1.sublist (List.filter_sublist.map _)
  have j2 : ∀ e ∈ I, e.id ≤ p.entries.length := fun e he => i2 e (sub e he).1
  obtain ⟨FC', HC', hC1, hC2⟩ := cells_event K q (now + 1) a.1 a.2 HC j2 j1
  obtain ⟨FE', HE', hE1, hE2, cost⟩ := fasts_event K q (now + 1) HC' HE j2 j1
  have d1 : D'.tri = (triEventT K q (now + 1) a.1 a.2 D.tri).val := by simp only [D', quadEventT, val_bind, val_pure]
  have d2 : D'.tri.part = p := by rw [d1]; simp only [triEventT, val_bind, val_pure, hp]
  have d3 : D'.tri.cells = (cellsEventT K q (now + 1) a.1 a.2 I D.tri.cells).val := by rw [d1]; simp only [triEventT, val_bind, val_pure, hp]; rfl
  have d4 : D'.fast = (fastsEventT K q (now + 1) D'.tri.cells I D.fast).val := by
    have : D'.fast = (moveT K q (now + 1) a.2 D'.tri D.fast).val := by simp only [D', quadEventT, val_bind, val_pure]
    rw [this]; simp only [moveT, val_bind, d2]; rfl
  have d5 : (moveT K q (now + 1) a.2 D'.tri D.fast).cost = (incidentS a.2.2 p).cost + (fastsEventT K q (now + 1) D'.tri.cells I D.fast).cost := by simp only [moveT, cost_bind, d2]; rfl
  -- the work of each term
  have step : ∀ e ∈ p.entries, ∃ w, ((e.term.kind = .high → ∃ c E, FC' e.id = some (.high c) ∧ FE' e.id = some E ∧ CellIs K V q e Z act s₀ ((highPrice PL PE PF PR).1.unit q.n 0) (now + 1) c E (W e + w)) ∧
      (e.term.kind ≠ .high → (∃ o, FC' e.id = some (.ord o)) ∧ W e + w = 0)) ∧ (e ∈ I → ((moved K q (now + 1) (FC' e.id) (FE e.id)).map Steps.cost).getD 0 ≤ 3 * Log.price₂.1.unit q.n 0 + w) := fun e he => by
    obtain ⟨c1, c2⟩ := hc e he
    by_cases hs : e.term.Sees a.2.2
    · have hi : e ∈ I := by rw [n1]; exact List.mem_filter.2 ⟨he, decide_eq_true hs⟩
      by_cases hk : e.term.kind = .high
      · obtain ⟨c, E, x1, x2, x3⟩ := c1 hk
        obtain ⟨w, y1, y2⟩ := cell_next hK hE hR hG he hn x3 ha hs
        have x1' : FC' e.id = some (.high (highEventT K q (now + 1) a.1 a.2 c).val) := by rw [hC1 e hi, x1]; simp only [Option.map_some, cellEventT, val_bind, val_pure]
        exact ⟨w, ⟨fun _ => ⟨_, _, x1', hE1 e hi _ _ x1' x2, y1⟩, fun h => absurd hk h⟩, fun _ => by rw [x1', x2]; exact y2⟩
      · obtain ⟨⟨o, x1⟩, x2⟩ := c2 hk
        have x1' : FC' e.id = some (.ord (ordEventT K q (now + 1) a.1 a.2 o).val) := by rw [hC1 e hi, x1]; simp only [Option.map_some, cellEventT, val_bind, val_pure]
        exact ⟨0, ⟨fun h => absurd h hk, fun _ => ⟨⟨_, x1'⟩, x2⟩⟩, fun _ => by rw [x1']; exact Nat.zero_le _⟩
    · have ni : e ∉ I := fun h => hs (sub e h).2
      have off : ∀ e' ∈ I, (e'.id : ℤ) ≠ e.id := fun e' h' h => ni (by
        have := List.inj_on_of_nodup_map i1 (sub e' h').1 he (Int.natCast_inj.1 h)
        exact this ▸ h')
      refine ⟨0, ⟨fun hk => ?_, fun hk => ?_⟩, fun h => absurd h ni⟩ <;> rw [hC2 _ off]
      · obtain ⟨c, E, x1, x2, x3⟩ := c1 hk
        exact ⟨c, E, x1, by rw [hE2 _ off]; exact x2, cell_rest x3 (by simp only [evT, ha, if_neg hs])⟩
      · exact c2 hk
  choose! w hw using step
  refine ⟨fun e => W e + w e, ⟨d2, FC', FE', by rw [d3]; exact HC', by rw [d4, d3]; exact HE', fun e he => (hw e he).1⟩, d1, ?_⟩
  rw [d5, List.sum_map_add]
  rw [← d3] at cost
  have s1 : (I.map fun e => ((moved K q (now + 1) (FC' e.id) (FE e.id)).map Steps.cost).getD 0 + (3 * lg p.entries.length + 7)).sum ≤ (I.map w).sum + I.length * (3 * Log.price₂.1.unit q.n 0 + 24 * lg q.n + 7) := by
    have : (I.map fun e => ((moved K q (now + 1) (FC' e.id) (FE e.id)).map Steps.cost).getD 0 + (3 * lg p.entries.length + 7)).sum ≤ (I.map fun e => w e + (3 * Log.price₂.1.unit q.n 0 + 24 * lg q.n + 7)).sum :=
      List.sum_le_sum fun e he => by have := (hw e (sub e he).1).2 he; omega
    refine this.trans ?_
    rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul]
  have s2 : (I.map w).sum ≤ (p.entries.map w).sum := by
    rw [n1]; exact (List.filter_sublist.map w).sum_le_sum fun _ _ => Nat.zero_le _
  have s3 := Nat.mul_le_mul_right (3 * Log.price₂.1.unit q.n 0 + 24 * lg q.n + 7) n2
  have s4 := cost.trans (Nat.add_le_add_right s1 1)
  unfold rim
  omega

end RangeLIS.Curve.Few
