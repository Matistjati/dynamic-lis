module

public import RangeLIS.BelowHalf.SelTwo
public import RangeLIS.BelowHalf.SelGridRows

/-!
# Part 4, the shared cold selector: the three matrices of the grid

* `edges_does`: the heights of the points, sorted; at most one for each point.
* `column_runs`: two starts of one column without such a height between them have equal rows, so these heights begin the runs.
* **`shortSel`**: short rows. **`legSel`**: both legs of a layer, with the extreme sites through all marks.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Sel

open Steps Ord WaveLIS
open DynLIS.CubeOuter (lg Price)
open DynLIS.CubeOuter.O2 (byKey sort_keyed msort_steps)
open DynLIS.CubeBlock.K3 (first first_iff first_range first_cost_le Cheap one_le_lg)

variable {Z : List Point} {J : ℤ → Prop} {t mk : ℤ → Point} {a b v : ℤ} {n κ : ℕ}

/-! ### The beginnings of the runs -/

theorem edges_does (hZ : Sorted Z) (hd : (Z.map Prod.snd).Nodup) (hn : Z.length ≤ n) (s0 s1 : ℤ) : (edges s0 s1 Z).val.Pairwise (· < ·) ∧
    (∀ e, e ∈ (edges s0 s1 Z).val ↔ (s0 < e ∧ e ≤ s1) ∧ ∃ r ∈ Z, r.2 = e) ∧ (edges s0 s1 Z).val.length ≤ Z.length ∧
    (edges s0 s1 Z).cost ≤ (4 * lg n + 5) * (Z.length + 1) := by
  have nd : Z.Nodup := hd.of_map
  simp only [edges, val_bind, val_filterL, val_lenL, val_ofPair, val_mapL, cost_bind, cost_filterL, cost_lenL, cost_ofPair, cost_mapL]
  have hW : (Z.filter fun z => decide (s0 < z.2 ∧ z.2 ≤ s1)).length ≤ Z.length := List.length_filter_le ..
  have memW : ∀ r, r ∈ (Z.filter fun z => decide (s0 < z.2 ∧ z.2 ≤ s1)) ↔ r ∈ Z ∧ s0 < r.2 ∧ r.2 ≤ s1 := fun r => by rw [List.mem_filter, decide_eq_true_eq]
  have ndW : ((Z.filter fun z => decide (s0 < z.2 ∧ z.2 ≤ s1)).map Prod.snd).Nodup := hd.sublist (List.filter_sublist.map _)
  generalize (Z.filter fun z => decide (s0 < z.2 ∧ z.2 ≤ s1)) = W at *
  have key := sort_keyed ndW.of_map le_rfl
  have perm := RangeLIS.msort_perm byKey W.length W
  have cost := msort_steps byKey W.length W (hW.trans hn)
  have ndK := (perm.map Prod.snd).nodup_iff.2 ndW
  have len := perm.length_eq
  have memK := fun r => perm.mem_iff (a := r)
  generalize msort byKey W.length W = K at *
  refine ⟨?_, fun e => ?_, by rw [List.length_map]; omega, ?_⟩
  · rw [List.pairwise_map]
    refine (key.and (List.pairwise_map.1 ndK)).imp fun {p q} h => ?_
    have := h.1; have := h.2
    unfold DynLIS.CubeOuter.O2.KeyLt at *; omega
  · rw [List.mem_map]
    constructor
    · rintro ⟨r, hr, rfl⟩; have := (memW r).1 ((memK r).1 hr); exact ⟨this.2, r, this.1, rfl⟩
    · rintro ⟨h, r, hr, rfl⟩; exact ⟨r, (memK r).2 ((memW r).2 ⟨hr, h⟩), rfl⟩
  · have : 4 * lg n * W.length ≤ 4 * lg n * Z.length := Nat.mul_le_mul_left _ hW
    have e : (4 * lg n + 5) * (Z.length + 1) = 4 * lg n * Z.length + 4 * lg n + 5 * Z.length + 5 := by ring
    omega

theorem column_runs (hZ : Sorted Z) (hd : (Z.map Prod.snd).Nodup) {B : Frame} {F : PMat} {lo : ℤ → ℤ} (hF : Names B.n0 B.n1 B.s0 B.s1 F lo) :
    Runs B F (gridMat Z (fun z => B.s0 ≤ z ∧ z ≤ B.s1) J (fun z => (a, z)) t) (edges B.s0 B.s1 Z).val := by
  obtain ⟨h1, h2, -, -⟩ := edges_does hZ hd le_rfl B.s0 B.s1
  refine ⟨h1, fun e he => ((h2 e).1 he).1, fun z x h h' h'' => column_same hZ a (fun r hr e => h ((h2 _).2 ⟨?_, r, hr, e⟩)) _, fun i z _ h h' => hF.rise i z h h'⟩
  have := h'.1.1; have := h''.1.1; omega

/-! ### Short rows -/

theorem short_family (hZ : Sorted Z) (hab : a ≤ b) {B : Frame} {F : PMat} {lo : ℤ → ℤ} (hF : Names B.n0 B.n1 B.s0 B.s1 F lo) :
    Family B F (Store.part Z a b B.s0 B.s1 v B.x1) lo (max v) where
  okF := hF.ok
  okM z x := by
    simp only [Store.part, gridMat, Prod.mk_le_mk]
    constructor
    · rintro ⟨⟨h1, h2⟩, -, h3⟩; exact ⟨h1, by omega, h2.2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega, h3⟩, hab, by omega⟩
  lo_mono := hF.mono
  ad_mono z w _ h _ := by omega
  incF := hF.inc
  incM := gridMat_inc hZ (column_nw a _) (column_nw b _)

/-- **Short rows.** -/
def shortSel : {P // ShortSel P} := by
  obtain ⟨P₁, h₁⟩ := selGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => (4 * lg n + 5) + 2 * P₁.unit n κ := by cheap
  have hP' : ∀ n κ, (4 * lg n + 5) + 2 * P₁.unit n κ ≤ P.unit n κ := hP
  refine ⟨P, fun n κ Z a b v B F lo wt low H hZ hd hab hn hB hF hr hH => ?_⟩
  have hp := hP' n κ
  obtain ⟨e1, e2, e3, e4⟩ := edges_does hZ hd hn B.s0 B.s1
  have R : (shortSrc wt low H v).Reads κ B F (Store.part Z a b B.s0 B.s1 v B.x1) lo (max v) := ⟨hr.1, hH, hr.2, fun z _ _ => ⟨rfl, Nat.zero_le _⟩⟩
  obtain ⟨c, r⟩ := h₁ n κ B _ F _ lo (max v) (edges B.s0 B.s1 Z).val (edgeCount Z) (short_family hZ hab hF) hB R (column_runs hZ hd hF) (column_osc hZ _ _ a _)
  simp only [buildShort, val_bind, cost_bind]
  refine ⟨?_, fun i x l h i1 i2 hx => ?_⟩
  · have s := column_sum Z B.s0 B.s1
    generalize ∑ z ∈ Finset.Ico B.s0 B.s1, edgeCount Z z = O at *
    calc _ ≤ (4 * lg n + 5) * (Z.length + 1) + P₁.unit n κ * (2 * (Z.length + 1)) := Nat.add_le_add e4 (c.trans (Nat.mul_le_mul_left _ (by omega)))
      _ = ((4 * lg n + 5) + 2 * P₁.unit n κ) * (Z.length + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hp
  · have := r i x l h i1 i2 hx
    exact ⟨⟨this.1.1, this.1.2.trans (by omega)⟩, this.2.1, this.2.2.trans (by omega)⟩

/-! ### Both legs -/

/-- `up z`, the first mark at or above the height `z`. -/
theorem up_does {B : Frame2} (hm : Marks a b B.p0 B.p1 mk) (hp : B.p0 ≤ B.p1) (hn : B.p1 - B.p0 ≤ n) {h : ℤ → Steps ℤ}
    (hh : ∀ p, B.p0 ≤ p → p ≤ B.p1 → (h p).val = (mk p).2 ∧ (h p).cost ≤ κ) (z : ℤ) : let f := first B.p0 B.p1 fun p => do let y ← h p; return decide (z ≤ y)
    (B.p0 ≤ f.val ∧ f.val ≤ B.p1 + 1) ∧ (∀ p, B.p0 ≤ p → p ≤ B.p1 → (z ≤ (mk p).2 ↔ f.val ≤ p)) ∧ f.cost ≤ lg n * (κ + 1) + 1 := by
  refine ⟨first_range _ (by omega), fun p h1 h2 => ?_, first_cost_le hn fun p h1 h2 => by simpa using (hh p h1 h2).2⟩
  rw [← first_iff (fun p q h1 h2 h3 h' => ?_) h1 h2]
  · simp only [val_bind, val_pure, decide_eq_true_eq, (hh p h1 h2).1]
  · simp only [val_bind, val_pure, decide_eq_true_eq, (hh p h1 (h2.trans h3)).1, (hh q (h1.trans h2) h3).1] at h' ⊢
    exact h'.trans (hm.nw p q ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2).2

/-- The first mark at the height `z` or above. -/
def upTo (B : Frame2) (h : ℤ → Steps ℤ) (z : ℤ) : ℤ := (first B.p0 B.p1 fun p => do let y ← h p; return decide (z ≤ y)).val

/-- The readers of the heights are right. -/
def HighReads (B : Frame2) (mk : ℤ → Point) (h : ℤ → Steps ℤ) (κ : ℕ) : Prop := ∀ p, B.p0 ≤ p → p ≤ B.p1 → (h p).val = (mk p).2 ∧ (h p).cost ≤ κ

/-- Sites to marks. -/
theorem leg_family (hZ : Sorted Z) {B : Frame2} {F : PMat} {lo : ℤ → ℤ} (hm : Marks a b B.p0 B.p1 mk) (hp : B.p0 ≤ B.p1) (hF : Names B.n0 B.n1 B.s0 B.s1 F lo)
    {h : ℤ → Steps ℤ} (hh : HighReads B mk h κ) : Family B.one F (legA Z a B.s0 B.s1 B.p0 B.p1 mk) lo (upTo B h) := by
  have U := up_does (n := (B.p1 - B.p0).toNat) hm hp (by omega) hh
  exact {
    okF := hF.ok
    okM := fun z p => by
      simp only [legA, gridMat, Prod.le_def, Frame2.one]
      constructor
      · rintro ⟨⟨h1, h2⟩, -, h3⟩; exact ⟨h1, ((U z).2.1 p h2.1 h2.2).1 h3, h2.2⟩
      · rintro ⟨h1, h2, h3⟩
        have h4 : B.p0 ≤ p := (U z).1.1.trans h2
        exact ⟨⟨h1, h4, h3⟩, (hm.col p h4 h3).1, ((U z).2.1 p h4 h3).2 h2⟩
    lo_mono := hF.mono
    ad_mono := fun z w _ hzw _ => by
      by_contra h'
      have w1 := (U w).1; have z1 := (U z).1
      have := ((U w).2.1 (upTo B h w) w1.1 (by simp only [upTo] at h' ⊢; omega)).2 le_rfl
      exact h' (((U z).2.1 (upTo B h w) w1.1 (by simp only [upTo] at h' ⊢; omega)).1 (hzw.trans this))
    incF := hF.inc
    incM := gridMat_inc hZ (column_nw a _) hm.nw }

/-- Marks to terminals. -/
theorem leg_family2 (hZ : Sorted Z) {B : Frame2} (hm : Marks a b B.p0 B.p1 mk) : Family2 B (legB Z b B.p0 B.p1 v B.x1 mk) fun p => max v (mk p).2 where
  okM p x := by
    simp only [legB, gridMat, Prod.le_def]
    constructor
    · rintro ⟨⟨h1, h2⟩, -, h3⟩; exact ⟨h1, by omega, h2.2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega, h3⟩, (hm.col p h1.1 h1.2).2, by omega⟩
  ad_mono p q h1 h2 h3 := by have := (hm.nw p q ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2).2; omega
  incM := gridMat_inc hZ hm.nw (column_nw b _)

/-- The readers of a layer. -/
theorem leg_reads {B : Frame2} {F : PMat} {lo : ℤ → ℤ} {wt : ℤ → ℤ → Steps ℤ} {low : ℤ → Steps ℤ} {RA RB : ℤ → ℤ → Steps ℤ} {h : ℤ → Steps ℤ} (hm : Marks a b B.p0 B.p1 mk)
    (hp : B.p0 ≤ B.p1) (hn : B.p1 - B.p0 ≤ n) (hr : NameReads wt low κ B.n0 B.n1 F lo) (hA : MatReads RA κ (legA Z a B.s0 B.s1 B.p0 B.p1 mk))
    (hB : MatReads RB κ (legB Z b B.p0 B.p1 v B.x1 mk)) (hh : HighReads B mk h κ) : (legSrc wt low RA RB h B.p0 B.p1 v).Reads (lg n * (κ + 1) + 1) B F
      (legA Z a B.s0 B.s1 B.p0 B.p1 mk) (legB Z b B.p0 B.p1 v B.x1 mk) lo (upTo B h) fun p => max v (mk p).2 := by
  have U := up_does hm hp hn hh
  have hκ : κ ≤ lg n * (κ + 1) + 1 := by have := one_le_lg n; nlinarith
  exact {
    one := ⟨fun i z hz => (hr.1 i z hz).imp id hκ.trans', fun z p hz => (hA z p hz).imp id hκ.trans', fun i i1 i2 => (hr.2 i i1 i2).imp id hκ.trans',
      fun z _ _ => ⟨rfl, (U z).2.2⟩⟩
    M := fun p x hx => (hB p x hx).imp id hκ.trans'
    adm := fun p h1 h2 => by
      obtain ⟨c, d⟩ := hh p h1 h2
      simp only [legSrc, val_bind, val_pure, cost_bind, cost_pure, c]
      exact ⟨trivial, by omega⟩ }

/-- **Both legs of a layer.** -/
def legSel : {P // LegSel P} := by
  obtain ⟨P₂, h₂⟩ := twoGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => (4 * lg n + 5) + 5 * P₂.unit n (lg n * (κ + 1) + 1) := by cheap
  have hP' : ∀ n κ, (4 * lg n + 5) + 5 * P₂.unit n (lg n * (κ + 1) + 1) ≤ P.unit n κ := hP
  refine ⟨P, fun n κ Z a b v B mk F lo wt low RA RB h hZ hd hn hm ⟨n1, ⟨s1, s2⟩, ⟨p1, p2⟩, x1⟩ hF hr hA hB hh C D hC hD => ?_⟩
  have hp := hP' n κ
  obtain ⟨e1, e2, e3, e4⟩ := edges_does hZ hd hn B.s0 B.s1
  have U := up_does hm p1 p2 hh
  have H := leg_family hZ hm p1 hF hh
  have H2 := leg_family2 (v := v) hZ hm
  have R := leg_reads (Z := Z) (v := v) hm p1 p2 hr hA hB hh
  obtain ⟨c, r, q⟩ := h₂ n (lg n * (κ + 1) + 1) B _ F _ _ C D lo _ _ (edges B.s0 B.s1 Z).val (edgeCount Z) (fun p => colCount Z mk p + rowCount Z mk p) H H2
    ⟨n1, s1, s2, by have : B.p0 ≤ upTo B h B.s0 := (U B.s0).1.1; simp only [Frame2.one]; omega⟩ ⟨n1, p1, p2, by simp only [Frame2.two]; omega⟩ (fun z _ _ => (U z).1) R
    (column_runs (B := B.one) hZ hd hF) (column_osc hZ _ _ a _) (marks_osc hZ hm) hC hD
  have hR : ∀ {S : Src} {B' : Frame} {T : Tree} {F M : PMat} {k k' : ℕ}, k ≤ k' → Right S B' T F M k → Right S B' T F M k' := fun hk h i x a b i1 i2 hx =>
    have := h i x a b i1 i2 hx; ⟨⟨this.1.1, this.1.2.trans hk⟩, this.2.1, this.2.2.trans hk⟩
  simp only [buildLegs, val_bind, cost_bind]
  refine ⟨?_, ⟨hR (by omega) r.1, hR (by omega) r.2⟩, fun i x i1 i2 hx => (q i x i1 i2 hx).imp id fun h => h.trans (by omega)⟩
  have s := column_sum Z B.s0 B.s1
  have s' := marks_sum Z hm
  generalize ∑ z ∈ Finset.Ico B.s0 B.s1, edgeCount Z z = O at *
  generalize ∑ p ∈ Finset.Ico B.p0 B.p1, (colCount Z mk p + rowCount Z mk p) = O' at *
  generalize (B.p1 - B.p0).toNat = m at *
  calc _ ≤ (4 * lg n + 5) * (Z.length + m + 1) + P₂.unit n (lg n * (κ + 1) + 1) * (5 * (Z.length + m + 1)) :=
        Nat.add_le_add (e4.trans (Nat.mul_le_mul_left _ (by omega))) (c.trans (Nat.mul_le_mul_left _ (by omega)))
    _ = ((4 * lg n + 5) + 5 * P₂.unit n (lg n * (κ + 1) + 1)) * (Z.length + m + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hp

end RangeLIS.BelowHalf.Sel
