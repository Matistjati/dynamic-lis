module

public import RangeLIS.CubeBlock.StripStatic

/-!
# From cells to the stored kernels, and the static tree (`kerB_spec`, `buildT_spec`)

`fill` stores each cell of a kernel with a label of a point, minus the cell the row has without points (`twin`). By `PatchHyp.diff_rows` for
the whole grid as the box the store then holds the difference of the two matrices (`fill_holds`). A node with `m ≥ 1` points costs `m` units `cBuild`,
and the points of the nodes with ranges of equal length are disjoint, so the tree costs `m (i + 1)` units and one step (`buildT_spec`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K6

open DynLIS.CubeOuter RangeLIS RangeLIS.Steps WaveLIS DirectLIS

variable {X Y : ℤ} {P Q P' Q' : ℤ → ℤ} {κ n B : ℕ} {z : Point} {p q : Eye} {Z : Grid} {l r : ℤ} {L : Finset (Bool × ℤ)} {cs : Cells}
variable {δ : Type} {O : DomOps δ} {invD : ℕ → δ → (ℤ → ℤ → ℤ) → Prop} {D : Price}

/-! ### Only the vertices of a cut matter -/

theorem mat_congr (hZ : InGrid X Y Z) (hP : ∀ s, IsV X Y s → P s = P' s) (hQ : ∀ s, IsV X Y s → Q s = Q' s) {s t : ℤ} (hs : IsV X Y s)
    (ht : IsV X Y t) : mat P Q Z s t = mat P' Q' Z s t := by
  have b : between P Q Z = between P' Q' Z := by
    unfold between
    refine List.filter_congr fun z hz => ?_
    have := K1.InGrid.diag hZ hz
    rw [decide_eq_decide]; unfold Past
    rw [hP _ ⟨this.1.le, this.2.le⟩, hQ _ ⟨this.1.le, this.2.le⟩]
  unfold mat vertex
  rw [b, hP s hs, hQ t ht]

theorem HasCells.congr (h : HasCells X Y L P Q Z cs) (hZ : InGrid X Y Z) (hP : ∀ s, IsV X Y s → P s = P' s) (hQ : ∀ s, IsV X Y s → Q s = Q' s) :
    HasCells X Y L P' Q' Z cs := by
  refine ⟨h.1, fun e c => (h.2 e c).trans ?_⟩
  have key : ∀ e c, IsE X Y e → IsE X Y c → label P e = label P' e ∧ raw (mat P Q Z) e c = raw (mat P' Q' Z) e c := by
    intro e c he hc
    unfold IsE at he hc
    have e0 : IsV X Y e := ⟨he.1, he.2.le⟩
    have e1 : IsV X Y (e + 1) := ⟨by omega, he.2⟩
    have c0 : IsV X Y c := ⟨hc.1, hc.2.le⟩
    have c1 : IsV X Y (c + 1) := ⟨by omega, hc.2⟩
    refine ⟨by unfold label; rw [hP e e0, hP (e + 1) e1], ?_⟩
    unfold raw
    rw [mat_congr hZ hP hQ e1 c1, mat_congr hZ hP hQ e0 c0, mat_congr hZ hP hQ e0 c1, mat_congr hZ hP hQ e1 c0]
  unfold K1.Cell
  constructor
  · rintro ⟨a, b, c', d⟩; have k := key e c a b; exact ⟨a, b, k.1 ▸ c', k.2 ▸ d⟩
  · rintro ⟨a, b, c', d⟩; have k := key e c a b; exact ⟨a, b, k.1 ▸ c', k.2 ▸ d⟩

/-- The build on all positions gives the cells of the strip. -/
theorem stat_cells (hP : IsCut X Y P) (hQ : IsCut X Y Q) (PQ : Under X Y P Q) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hn : X + Y ≤ n) (hp : Reads P p κ)
    (hq : Reads Q q κ) (hB : X + Y ≤ 2 ^ B) (hB' : B ≤ lg n) (hZ : InGrid X Y Z) (wi : ∀ z ∈ Z, Past P z ∧ ¬ Past Q z) :
    IsCells X Y P Q Z (stat B X Y p q 0 X Z).val ∧ (stat B X Y p q 0 X Z).val.length = 2 * Z.length ∧
      (stat B X Y p q 0 X Z).cost ≤ cStat n κ * (Z.length * (lg n + 1) + 1) := by
  have pow : (n : ℤ) ≤ 2 ^ lg n := by have := K3.lt_two_pow_lg n; exact_mod_cast (by omega : n ≤ 2 ^ lg n)
  obtain ⟨a, b, c⟩ := stat_spec hP hQ hX hY hn hp hq hB hB' (lg n) 0 X Z (by omega) hZ fun z hz => by
    have := hZ.box z hz; exact ⟨wi z hz, by omega, this.2.1⟩
  exact ⟨HasCells.congr a hZ (fun s hs => K1.middle_first hP hs) (fun s hs => K1.middle_last hQ PQ hs), b, c⟩

/-! ### Filling the store -/

def cFill (D : Price) (n κ : ℕ) : ℕ := 1 + (2 * κ + cEdge n κ) + 2 * D.unit n 0

theorem fill_spec (hO : DomGood O invD D) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hn : X + Y ≤ n) (hp : Reads P p κ)
    (hq : Reads Q q κ) : ∀ (cs : Cells) (w : δ) (F : ℤ → ℤ → ℤ), invD n w F → (∀ x ∈ cs, IsE X Y x.1 ∧ IsE X Y x.2) →
      invD n (fill O X Y p q cs w).val (fun s t => F s t + (cs.map fun x => ind x.1 x.2 s t - ind x.1 (twin X Y p q x.1).val s t).sum) ∧
        (fill O X Y p q cs w).cost ≤ cFill D n κ * cs.length + 1 := by
  intro cs
  induction cs with
  | nil => intro w F hw _; exact ⟨by simpa [fill] using hw, by simp [fill]⟩
  | cons x cs ih =>
    intro w F hw hc
    obtain ⟨h1, h2⟩ := hc x (by simp)
    obtain ⟨t1, -, t3⟩ := twin_spec hP hQ hX hY hn hp hq h1
    have fit : ∀ e, IsE X Y e → Fit n e := fun e he => ⟨by have := he.1; omega, by have := he.2; omega⟩
    obtain ⟨i1, c1⟩ := ((hO n).2 w F hw).1 x.1 x.2 1 (fit _ h1) (fit _ h2)
    obtain ⟨i2, c2⟩ := ((hO n).2 _ _ i1).1 x.1 (twin X Y p q x.1).val (-1) (fit _ h1) (fit _ t1)
    obtain ⟨i3, c3⟩ := ih _ _ i2 fun y hy => hc y (by simp [hy])
    refine ⟨?_, ?_⟩
    · have e : (fun s t => F s t + ((x :: cs).map fun x => ind x.1 x.2 s t - ind x.1 (twin X Y p q x.1).val s t).sum) = fun s t =>
          F s t + (if x.1 < s ∧ x.2 < t then 1 else 0) + (if x.1 < s ∧ (twin X Y p q x.1).val < t then -1 else 0) +
            (cs.map fun x => ind x.1 x.2 s t - ind x.1 (twin X Y p q x.1).val s t).sum := by
        funext s t
        simp only [List.map_cons, List.sum_cons, ind]
        split_ifs <;> ring
      rw [e]; exact i3
    · simp only [fill, cost_bind, cost_tick, List.length_cons]
      rw [Nat.mul_succ]; unfold cFill at *; omega

theorem mat_side (hP : IsCut X Y P) (hQ : IsCut X Y Q) (Z Z' : Grid) {s t : ℤ} (hs : IsV X Y s) (ht : IsV X Y t)
    (h : ¬ (-X + 1 ≤ s ∧ s ≤ Y - 1 ∧ -X + 1 ≤ t ∧ t ≤ Y - 1)) : mat P Q Z s t = mat P Q Z' s t := by
  rw [K1.mat_eq, K1.mat_eq]
  have := hs.1; have := hs.2; have := ht.1; have := ht.2
  have c : s = -X ∨ s = Y ∨ t = -X ∨ t = Y := by omega
  rcases c with g | g | g | g <;> subst g
  · rw [K1.side_bottom hP hQ ht, K1.side_bottom hP hQ ht]
  · rw [K1.side_top hP hQ ht, K1.side_top hP hQ ht]
  · rw [K1.side_left hP hQ hs, K1.side_left hP hQ hs]
  · rw [K1.side_right hP hQ hs, K1.side_right hP hQ hs]

/-- **The filled store holds the kernel.** -/
theorem fill_holds (hO : DomGood O invD D) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (PQ : Under X Y P Q) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hn : X + Y ≤ n)
    (hp : Reads P p κ) (hq : Reads Q q κ) (hZ : InGrid X Y Z) (hc : IsCells X Y P Q Z cs) :
    Holds invD n X Y (mat P Q Z) (mat P Q []) (fill O X Y p q cs (O.empty n).val).val ∧
      (fill O X Y p q cs (O.empty n).val).cost ≤ cFill D n κ * cs.length + 1 := by
  obtain ⟨i, c⟩ := fill_spec hO hP hQ hX hY hn hp hq cs _ _ (hO n).1.1 fun x hx => by
    have := (hc.2 x.1 x.2).1 hx; exact ⟨this.1, this.2.1⟩
  refine ⟨⟨_, i, fun s t hs ht => ?_⟩, c⟩
  rw [zero_add]
  rcases Z.eq_nil_or_concat with rfl | ⟨W, z, eZ⟩
  · have : cs = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by have := ((hc.2 x.1 x.2).1 hx).2.2.1; simp [labels] at this
    rw [this]; simp
  · have bz := hZ.box z (by rw [eZ]; simp)
    have h0 : InGrid X Y [] := ⟨List.Pairwise.nil, List.nodup_nil, by simp⟩
    have u := unitStmt X Y P Q Z hZ hP hQ PQ
    have u0 := unitStmt X Y P Q [] h0 hP hQ PQ
    obtain ⟨σ, hσ⟩ := exists_col u.1 u.2.1
    obtain ⟨σ₀, h₀⟩ := exists_col u0.1 u0.2.1
    have tw : ∀ e, IsE X Y e → (twin X Y p q e).val = σ₀ e := fun e he => by
      obtain ⟨t1, t2, -⟩ := twin_spec hP hQ hX hY hn hp hq he
      refine h₀.eq_of_raw he t1 ?_
      rw [labelStmt X Y P Q [] e _ h0 hP hQ PQ he t1 (Or.inl (by simp [labels, between])), ite_eq_left t2]
    have H : PatchHyp X Y (mat P Q []) (mat P Q Z) σ₀ σ (-X + 1) (Y - 1) (-X + 1) (Y - 1) :=
      ⟨h₀, hσ, by omega, by omega, fun s t hs ht g => mat_side hP hQ _ _ hs ht g⟩
    have col : ∀ x ∈ cs, IsE X Y x.1 ∧ x.2 = σ x.1 := fun x hx => by
      have := (hc.2 x.1 x.2).1 hx; exact ⟨this.1, hσ.eq_of_raw this.1 this.2.1 this.2.2.2⟩
    have d := H.diff_rows (L := cs.map Prod.fst) (List.Nodup.map_on (fun x hx y hy e => Prod.ext e (by rw [(col x hx).2, (col y hy).2, e])) hc.1)
      (fun e he => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he; exact (col x hx).1)
      (fun e he no => by
        have free : label P e ∉ labels Z := fun g => no (List.mem_map.2 ⟨(e, σ e), (hc.2 _ _).2
          ⟨he, hσ.inE e he, g, (hσ.raw_iff he (hσ.inE e he)).2 rfl⟩, rfl⟩)
        have one := (hσ.raw_iff he (hσ.inE e he)).2 rfl
        rw [labelStmt X Y P Q Z e _ hZ hP hQ PQ he (hσ.inE e he) (Or.inl fun g => free (by
          obtain ⟨w, hw, e⟩ := K1.mem_labels.1 g
          exact K1.mem_labels.2 ⟨w, (K1.mem_between.1 hw).1, e⟩))] at one
        refine h₀.eq_of_raw he (hσ.inE e he) ?_
        rw [labelStmt X Y P Q [] e _ h0 hP hQ PQ he (hσ.inE e he) (Or.inl (by simp [labels, between]))]
        exact one) hs ht
    rw [d, List.map_map]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    have := col x hx
    simp only [Function.comp, tw x.1 this.1, ← this.2]

/-! ### The tree -/

/-- One kernel and one node, for each point. -/
def cKerB (D : Price) (n κ : ℕ) : ℕ := cStat n κ * (lg n + 2) + D.unit n 0 + 2 * cFill D n κ + 1
def cBuild (D : Price) (n κ : ℕ) : ℕ := 4 * cKerB D n κ + 6

theorem kerB_spec (hO : DomGood O invD D) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (PQ : Under X Y P Q) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hn : X + Y ≤ n)
    (hp : Reads P p κ) (hq : Reads Q q κ) (hB : X + Y ≤ 2 ^ B) (hB' : B ≤ lg n) (hZ : InGrid X Y Z) (wi : ∀ z ∈ Z, Past P z ∧ ¬ Past Q z)
    (ne : 1 ≤ Z.length) : Holds invD n X Y (mat P Q Z) (mat P Q []) (kerB O n B X Y p q Z).val ∧
      (kerB O n B X Y p q Z).cost ≤ cKerB D n κ * Z.length := by
  obtain ⟨a, b, c⟩ := stat_cells hP hQ PQ hX hY hn hp hq hB hB' hZ wi
  obtain ⟨d, e⟩ := fill_holds (O := O) hO hP hQ PQ hX hY hn hp hq hZ a
  refine ⟨d, ?_⟩
  have f := (hO n).1.2
  simp only [kerB, cost_bind]
  rw [b] at e
  unfold cKerB
  generalize Z.length = m at *
  have g1 := Nat.mul_le_mul_left (cStat n κ) (show m * (lg n + 1) + 1 ≤ (lg n + 2) * m by nlinarith)
  have g2 := Nat.le_mul_of_pos_right (D.unit n 0) ne
  have g3 : cFill D n κ * (2 * m) = 2 * cFill D n κ * m := by ring
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc (cStat n κ)]
  omega

theorem buildT_spec (hO : DomGood O invD D) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (PQ : Under X Y P Q) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hn : X + Y ≤ n)
    (hp : Reads P p κ) (hq : Reads Q q κ) (hB : X + Y ≤ 2 ^ B) (hB' : B ≤ lg n) : ∀ (i : ℕ) (l r : ℤ) (Z : Grid), r - l ≤ 2 ^ i → InGrid X Y Z →
      Within P Q l r Z → TInv invD n X Y P Q (buildT O n B X Y p q l r Z).val l r Z ∧
        (buildT O n B X Y p q l r Z).cost ≤ cBuild D n κ * (Z.length * (i + 1)) + 1 := by
  have t := K1.isCut_top hX hY; have b := K1.isCut_bot hX hY
  -- the four kernels
  have four : ∀ (l r : ℤ) (Z : Grid), InGrid X Y Z → Within P Q l r Z → 1 ≤ Z.length →
      KersInv invD n X Y P Q (pts l r Z) ⟨(kerB O n B X Y p q Z).val, (kerB O n B X Y p (topE X Y) Z).val, (kerB O n B X Y botE q Z).val,
        (kerB O n B X Y botE (topE X Y) Z).val⟩ ∧ (kerB O n B X Y p q Z).cost + ((kerB O n B X Y p (topE X Y) Z).cost +
        ((kerB O n B X Y botE q Z).cost + (kerB O n B X Y botE (topE X Y) Z).cost)) ≤ 4 * (cKerB D n κ * Z.length) := by
    intro l r Z hZ wi ne
    have all : pts l r Z = Z := List.filter_eq_self.2 fun z hz => decide_eq_true (wi z hz).2
    have nt : ∀ z ∈ Z, ¬ Past (K1.top X Y) z := fun z hz => by have := hZ.box z hz; unfold Past K1.top; omega
    have pb : ∀ z ∈ Z, Past K1.bot z := fun z hz => by have := hZ.box z hz; unfold Past K1.bot; omega
    obtain ⟨a1, a2⟩ := kerB_spec hO hP hQ PQ hX hY hn hp hq hB hB' hZ (fun z hz => (wi z hz).1) ne
    obtain ⟨b1, b2⟩ := kerB_spec hO hP t (K1.under_top hP) hX hY hn hp reads_top hB hB' hZ (fun z hz => ⟨(wi z hz).1.1, nt z hz⟩) ne
    obtain ⟨c1, c2⟩ := kerB_spec hO b hQ (K1.under_bot hQ) hX hY hn reads_bot hq hB hB' hZ (fun z hz => ⟨pb z hz, (wi z hz).1.2⟩) ne
    obtain ⟨d1, d2⟩ := kerB_spec (κ := κ) hO b t (K1.under_bot t) hX hY hn reads_bot reads_top hB hB' hZ (fun z hz => ⟨pb z hz, nt z hz⟩) ne
    rw [all]
    exact ⟨⟨a1, b1, c1, d1⟩, by omega⟩
  have nil : ∀ (i : ℕ) (l r : ℤ), TInv invD n X Y P Q (buildT O n B X Y p q l r []).val l r [] ∧
      (buildT O n B X Y p q l r []).cost ≤ cBuild D n κ * (([] : Grid).length * (i + 1)) + 1 := fun i l r => by
    rw [buildT]; exact ⟨rfl, by simp⟩
  have pay : ∀ (m i : ℕ), 1 ≤ m → 4 * (cKerB D n κ * m) + 2 * m + 4 + cBuild D n κ * (m * i) ≤ cBuild D n κ * (m * (i + 1)) := fun m i ne => by
    have : cBuild D n κ * (m * (i + 1)) = cBuild D n κ * (m * i) + (4 * (cKerB D n κ * m) + 6 * m) := by unfold cBuild; ring
    omega
  have leaf : ∀ (i : ℕ) (l r : ℤ) (Z : Grid), InGrid X Y Z → Within P Q l r Z → 1 ≤ Z.length → ¬ l + 1 < r →
      TInv invD n X Y P Q (buildT O n B X Y p q l r Z).val l r Z ∧
        (buildT O n B X Y p q l r Z).cost ≤ cBuild D n κ * (Z.length * (i + 1)) + 1 := by
    intro i l r Z hZ wi ne g
    obtain ⟨k1, k2⟩ := four l r Z hZ wi ne
    have e : Z.isEmpty = false := by cases Z with | nil => simp at ne | cons _ _ => rfl
    have := pay Z.length i ne
    rw [buildT]
    simp only [e, dite_eq_right g, val_bind, val_pure, cost_bind, cost_tick, cost_pure, Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨k1, fun g' => absurd g' g⟩, by omega⟩
  intro i
  induction i with
  | zero =>
    intro l r Z hi hZ wi
    rw [pow_zero] at hi
    match Z with
    | [] => exact nil 0 l r
    | z :: W => exact leaf 0 l r _ hZ wi (by simp) (by omega)
  | succ i ih =>
    intro l r Z hi' hZ wi
    rw [pow_succ] at hi'
    by_cases ne : 1 ≤ Z.length
    · by_cases g : l + 1 < r
      · obtain ⟨k1, k2⟩ := four l r Z hZ wi ne
        have e : Z.isEmpty = false := by cases Z with | nil => simp at ne | cons _ _ => rfl
        obtain ⟨u1, u2⟩ := ih l ((l + r) / 2) (lo ((l + r) / 2) Z) (by omega) (K1.InGrid.filter hZ _) fun z hz => by
          have a := mem_lo.1 hz; exact ⟨(wi z a.1).1, (wi z a.1).2.1, a.2⟩
        obtain ⟨v1, v2⟩ := ih ((l + r) / 2) r (hi ((l + r) / 2) Z) (by omega) (K1.InGrid.filter hZ _) fun z hz => by
          have a := mem_hi.1 hz; exact ⟨(wi z a.1).1, a.2, (wi z a.1).2.2⟩
        have len := lo_hi_length ((l + r) / 2) Z
        have hp1 := pay Z.length (i + 1) ne
        have hp2 : cBuild D n κ * (Z.length * (i + 1)) = cBuild D n κ * ((lo ((l + r) / 2) Z).length * (i + 1)) +
            cBuild D n κ * ((hi ((l + r) / 2) Z).length * (i + 1)) := by rw [← len]; ring
        have c1 : pts l ((l + r) / 2) Z = pts l ((l + r) / 2) (lo ((l + r) / 2) Z) := by
          unfold pts lo; rw [List.filter_filter]
          refine List.filter_congr fun z _ => ?_
          rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        have c2 : pts ((l + r) / 2) r Z = pts ((l + r) / 2) r (hi ((l + r) / 2) Z) := by
          unfold pts hi; rw [List.filter_filter]
          refine List.filter_congr fun z _ => ?_
          rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        rw [buildT]
        simp only [e, dite_eq_left g, val_bind, val_pure, val_filterL, cost_filterL, cost_bind, cost_tick, cost_pure, Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨k1, fun _ => ⟨TInv.congr u1 c1, TInv.congr v1 c2⟩⟩, by unfold lo hi at *; omega⟩
      · exact leaf (i + 1) l r Z hZ wi ne g
    · match Z with
      | [] => exact nil (i + 1) l r
      | z :: W => simp at ne

end DynLIS.CubeBlock.K6
