module

public import RangeLIS.CubeBlock.StripGlue

/-!
# The static build of one kernel (`stat_spec`)

`stat` halves the positions, builds the kernels from the line at `l` to the one at the middle and from there to the line at `r` (both lines
clamped to the strip, `K1.middle`), adds the labels of the other half, and multiplies with `ant`. With `m` points in at most `2 ^ i` positions this
takes `m (i + 1) + 1` units `cStat`, since a call with at least two points pays its own work and one unit more from its points.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K6

open DynLIS.CubeOuter RangeLIS RangeLIS.Steps WaveLIS DirectLIS

variable {X Y : ℤ} {P Q : ℤ → ℤ} {κ n B : ℕ} {z : Point} {p q : Eye} {Z : Grid} {l r m : ℤ}

/-! ### Binary digits, and the number of points -/

theorem bits_spec : ∀ m : ℕ, m < 2 ^ (bits m).val ∧ ∀ k, m < 2 ^ k → (bits m).val ≤ k ∧ (bits m).cost ≤ k + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [bits]
    by_cases h : m = 0
    · subst h; simp
    · obtain ⟨a, b⟩ := ih (m / 2) (by omega)
      simp only [dite_eq_right h, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      refine ⟨by rw [pow_succ]; omega, fun k hk => ?_⟩
      match k with
      | 0 => rw [pow_zero] at hk; omega
      | k + 1 =>
        rw [pow_succ] at hk
        have := b k (by omega); omega

theorem len_le (hZ : InGrid X Y Z) (hX : 0 ≤ X) : (Z.length : ℤ) ≤ X := by
  have nd : (Z.map Prod.fst).Nodup := (List.pairwise_map.2 hZ.sorted : (Z.map Prod.fst).Pairwise (· < ·)).imp fun h => h.ne
  have sub : (Z.map Prod.fst).toFinset ⊆ Finset.Icc 1 X := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    have := hZ.box w hw
    exact Finset.mem_Icc.2 ⟨this.1, this.2.1⟩
  have := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd, List.length_map, Int.card_Icc] at this
  omega

/-! ### Halves -/

def lo (m : ℤ) (Z : Grid) : Grid := Z.filter fun z => decide (z.1 ≤ m)
def hi (m : ℤ) (Z : Grid) : Grid := Z.filter fun z => decide (m < z.1)

theorem mem_lo : z ∈ lo m Z ↔ z ∈ Z ∧ z.1 ≤ m := by simp [lo]
theorem mem_hi : z ∈ hi m Z ↔ z ∈ Z ∧ m < z.1 := by simp [hi]

theorem lo_hi_length (m : ℤ) (Z : Grid) : (lo m Z).length + (hi m Z).length = Z.length := by
  induction Z with
  | nil => rfl
  | cons z Z ih =>
    unfold lo hi at *
    rw [List.filter_cons, List.filter_cons]
    by_cases h : z.1 ≤ m
    · rw [ite_eq_left (by simpa using h), ite_eq_right (by simpa using h)]; simp only [List.length_cons]; omega
    · rw [ite_eq_right (by simpa using h), ite_eq_left (by simpa using h)]; simp only [List.length_cons]; omega

theorem labels_halves (m : ℤ) (Z : Grid) (x : Bool × ℤ) : x ∈ labels Z ↔ x ∈ labels (lo m Z) ∨ x ∈ labels (hi m Z) := by
  rw [K1.mem_labels, K1.mem_labels, K1.mem_labels]
  constructor
  · rintro ⟨w, hw, g⟩
    rcases le_or_gt w.1 m with h | h
    · exact Or.inl ⟨w, mem_lo.2 ⟨hw, h⟩, g⟩
    · exact Or.inr ⟨w, mem_hi.2 ⟨hw, h⟩, g⟩
  · rintro (⟨w, hw, g⟩ | ⟨w, hw, g⟩)
    · exact ⟨w, (mem_lo.1 hw).1, g⟩
    · exact ⟨w, (mem_hi.1 hw).1, g⟩

theorem halves_disjoint (hZ : InGrid X Y Z) {x : Bool × ℤ} (h1 : x ∈ labels (lo m Z)) (h2 : x ∈ labels (hi m Z)) : False := by
  obtain ⟨u, hu, g⟩ := K1.mem_labels.1 h1
  obtain ⟨v, hv, g'⟩ := K1.mem_labels.1 h2
  have a := mem_lo.1 hu; have b := mem_hi.1 hv
  rcases g with rfl | rfl <;> rcases g' with g' | g' <;> simp only [Prod.mk.injEq, true_and, reduceCtorEq, false_and] at g'
  · omega
  · have := List.inj_on_of_nodup_map hZ.keys a.1 b.1 g'; subst this; omega

/-- The points of a list that lies in the strip and in the positions `(l, r]`. -/
def Within (P Q : ℤ → ℤ) (l r : ℤ) (Z : Grid) : Prop := ∀ z ∈ Z, (Past P z ∧ ¬ Past Q z) ∧ l < z.1 ∧ z.1 ≤ r

theorem lines_lo (h : Within P Q l r Z) : between (K1.middle P Q l) (K1.middle P Q m) Z = lo m Z := by
  unfold between lo
  refine List.filter_congr fun z hz => ?_
  have := h z hz
  rw [decide_eq_decide]; unfold Past K1.middle at *; omega

theorem lines_hi (h : Within P Q l r Z) : between (K1.middle P Q m) (K1.middle P Q r) Z = hi m Z := by
  unfold between hi
  refine List.filter_congr fun z hz => ?_
  have := h z hz
  rw [decide_eq_decide]; unfold Past K1.middle at *; omega

theorem clamp_reads (hp : Reads P p κ) (hq : Reads Q q κ) (v : ℤ) : Reads (K1.middle P Q v) (clampE p q v) (2 * κ) := fun s => by
  have a := hp s; have b := hq s
  exact ⟨by simp [clampE, K1.middle, a.1, b.1], by simp only [clampE, cost_bind, cost_pure]; have := a.2; have := b.2; omega⟩

/-! ### The build -/

/-- The work of a call for each of its points, and one unit of the build. -/
def cOwn (n κ : ℕ) : ℕ := 4 * cEdge n (2 * κ) + 5 * (16 * lg n + 26) + 9
def cStat (n κ : ℕ) : ℕ := 2 * cOwn n κ + 2 * (cEdge n (2 * κ) + (lg n + 1) * (2 * (2 * (2 * κ)) + 1)) + 1

/-- What a call returned that got the points `Z` in at most `2 ^ i` positions. -/
def StatOK (n κ : ℕ) (X Y : ℤ) (P Q : ℤ → ℤ) (l r : ℤ) (Z : Grid) (i : ℕ) (o : Run Cells) : Prop :=
  HasCells X Y (labels Z) (K1.middle P Q l) (K1.middle P Q r) Z o.val ∧ o.val.length = 2 * Z.length ∧ o.cost ≤ cStat n κ * (Z.length * (i + 1) + 1)

theorem stat_nil (i : ℕ) (l r : ℤ) : StatOK n κ X Y P Q l r [] i (stat B X Y p q l r []) := by
  have v : (stat B X Y p q l r []).val = [] := by simp [stat]
  refine ⟨by rw [v]; exact ⟨List.nodup_nil, fun e c => by simp [K1.Cell, labels]⟩, by rw [v]; rfl, ?_⟩
  simp only [stat, cost_bind, cost_tick, cost_pure]
  unfold cStat; simp only [List.length_nil]; omega

/-- A call with at least two points, all lists named. -/
theorem stat_two (g : l + 1 < r) (two : 2 ≤ Z.length) : ∃ x y x' y' : Run Cells,
    x = stat B X Y p q l ((l + r) / 2) (lo ((l + r) / 2) Z) ∧ y = stat B X Y p q ((l + r) / 2) r (hi ((l + r) / 2) Z) ∧
    x' = ids X Y (clampE p q l) (clampE p q ((l + r) / 2)) (hi ((l + r) / 2) Z) ∧
    y' = ids X Y (clampE p q ((l + r) / 2)) (clampE p q r) (lo ((l + r) / 2) Z) ∧
    (stat B X Y p q l r Z).val = (glue B X (x.val ++ x'.val) (y.val ++ y'.val)).val ∧
    (stat B X Y p q l r Z).cost = 1 + 2 * (Z.length + 1) + (x.cost + y.cost) + (x'.cost + y'.cost) + (x.val.length + 1) + (y.val.length + 1) +
      (glue B X (x.val ++ x'.val) (y.val ++ y'.val)).cost := by
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
  match Z with
  | [] => simp at two
  | [z] => simp at two
  | z :: w :: W =>
    generalize hW : z :: w :: W = V
    rw [stat]
    · rw [dite_eq_left g]
      refine ⟨rfl, ?_⟩
      simp only [cost_bind, cost_tick, cost_filterL, val_filterL, cost_appendL, val_appendL]
      simp only [lo, hi]
      omega
    · rintro rfl; simp at hW
    · rintro w rfl; simp at hW

/-- The points of a call pay for its own work and for one more unit. -/
theorem stat_pay {i a b cx cy cx' cy' cg : ℕ} (hB' : B ≤ lg n) (two : 2 ≤ a + b) (hx : cx ≤ cStat n κ * (a * (i + 1) + 1))
    (hy : cy ≤ cStat n κ * (b * (i + 1) + 1)) (hx' : cx' ≤ b * (4 * cEdge n (2 * κ) + 1) + 1) (hy' : cy' ≤ a * (4 * cEdge n (2 * κ) + 1) + 1)
    (hg : cg ≤ (2 * (a + b) + 2 * (a + b) + 1) * (4 * (lg n + 1) + 12 * (B + 1) + 10)) :
    1 + 2 * (a + b + 1) + (cx + cy) + (cx' + cy') + (2 * a + 1) + (2 * b + 1) + cg ≤ cStat n κ * ((a + b) * (i + 1 + 1) + 1) := by
  have hg' := hg.trans (Nat.mul_le_mul_left _ (show 4 * (lg n + 1) + 12 * (B + 1) + 10 ≤ 16 * lg n + 26 by omega))
  have big : 2 * cOwn n κ ≤ cStat n κ := by unfold cStat; omega
  have own : 1 + 2 * (a + b + 1) + ((a + b) * (4 * cEdge n (2 * κ) + 1) + 2) + (2 * a + 1) + (2 * b + 1) +
      (2 * (a + b) + 2 * (a + b) + 1) * (16 * lg n + 26) ≤ (a + b) * cOwn n κ := by
    unfold cOwn
    generalize 16 * lg n + 26 = G
    generalize cEdge n (2 * κ) = E
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le two
    have e : a = 2 + j - b := by omega
    have e' : 2 * a + 1 + (2 * b + 1) = 2 * (2 + j) + 2 := by omega
    rw [Nat.add_assoc _ (2 * a + 1), e', hj]
    nlinarith [Nat.zero_le (j * G)]
  generalize cStat n κ = K at *
  generalize cOwn n κ = W at *
  generalize 4 * cEdge n (2 * κ) + 1 = E at *
  have pay : (a + b) * W + K ≤ K * (a + b) := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le two
    rw [hj]
    nlinarith [Nat.mul_le_mul_left j big, Nat.zero_le (j * W)]
  have e1 : (a + b) * E = b * E + a * E := by ring
  have e2 : K * ((a + b) * (i + 1 + 1) + 1) = K * (a * (i + 1) + 1) + K * (b * (i + 1)) + K * (a + b) := by ring
  have e3 : K * (b * (i + 1) + 1) = K * (b * (i + 1)) + K := by ring
  omega

variable (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hn : X + Y ≤ n) (hp : Reads P p κ) (hq : Reads Q q κ)
include hP hQ hX hY hn hp hq

theorem stat_one (i : ℕ) (hZ : InGrid X Y [z]) (wi : Within P Q l r [z]) : StatOK n κ X Y P Q l r [z] i (stat B X Y p q l r [z]) := by
  have w := wi z (by simp)
  have := oneCells_spec (K1.isCut_middle hP hQ l) (K1.isCut_middle hP hQ r) (K1.middle_mono P Q (by omega)) hX hY hn
    (clamp_reads hp hq l) (clamp_reads hp hq r) hZ (by unfold Past K1.middle at *; omega)
  unfold StatOK
  simp only [stat, val_bind, cost_bind, cost_tick]
  refine ⟨this.1, this.2.1, le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))⟩
  have := this.2.2; unfold cStat; omega

theorem stat_step (hB : X + Y ≤ 2 ^ B) (hB' : B ≤ lg n) {i : ℕ} (hZ : InGrid X Y Z) (wi : Within P Q l r Z) (g : l + 1 < r) (two : 2 ≤ Z.length)
    (hx : StatOK n κ X Y P Q l ((l + r) / 2) (lo ((l + r) / 2) Z) i (stat B X Y p q l ((l + r) / 2) (lo ((l + r) / 2) Z)))
    (hy : StatOK n κ X Y P Q ((l + r) / 2) r (hi ((l + r) / 2) Z) i (stat B X Y p q ((l + r) / 2) r (hi ((l + r) / 2) Z))) :
    StatOK n κ X Y P Q l r Z (i + 1) (stat B X Y p q l r Z) := by
  have cut := K1.isCut_middle hP hQ
  have rd := clamp_reads hp hq
  obtain ⟨x, y, x', y', ex, ey, ex', ey', v, c⟩ := stat_two (B := B) (X := X) (Y := Y) (p := p) (q := q) g two
  unfold StatOK
  rw [v, c]
  clear v c
  rw [← ex] at hx
  rw [← ey] at hy
  have m1 : l ≤ (l + r) / 2 := by omega
  have m2 : (l + r) / 2 ≤ r := by omega
  generalize (l + r) / 2 = d at *
  have hx' := ids_spec (cut l) (cut d) hX hY hn (rd l) (rd d) (hi d Z) (K1.InGrid.filter hZ _)
  have hy' := ids_spec (cut d) (cut r) hX hY hn (rd d) (rd r) (lo d Z) (K1.InGrid.filter hZ _)
  rw [← ex'] at hx'
  rw [← ey'] at hy'
  clear ex ey ex' ey'
  obtain ⟨u1, u2, u3⟩ := hx
  obtain ⟨v1, v2, v3⟩ := hy
  obtain ⟨s1, s2, s3, s4⟩ := hx'
  obtain ⟨t1, t2, t3, t4⟩ := hy'
  have A := HasCells.more (V := hi d Z) hZ (cut l) (cut d) (K1.middle_mono P Q m1) (lines_lo wi) (labels_halves d Z)
    (fun x h1 h2 => halves_disjoint hZ h2 h1) u1 ⟨s1, s2⟩
  have A' := HasCells.more (V := lo d Z) hZ (cut d) (cut r) (K1.middle_mono P Q m2) (lines_hi wi)
    (fun x => (labels_halves d Z x).trans or_comm) (fun x h1 h2 => halves_disjoint hZ h1 h2) v1 ⟨t1, t2⟩
  have len := lo_hi_length d Z
  have small : 2 * Z.length ≤ 2 ^ (lg n + 1) := by
    have a := len_le hZ hX; have b := K3.lt_two_pow_lg n
    rw [pow_succ]; omega
  have lx : (x.val ++ x'.val).length = 2 * Z.length := by rw [List.length_append, u2, s3]; omega
  have ly : (y.val ++ y'.val).length = 2 * Z.length := by rw [List.length_append, v2, t3]; omega
  obtain ⟨g1, g2, g3⟩ := glue_spec hZ (cut l) (cut d) (cut r) (K1.middle_mono P Q m1) (K1.middle_mono P Q m2)
    (fun x hx => by
      obtain ⟨w, hw, e⟩ := K1.mem_labels.1 hx
      exact K1.mem_labels.2 ⟨w, (K1.mem_between.1 hw).1, e⟩) hB A A' (lx.trans_le small) (ly.trans_le small)
  refine ⟨g1, g2.trans lx, ?_⟩
  rw [lx, ly] at g3
  rw [u2, v2]
  rw [← len] at two g3 ⊢
  exact stat_pay hB' two u3 v3 s4 t4 g3

theorem stat_spec (hB : X + Y ≤ 2 ^ B) (hB' : B ≤ lg n) : ∀ (i : ℕ) (l r : ℤ) (Z : Grid), r - l ≤ 2 ^ i → InGrid X Y Z → Within P Q l r Z →
    StatOK n κ X Y P Q l r Z i (stat B X Y p q l r Z) := by
  have far : ∀ (l r : ℤ) (Z : Grid), InGrid X Y Z → Within P Q l r Z → 2 ≤ Z.length → l + 1 < r := by
    intro l r Z hZ wi two
    match Z with
    | [] => simp at two
    | [z] => simp at two
    | z :: w :: W =>
      have a := (List.pairwise_cons.1 hZ.sorted).1 w (by simp)
      have b := (wi z (by simp)).2; have c := (wi w (by simp)).2; omega
  have small : ∀ (i : ℕ) (l r : ℤ) (Z : Grid), InGrid X Y Z → Within P Q l r Z → ¬ 2 ≤ Z.length →
      StatOK n κ X Y P Q l r Z i (stat B X Y p q l r Z) := by
    intro i l r Z hZ wi two
    match Z with
    | [] => exact stat_nil i l r
    | [z] => exact stat_one hP hQ hX hY hn hp hq i hZ wi
    | z :: w :: W => simp at two
  intro i
  induction i with
  | zero =>
    intro l r Z hi hZ wi
    refine small 0 l r Z hZ wi fun two => ?_
    have := far l r Z hZ wi two
    rw [pow_zero] at hi; omega
  | succ i ih =>
    intro l r Z hi' hZ wi
    rw [pow_succ] at hi'
    by_cases two : 2 ≤ Z.length
    · have g := far l r Z hZ wi two
      refine stat_step hP hQ hX hY hn hp hq hB hB' hZ wi g two (ih _ _ _ (by omega) (K1.InGrid.filter hZ _) fun z hz => ?_)
        (ih _ _ _ (by omega) (K1.InGrid.filter hZ _) fun z hz => ?_)
      · have a := mem_lo.1 hz; exact ⟨(wi z a.1).1, (wi z a.1).2.1, a.2⟩
      · have a := mem_hi.1 hz; exact ⟨(wi z a.1).1, a.2, (wi z a.1).2.2⟩
    · exact small _ l r Z hZ wi two

end DynLIS.CubeBlock.K6
