import RangeLIS.Curve.OGroups

/-!
# O3: from the turned row to the inputs, and the rectangles of the crossing

**Paper:** `lem:opening`.

* `back_steps`, `back_bounds`: the one name of the turned row; its last profile is `y ↦ q_u(μ - y)`.
* `turned_entry_spec`: `Q_u` from its rises: "`Q_u` of the forward row".
* `cross_spec`: "For the final forward output use O1 and T1 with length `V` to build the signed data of the raw crossing at this date".
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.Curve.High (mx)
open RangeLIS.PaperText.Below

/-! ### The one name of the turned row -/

section back

variable {Z : Low} {g' : ℕ} {cut' : ℕ → ℤ}

theorem back_steps (k : ℕ) (s : Bool) (x : ℤ) : (Z.back g' cut').row.F k s 0 x ≤ (Z.back g' cut').row.F k s 0 (x + 1) ∧ (Z.back g' cut').row.F k s 0 (x + 1) ≤ (Z.back g' cut').row.F k s 0 x + 1 := by
  constructor
  · show (tr _ _ _ _ x : ℤ) ≤ tr _ _ _ _ (x + 1)
    exact_mod_cast tr_mono_end (by omega)
  · show (tr _ _ _ _ (x + 1) : ℤ) ≤ tr _ _ _ _ x + 1
    exact_mod_cast tr_unit_end

theorem back_shaped (k : ℕ) (d e : ℤ) (dr : ℤ → Prop) : Shaped 0 0 d e dr ((Z.back g' cut').row.F k false) where
  steps x _ _ := back_steps k false x
  same i h1 h2 := absurd h1 (not_lt.2 h2)
  drop i h1 h2 := absurd h1 (not_lt.2 h2)

/-- `0 ≤ F ≤ V` in the turned row. -/
theorem back_bounds (hZ : Z.Ok) (hT : Turned Z g' cut') {V : ℕ} (hV : Z.T false Z.a Z.b ≤ V) {k : ℕ} (hk : k ≤ g') {i x : ℤ} (h2 : x ≤ Z.μ - Z.a) :
    0 ≤ (Z.back g' cut').row.F k false i x ∧ (Z.back g' cut').row.F k false i x ≤ V := by
  refine ⟨Int.natCast_nonneg _, ?_⟩
  have hc : cut' k ≤ cut' g' := by
    have : ∀ m, k ≤ m → m ≤ g' → cut' k ≤ cut' m := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ m _ ih => exact fun q => (ih (by omega)).trans (hT.cuts m (by omega))
    exact this g' hk le_rfl
  have a1 : ch ((Z.back g' cut').pts false) (cut' 0, 0) (cut' k, x) ≤ ch ((Z.back g' cut').pts false) (cut' 0, 0) (cut' g', Z.μ - Z.a) := ch_mono_box le_rfl ⟨hc, h2⟩
  have a2 := backProfile Z g' cut' hZ hT false Z.a le_rfl hZ.order.1.le
  have a3 : Z.q false Z.a ≤ Z.T false Z.a Z.b := by
    show (tr _ _ _ (min Z.a Z.μ) Z.μ : ℤ) ≤ tr _ _ _ Z.a Z.b
    rw [min_eq_left hZ.order.1.le]
    exact_mod_cast tr_mono_end hZ.order.2
  have a4 : (ch ((Z.back g' cut').pts false) (cut' 0, 0) (cut' k, x) : ℤ) ≤ (Z.back g' cut').row.F g' false 0 (Z.μ - Z.a) := Int.ofNat_le.2 a1
  show (ch ((Z.back g' cut').pts false) (cut' 0, 0) (cut' k, x) : ℤ) ≤ V
  omega

/-- The empty prefix. -/
theorem back_start (d e : ℤ) (dr : ℤ → Prop) (hdr : ∀ i, 0 < i → i ≤ 0 → ¬ dr i) : (⟨0, [], []⟩ : Stair).Is 0 0 d e dr ((Z.back g' cut').row.F 0 false) where
  rises := ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩
  drops := ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩
  names i := ⟨fun h => absurd h.2 (hdr i h.1.1 h.1.2), fun ⟨w, h⟩ => absurd h List.not_mem_nil⟩
  val i x _ _ _ _ := by
    have : (ch ((Z.back g' cut').pts false) (cut' 0, 0) (cut' 0, x)) = 0 := ch_zero fun h => lt_irrefl _ h.1
    show (ch ((Z.back g' cut').pts false) (cut' 0, 0) (cut' 0, x) : ℤ) = _
    rw [this]; simp [Stair.val]

end back

/-! ### The inputs -/

theorem dropNames_spec (μ : ℤ) : ∀ (L : List ℤ) (A : List (ℤ × ℤ)), (dropNamesT μ L A).val = (L.map fun y => (μ + 1 - y, μ - y)).reverse ++ A ∧ (dropNamesT μ L A).cost = L.length + 1
  | [], A => ⟨rfl, rfl⟩
  | y :: L, A => by
    obtain ⟨h1, h2⟩ := dropNames_spec μ L ((μ + 1 - y, μ - y) :: A)
    constructor
    · show (dropNamesT μ L ((μ + 1 - y, μ - y) :: A)).val = _
      rw [h1]; simp
    · show 1 + (dropNamesT μ L ((μ + 1 - y, μ - y) :: A)).cost = _
      rw [h2, List.length_cons]; ring

/-- The number of members at one place of a list with different members. -/
theorem count_place : ∀ (L : List ℤ), L.Pairwise (· < ·) → ∀ z, L.countP (fun y => decide (y = z)) = if z ∈ L then 1 else 0
  | [], _, z => rfl
  | y :: L, h, z => by
    obtain ⟨l1, l2⟩ := List.pairwise_cons.1 h
    rw [List.countP_cons, count_place L l2 z]
    by_cases h1 : y = z
    · subst h1
      have : y ∉ L := fun h => lt_irrefl _ (l1 y h)
      simp [this]
    · simp [h1, Ne.symm h1]

theorem count_between (L : List ℤ) {p q : ℤ} (h : p ≤ q) : L.countP (fun y => decide (y ≤ q)) = L.countP (fun y => decide (y ≤ p)) + L.countP fun y => decide (p < y ∧ y ≤ q) := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    simp only [List.countP_cons, ih]
    by_cases h1 : y ≤ p
    · have h2 : y ≤ q := h1.trans h
      have h3 : ¬ p < y := not_lt.2 h1
      simp [h1, h2, h3]; ring
    · by_cases h2 : y ≤ q
      · simp [h1, h2, not_le.1 h1]; ring
      · simp [h1, h2]

/-- **The inputs `Q_u`** from the last family `S` of the turned row, `q (μ - y) = f(y)`. -/
theorem turned_entry_spec {q : ℤ → ℤ} {a μ b : ℤ} {S : Stair} {dr : ℤ → Prop} {F : Mat} (hq : Divider q) (ha : a < μ) (hb : μ ≤ b) (hS : S.Is 0 0 0 (μ - a) dr F) (hF : ∀ x, a ≤ x → x ≤ μ → q x = F 0 (μ - x)) :
    (entryT μ S).val.Is a μ a b (fun i => q i ≠ q (i - 1)) (art q) ∧ (entryT μ S).cost = S.rises.length + 1 := by
  obtain ⟨e1, e2⟩ := dropNames_spec μ S.rises []
  rw [List.append_nil] at e1
  have qv : ∀ x, a ≤ x → x ≤ μ → q x = S.base + (S.rises.countP fun y => decide (y ≤ μ - x) : ℕ) := fun x x1 x2 => by
    rw [hF x x1 x2, hS.val 0 (μ - x) le_rfl le_rfl (by omega) (by omega)]
    have : S.drops.countP (fun p => decide (p.1 ≤ 0 ∧ μ - x ≤ p.2)) = 0 := List.countP_eq_zero.2 fun p hp => by
      have := ((hS.names p.1).2 ⟨p.2, hp⟩).1; omega
    unfold Stair.val; rw [this]; simp
  have ev : (entryT μ S).val = ⟨0, [], (S.rises.map fun y => (μ + 1 - y, μ - y)).reverse⟩ := by
    show (⟨0, [], (dropNamesT μ S.rises []).val⟩ : Stair) = _
    rw [e1]
  have mem : ∀ i w, (i, w) ∈ (S.rises.map fun y => (μ + 1 - y, μ - y)).reverse ↔ μ + 1 - i ∈ S.rises ∧ w = i - 1 := fun i w => by
    rw [List.mem_reverse, List.mem_map]
    constructor
    · rintro ⟨y, h1, h2⟩
      obtain ⟨h2, h3⟩ := Prod.mk.inj h2
      exact ⟨by rwa [show μ + 1 - i = y by omega], by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨_, h1, by ext <;> simp only <;> omega⟩
  rw [ev]
  refine ⟨⟨⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩, ⟨?_, fun p hp => ?_⟩, fun i => ?_, fun i x i1 i2 x1 x2 => ?_⟩, by
    show (dropNamesT μ S.rises []).cost + 0 = _
    rw [e2]⟩
  · show ((S.rises.map fun y => (μ + 1 - y, μ - y)).reverse).Pairwise _
    rw [List.pairwise_reverse, List.pairwise_map]
    exact hS.rises.1.imp fun h => by simp only; omega
  · obtain ⟨h1, h2⟩ := (mem p.1 p.2).1 hp
    have := hS.rises.2 _ h1
    omega
  · show _ ↔ ∃ w, (i, w) ∈ (S.rises.map fun y => (μ + 1 - y, μ - y)).reverse
    have k : (a < i ∧ i ≤ μ) → (q i ≠ q (i - 1) ↔ μ + 1 - i ∈ S.rises) := fun h => by
      have c1 := count_between S.rises (show μ - i ≤ μ - (i - 1) by omega)
      have c2 : S.rises.countP (fun y => decide (μ - i < y ∧ y ≤ μ - (i - 1))) = S.rises.countP fun y => decide (y = μ + 1 - i) := by
        congr 1; funext y; exact decide_eq_decide.2 (by omega)
      rw [c2, count_place _ hS.rises.1] at c1
      rw [qv i (by omega) h.2, qv (i - 1) (by omega) (by omega), c1]
      split_ifs with h'
      · simp [h']
      · simp [h']
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨i - 1, (mem i _).2 ⟨(k h1).1 h2, rfl⟩⟩
    · rintro ⟨w, h⟩
      obtain ⟨h1, -⟩ := (mem i w).1 h
      have h3 := hS.rises.2 _ h1
      have h4 : a < i ∧ i ≤ μ := by omega
      exact ⟨h4, (k h4).2 h1⟩
  · have v : (⟨0, [], (S.rises.map fun y => (μ + 1 - y, μ - y)).reverse⟩ : Stair).val i x = -(S.rises.countP fun y => decide (μ - i < y ∧ y ≤ μ - x) : ℕ) := by
      unfold Stair.val
      rw [List.countP_reverse, List.countP_map]
      have : ((fun p : ℤ × ℤ => decide (p.1 ≤ i ∧ x ≤ p.2)) ∘ fun y => (μ + 1 - y, μ - y)) = fun y => decide (μ - i < y ∧ y ≤ μ - x) := funext fun y => by
        simp only [Function.comp]; exact decide_eq_decide.2 (by omega)
      rw [this]; simp
    rw [v]
    unfold art
    rcases le_total i x with h | h
    · have := hq.anti i x h
      have c : S.rises.countP (fun y => decide (μ - i < y ∧ y ≤ μ - x)) = 0 := List.countP_eq_zero.2 fun y _ => by simp; omega
      rw [c]; simp; omega
    · have := hq.anti x i h
      have c1 := count_between S.rises (show μ - i ≤ μ - x by omega)
      have q1 := qv i i1 i2
      have q2 := qv x x1 (by omega)
      omega

/-! ### The rectangles -/

theorem rectSum_append (X Y : List Rect) (i j : ℤ) : rectSum (X ++ Y) i j = rectSum X i j + rectSum Y i j := by
  unfold rectSum; rw [List.map_append, List.sum_append]

theorem rectSum_cons (x : Rect) (X : List Rect) (i j : ℤ) : rectSum (x :: X) i j = (if (x.1.r₁ ≤ i ∧ i ≤ x.1.r₂) ∧ x.1.c₁ ≤ j ∧ j ≤ x.1.c₂ then x.2 else 0) + rectSum X i j := by
  simp only [rectSum, List.map_cons, List.sum_cons]

theorem rectSum_rises {a μ b : ℤ} (L : List ℤ) {i j : ℤ} (hi : a ≤ i ∧ i ≤ μ) (hj : μ ≤ j ∧ j ≤ b) : rectSum (L.map fun y => ((⟨a, μ, max y μ, b⟩, 1) : Rect)) i j = (L.countP fun y => decide (y ≤ j) : ℕ) := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    rw [List.map_cons, rectSum_cons, ih, List.countP_cons]
    by_cases h : y ≤ j
    · have : max y μ ≤ j := max_le h hj.1
      simp [h, hi, hj, this]; ring
    · have : ¬ max y μ ≤ j := fun c => h ((le_max_left _ _).trans c)
      simp [h, this]

theorem rectSum_drops {μ : ℤ} (L : List (ℤ × ℤ)) {i j : ℤ} (hi : i ≤ μ) (hj : μ ≤ j) : rectSum ((L.filter fun p => decide (μ ≤ p.2)).map fun p => ((⟨p.1, μ, μ, p.2⟩, -1) : Rect)) i j = -(L.countP fun p => decide (p.1 ≤ i ∧ j ≤ p.2) : ℕ) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [List.filter_cons, List.countP_cons]
    by_cases h : μ ≤ p.2
    · rw [ite_eq_left (by simpa using h), List.map_cons, rectSum_cons, ih]
      by_cases h' : p.1 ≤ i ∧ j ≤ p.2
      · simp [h', hi, hj]
      · have : ¬ ((p.1 ≤ i ∧ i ≤ μ) ∧ μ ≤ j ∧ j ≤ p.2) := fun c => h' ⟨c.1.1, c.2.2⟩
        simp only [this, h', ite_false, decide_false, Bool.false_eq_true]; simp
    · rw [ite_eq_right (by simpa using h), ih]
      have h' : ¬ (p.1 ≤ i ∧ j ≤ p.2) := fun c => h (hj.trans c.2)
      simp only [h', decide_false, Bool.false_eq_true, ite_false]; simp

/-- **The signed data of the crossing.** -/
theorem cross_spec {a μ b : ℤ} {S : Stair} {dr : ℤ → Prop} {F : Mat} (ha : a ≤ μ) (hb : μ ≤ b) (hS : S.Is a μ a b dr F) :
    (∀ x ∈ (crossT a μ b S).val, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) ∧ (crossT a μ b S).val.length ≤ S.size + 1 ∧
      (∀ i j, a ≤ i → i ≤ μ → μ ≤ j → j ≤ b → rectSum (crossT a μ b S).val i j = F i j) ∧ (crossT a μ b S).cost ≤ 5 * (S.size + 1) := by
  have ev : (crossT a μ b S).val = (⟨a, μ, μ, b⟩, S.base) :: ((S.rises.map fun y => ((⟨a, μ, max y μ, b⟩, 1) : Rect)) ++ (S.drops.filter fun p => decide (μ ≤ p.2)).map fun p => ((⟨p.1, μ, μ, p.2⟩, -1) : Rect)) := by
    simp only [crossT, val_bind, val_pure, val_mapL, val_appendL, val_filterL]
  have fl := List.length_filter_le (fun p : ℤ × ℤ => decide (μ ≤ p.2)) S.drops
  rw [ev]
  refine ⟨fun x hx => ?_, by simp [Stair.size]; omega, fun i j i1 i2 j1 j2 => ?_, ?_⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨ha, hb⟩
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, y1, rfl⟩ := List.mem_map.1 hx
        exact ⟨ha, max_le (hS.rises.2 y y1).2 hb⟩
      · obtain ⟨p, p1, rfl⟩ := List.mem_map.1 hx
        obtain ⟨p1, p2⟩ := List.mem_filter.1 p1
        exact ⟨((hS.names p.1).2 ⟨p.2, p1⟩).1.2, by simpa using p2⟩
  · rw [rectSum_cons, rectSum_append, rectSum_rises _ ⟨i1, i2⟩ ⟨j1, j2⟩, rectSum_drops _ i2 j1, ite_eq_left ⟨⟨i1, i2⟩, j1, j2⟩, hS.val i j i1 i2 (ha.trans j1) j2]
    unfold Stair.val; ring
  · simp only [crossT, cost_bind, cost_pure, val_mapL, cost_mapL, cost_appendL, cost_filterL, val_filterL, List.length_map]
    unfold Stair.size; omega

end RangeLIS.Curve.Low
