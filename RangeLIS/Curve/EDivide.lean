import RangeLIS.Curve.PHigh
import RangeLIS.PaperText.EDefs

/-!
# D3: the horizontal division, as a program with its price

**Paper:** `lem:division`.

A large cell with `p` records at its birth (`y = p / S²`) and its present points `L` in slot order; the division parameter is `A = F` or `A = J_i`.

| text | here |
|---|---|
| "partition its slots at birth into consecutive ranges with at most `⌊S² max(1, y/A)/4⌋` initial points apiece" | `cap S A p = ⌊max(A S², p) / (4A)⌋`, the same number |
| "using consecutive full chunks of the slot-ordered point list and extending over gaps" | `cutT`, `divideT`: a full chunk ends at its last point, the last range at the end of the slab |
| "A sparse or empty span may use one range" | no point: one range; a last chunk that is full: no empty range behind it |
| "The number of groups is `O(1 + min(y, A))`" | `divide_number`: at most `1 + 8 min(y, A)` |
| "Both orientations, bottom suffixes and the bounded number of depths cost a fixed multiplicity.  For the low there are two rows" | a family of *roles*: slabs inside of single ranges, every slot in at most `c₀` of them |
| "Each sees at most the whole quota in new records" | the events `ev` of the life of the cell, `|ev| S ≤ p` |
| (26), (27) | **`division`**: exactly `High4.Division`; then `High4.division_max`, `High4.division_sum`, here `roles_max`, `roles_sum` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Rates

open PaperText.E (Pt)

/-- `⌊S² max(1, y/A) / 4⌋` with `y = p / S²`. -/
def cap (S A p : ℕ) : ℕ := max (A * S ^ 2) p / (4 * A)

/-- The slots `a < s ≤ b`, with their points in slot order. -/
structure Range where
  a : ℤ
  b : ℤ
  pts : List Pt

/-- One pass.  `k` points are already in the current range.  Result: the further points of the current range, its end, and the ranges behind it. -/
def cutT (c : ℕ) (b : ℤ) : ℕ → List Pt → Steps (List Pt × ℤ × List Range)
  | _, [] => do Steps.tick; return ([], b, [])
  | _, [q] => do Steps.tick; return ([q], b, [])
  | k, q :: q' :: L => do
    Steps.tick
    if k + 1 < c then
      let r ← cutT c b (k + 1) (q' :: L)
      return (q :: r.1, r.2.1, r.2.2)
    else
      let r ← cutT c b 0 (q' :: L)
      return ([q], q.1, ⟨q.1, r.2.1, r.1⟩ :: r.2.2)

/-- **The division** of the slab `(a, b]` with the points `L`. -/
def divideT (S A p : ℕ) (a b : ℤ) (L : List Pt) : Steps (List Range) := do
  Steps.tick
  let r ← cutT (cap S A p) b 0 L
  return ⟨a, r.2.1, r.1⟩ :: r.2.2

/-- The points of a list with a slot in `(a, b]`. -/
def inside (a b : ℤ) (L : List Pt) : List Pt := L.filter fun q => a < q.1 ∧ q.1 ≤ b

/-- The points of the slab `(a, b]`, in slot order. -/
structure Sorted (a b : ℤ) (L : List Pt) : Prop where
  slots : L.Pairwise fun q q' => q.1 < q'.1
  mem : ∀ q ∈ L, a < q.1 ∧ q.1 ≤ b

/-- `R` are consecutive ranges from `a` to `b`. -/
inductive Row : ℤ → ℤ → List Range → Prop
  | one {a b : ℤ} (l : List Pt) : a ≤ b → Row a b [⟨a, b, l⟩]
  | cons {a c b : ℤ} (l : List Pt) {R : List Range} : a < c → Row c b R → Row a b (⟨a, c, l⟩ :: R)

/-! ### The number `cap` -/

theorem cap_le {S A p : ℕ} (hA : 1 ≤ A) : 4 * A * cap S A p ≤ max (A * S ^ 2) p := Nat.mul_div_le _ _

theorem one_le_cap {S A p : ℕ} (hA : 1 ≤ A) (hS : 2 ≤ S) : 1 ≤ cap S A p := by
  unfold cap
  rw [Nat.one_le_div_iff (by omega)]
  refine le_trans ?_ (le_max_left _ _)
  nlinarith [Nat.pow_le_pow_left hS 2]

theorem le_cap {S A p : ℕ} (hA : 1 ≤ A) (hS : 2 ≤ S) : max (A * S ^ 2) p ≤ 8 * A * cap S A p := by
  have h1 := one_le_cap (p := p) hA hS
  have h2 : max (A * S ^ 2) p < 4 * A * (cap S A p + 1) := by unfold cap; exact Nat.lt_mul_div_succ _ (by omega)
  nlinarith

/-! ### The pass -/

theorem cutT_cost (c : ℕ) (b : ℤ) : ∀ (k : ℕ) (L : List Pt), (cutT c b k L).cost ≤ L.length + 1
  | _, [] => by simp [cutT]
  | _, [q] => by simp [cutT]
  | k, q :: q' :: L => by
    have h1 := cutT_cost c b (k + 1) (q' :: L)
    have h2 := cutT_cost c b 0 (q' :: L)
    rw [cutT]
    simp only [Steps.cost_bind, Steps.cost_tick, Steps.cost_ite, Steps.cost_pure, List.length_cons] at *
    split_ifs <;> omega

/-- **Price**: one step for each point. -/
theorem divideT_cost (S A p : ℕ) (a b : ℤ) (L : List Pt) : (divideT S A p a b L).cost ≤ L.length + 2 := by
  have := cutT_cost (cap S A p) b 0 L
  simp only [divideT, Steps.cost_bind, Steps.cost_tick, Steps.cost_pure]
  omega

/-- What the pass does: `a` is the start of the current range, which has `k` points already. -/
theorem cutT_spec (c : ℕ) (hc : 1 ≤ c) (b : ℤ) : ∀ (L : List Pt) (k : ℕ) (a : ℤ), k < c → a ≤ b → Sorted a b L → let r := (cutT c b k L).val
    Row a b (⟨a, r.2.1, r.1⟩ :: r.2.2) ∧ r.1 ++ (r.2.2.flatMap Range.pts) = L ∧ k + r.1.length ≤ c ∧ (∀ g ∈ r.2.2, g.pts.length ≤ c) ∧
      (∀ g ∈ (⟨a, r.2.1, r.1⟩ :: r.2.2 : List Range), Sorted g.a g.b g.pts) ∧ r.2.2.length * c ≤ k + L.length
  | [], k, a, hk, hab, hL => by
    refine ⟨Row.one [] hab, rfl, by simpa [cutT] using hk.le, by simp [cutT], ?_, by simp [cutT]⟩
    simpa [cutT] using hL
  | [q], k, a, hk, hab, hL => by
    refine ⟨Row.one [q] hab, rfl, by simpa [cutT] using hk, by simp [cutT], ?_, by simp [cutT]⟩
    simpa [cutT] using hL
  | q :: q' :: L, k, a, hk, hab, hL => by
    have hq := hL.mem q List.mem_cons_self
    have hs := List.pairwise_cons.1 hL.slots
    intro r
    by_cases hkc : k + 1 < c
    · have e : r = (q :: (cutT c b (k + 1) (q' :: L)).val.1, (cutT c b (k + 1) (q' :: L)).val.2.1, (cutT c b (k + 1) (q' :: L)).val.2.2) := by
        simp only [r]; rw [cutT]; simp [hkc]
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := cutT_spec c hc b (q' :: L) (k + 1) a hkc hab ⟨hs.2, fun x hx => hL.mem x (List.mem_cons_of_mem _ hx)⟩
      rw [e]
      have ne := cutT_nonempty c b (k + 1) q' L
      dsimp only at *
      generalize (cutT c b (k + 1) (q' :: L)).val = v at *
      refine ⟨?_, by rw [List.cons_append, i2], by rw [List.length_cons]; omega, i4, ?_, by rw [List.length_cons]; omega⟩
      · clear i2 i3 i4 i5 i6 ne
        obtain ⟨v₁, v₂, v₃⟩ := v
        dsimp only at i1 ⊢
        cases i1 with
        | one _ h => exact Row.one _ h
        | cons _ h1 h2 => exact Row.cons _ h1 h2
      · intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · have s := i5 _ List.mem_cons_self
          have sub : ∀ x ∈ v.1, x ∈ q' :: L := fun x hx => by rw [← i2]; exact List.mem_append_left _ hx
          have hb : q.1 ≤ v.2.1 := by
            rcases hv : v.1 with _ | ⟨x, l⟩
            · exact absurd hv ne
            · have hx : x ∈ v.1 := by rw [hv]; exact List.mem_cons_self
              exact ((hs.1 x (sub x hx)).le).trans (s.mem x hx).2
          exact ⟨List.pairwise_cons.2 ⟨fun x hx => hs.1 x (sub x hx), s.slots⟩, fun x hx => by
            rcases List.mem_cons.1 hx with rfl | hx
            · exact ⟨hq.1, hb⟩
            · exact s.mem x hx⟩
        · exact i5 g (List.mem_cons_of_mem _ hg)
    · have hk' : k + 1 = c := by omega
      have e : r = ([q], q.1, ⟨q.1, (cutT c b 0 (q' :: L)).val.2.1, (cutT c b 0 (q' :: L)).val.1⟩ :: (cutT c b 0 (q' :: L)).val.2.2) := by
        simp only [r]; rw [cutT]; simp [hkc]
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := cutT_spec c hc b (q' :: L) 0 q.1 hc hq.2 ⟨hs.2, fun x hx => ⟨hs.1 x hx, (hL.mem x (List.mem_cons_of_mem _ hx)).2⟩⟩
      rw [e]
      dsimp only at *
      generalize (cutT c b 0 (q' :: L)).val = v at *
      refine ⟨Row.cons [q] hq.1 i1, by rw [List.flatMap_cons, i2]; rfl, by simpa using hk'.le, ?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · simpa using i3
        · exact i4 g hg
      · intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact ⟨by simp, fun x hx => by rw [List.mem_singleton.1 hx]; exact ⟨hq.1, le_rfl⟩⟩
        · exact i5 g hg
      · rw [List.length_cons, add_mul, one_mul, List.length_cons]; omega
where
  /-- a list that is not empty gives a current range that is not empty -/
  cutT_nonempty (c : ℕ) (b : ℤ) (k : ℕ) (q : Pt) (L : List Pt) : (cutT c b k (q :: L)).val.1 ≠ [] := by
    cases L with
    | nil => simp [cutT]
    | cons q' L => rw [cutT]; by_cases h : k + 1 < c <;> simp [h]

/-! ### The division -/

variable {S A p : ℕ} {a b : ℤ} {L : List Pt}

/-- **D3.**  The ranges are consecutive from `a` to `b`, have together the points of the list, in order, and at most `cap` each; all but the last are full. -/
theorem divide_spec (hA : 1 ≤ A) (hS : 2 ≤ S) (hab : a ≤ b) (hL : Sorted a b L) : let R := (divideT S A p a b L).val
    Row a b R ∧ R.flatMap Range.pts = L ∧ (∀ g ∈ R, g.pts.length ≤ cap S A p ∧ Sorted g.a g.b g.pts) ∧ (R.length - 1) * cap S A p ≤ L.length := by
  intro R
  have hc := one_le_cap (p := p) hA hS
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cutT_spec (cap S A p) hc b L 0 a hc hab hL
  have e : R = ⟨a, (cutT (cap S A p) b 0 L).val.2.1, (cutT (cap S A p) b 0 L).val.1⟩ :: (cutT (cap S A p) b 0 L).val.2.2 := rfl
  rw [e]
  refine ⟨h1, by rw [List.flatMap_cons]; exact h2, fun g hg => ⟨?_, h5 g hg⟩, by simpa using h6⟩
  rcases List.mem_cons.1 hg with rfl | hg
  · simpa using h3
  · exact h4 g hg

/-- "**The number of groups is `O(1 + min(y, A))`**": at most `1 + 8 min(y, A)`, `y = p / S²`. -/
theorem divide_number (hA : 1 ≤ A) (hS : 2 ≤ S) (hab : a ≤ b) (hL : Sorted a b L) (hp : L.length ≤ p) : let N := (divideT S A p a b L).val.length
    (N - 1) * S ^ 2 ≤ 8 * p ∧ N ≤ 1 + 8 * A := by
  intro N
  have h1 := (divide_spec (p := p) hA hS hab hL).2.2.2
  have h2 := le_cap (p := p) hA hS
  change (N - 1) * cap S A p ≤ L.length at h1
  clear_value N
  have h3 : (N - 1) * max (A * S ^ 2) p ≤ 8 * A * p := by
    calc _ ≤ (N - 1) * (8 * A * cap S A p) := Nat.mul_le_mul_left _ h2
      _ = 8 * A * ((N - 1) * cap S A p) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (h1.trans hp)
  constructor
  · have h4 := (Nat.mul_le_mul_left (N - 1) (le_max_left (A * S ^ 2) p)).trans h3
    have h5 : A * ((N - 1) * S ^ 2) ≤ A * (8 * p) := by
      calc A * ((N - 1) * S ^ 2) = (N - 1) * (A * S ^ 2) := by ring
        _ ≤ _ := h4
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h5 hA
  · rcases Nat.eq_zero_or_pos p with rfl | hp0
    · have : L.length = 0 := by omega
      have h5 : (N - 1) * cap S A 0 = 0 := by omega
      have h6 := one_le_cap (p := 0) hA hS
      rcases Nat.mul_eq_zero.1 h5 with h | h <;> omega
    · have h4 := (Nat.mul_le_mul_left (N - 1) (le_max_right (A * S ^ 2) p)).trans h3
      have := Nat.le_of_mul_le_mul_right h4 hp0
      omega

/-- The points of a range are all points of the list in its slots. -/
theorem range_points {R : List Range} (hR : Row a b R) (h : ∀ g ∈ R, Sorted g.a g.b g.pts) : a ≤ b ∧ ∀ g ∈ R, (a ≤ g.a ∧ g.b ≤ b) ∧ inside g.a g.b (R.flatMap Range.pts) = g.pts := by
  have self : ∀ g : Range, Sorted g.a g.b g.pts → inside g.a g.b g.pts = g.pts := fun g hg =>
    List.filter_eq_self.2 fun q hq => by simpa using hg.mem q hq
  have none_ : ∀ (c d : ℤ) (l : List Pt), (∀ q ∈ l, d < q.1 ∨ q.1 ≤ c) → inside c d l = [] := fun c d l hl =>
    List.filter_eq_nil_iff.2 fun q hq => by have := hl q hq; simp only [decide_eq_true_eq]; omega
  have app : ∀ (c d : ℤ) (l l' : List Pt), inside c d (l ++ l') = inside c d l ++ inside c d l' := fun c d l l' => List.filter_append _ _
  induction hR with
  | one l hr =>
    refine ⟨hr, fun g hg => ?_⟩
    rw [List.mem_singleton.1 hg]
    exact ⟨⟨le_rfl, le_rfl⟩, by simpa using self _ (h _ List.mem_cons_self)⟩
  | @cons a c b l R hr hR ih =>
    obtain ⟨i0, i1⟩ := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    have sr := h ⟨a, c, l⟩ List.mem_cons_self
    dsimp only at sr
    refine ⟨hr.le.trans i0, fun g hg => ?_⟩
    rw [List.flatMap_cons, app]
    rcases List.mem_cons.1 hg with rfl | hg
    · refine ⟨⟨le_rfl, i0⟩, ?_⟩
      rw [self _ sr, none_ a c _ fun q hq => ?_, List.append_nil]
      obtain ⟨g', hg', hq⟩ := List.mem_flatMap.1 hq
      have a1 := (i1 g' hg').1
      have a2 := (h g' (List.mem_cons_of_mem _ hg')).mem q hq
      left; omega
    · obtain ⟨a1, a2⟩ := i1 g hg
      refine ⟨⟨by omega, a1.2⟩, ?_⟩
      rw [none_ g.a g.b l fun q hq => ?_, a2, List.nil_append]
      have := sr.mem q hq
      right; omega

/-- **D3, (26) and (27) in the form of `PHigh`.**  `L` are the points of the cell at its birth, at most `p`, `ev` the events of its life, at most `⌊S y⌋ = ⌊p / S⌋`.
The roles `G` are slabs `(role G).1 < s ≤ (role G).2`, each inside of one range of the division ("also valid for subslabs"), and no slot is in more than `c₀` of them. -/
theorem division (hA : 1 ≤ A) (hS : 2 ≤ S) (hab : a ≤ b) (hL : Sorted a b L) (hp : L.length ≤ p) {ev : List Pt} (hev : ev.length * S ≤ p)
    {N c₀ : ℕ} (role : Fin N → ℤ × ℤ) (hin : ∀ G, ∃ g ∈ (divideT S A p a b L).val, g.a ≤ (role G).1 ∧ (role G).2 ≤ g.b)
    (hc : ∀ x : ℤ, (Finset.univ.filter fun G => (role G).1 < x ∧ x ≤ (role G).2).card ≤ c₀) :
    High4.Division S A p c₀ (fun G => (inside (role G).1 (role G).2 L).length) fun G => (inside (role G).1 (role G).2 ev).length := by
  obtain ⟨h1, h2, h3, -⟩ := divide_spec (p := p) hA hS hab hL
  have h4 := (range_points h1 fun g hg => (h3 g hg).2).2
  have mass : ∀ l : List Pt, ∑ G, (inside (role G).1 (role G).2 l).length ≤ c₀ * l.length := by
    intro l
    induction l with
    | nil => simp [inside]
    | cons q l ih =>
      have e : ∀ G, (inside (role G).1 (role G).2 (q :: l)).length = (inside (role G).1 (role G).2 l).length + if (role G).1 < q.1 ∧ q.1 ≤ (role G).2 then 1 else 0 := by
        intro G; unfold inside; rw [List.filter_cons]; by_cases h : (role G).1 < q.1 ∧ q.1 ≤ (role G).2 <;> simp [h]
      rw [Finset.sum_congr rfl fun G _ => e G, Finset.sum_add_distrib, ← Finset.card_filter, List.length_cons]
      have := hc q.1
      nlinarith
  refine ⟨fun G => ?_, fun G => ?_, (mass L).trans (Nat.mul_le_mul_left _ hp), ?_⟩
  · obtain ⟨g, hg, hr⟩ := hin G
    have a1 : (inside (role G).1 (role G).2 L).length ≤ g.pts.length := by
      rw [← (h4 g hg).2, h2]
      exact (List.monotone_filter_right L fun q hq => by simp only [decide_eq_true_eq] at *; omega).length_le
    exact (Nat.mul_le_mul_left _ (a1.trans (h3 g hg).1)).trans (cap_le hA)
  · exact (Nat.mul_le_mul_right _ (List.length_filter_le _ _)).trans hev
  · calc _ ≤ c₀ * ev.length * S := Nat.mul_le_mul_right _ (mass ev)
      _ = c₀ * (ev.length * S) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hev

/-- (26): "Hence a large child ratio is at most `y/A`, with no such child if `y ≤ A`."  `m⁺` is at most the initial points and the events. -/
theorem roles_max (hA : 1 ≤ A) (hAS : 4 * A ≤ S) (hab : a ≤ b) (hL : Sorted a b L) (hp : L.length ≤ p) {ev : List Pt} (hev : ev.length * S ≤ p)
    {r : ℤ × ℤ} (hin : ∃ g ∈ (divideT S A p a b L).val, g.a ≤ r.1 ∧ r.2 ≤ g.b) : let m := (inside r.1 r.2 L).length + (inside r.1 r.2 ev).length
    m ≤ S ^ 2 ∨ m * A ≤ p :=
  High4.division_max (division (c₀ := 1) hA (by omega) hab hL hp hev (fun _ : Fin 1 => r) (fun _ => hin) fun x => (Finset.card_filter_le _ _).trans (by simp)) (by omega) hAS 0

/-- (27): "Therefore for the set of horizontal roles in either step `Σ m⁺ ≲ S² y`". -/
theorem roles_sum (hA : 1 ≤ A) (hS : 2 ≤ S) (hab : a ≤ b) (hL : Sorted a b L) (hp : L.length ≤ p) {ev : List Pt} (hev : ev.length * S ≤ p)
    {N c₀ : ℕ} (role : Fin N → ℤ × ℤ) (hin : ∀ G, ∃ g ∈ (divideT S A p a b L).val, g.a ≤ (role G).1 ∧ (role G).2 ≤ g.b)
    (hc : ∀ x : ℤ, (Finset.univ.filter fun G => (role G).1 < x ∧ x ≤ (role G).2).card ≤ c₀) :
    ∑ G, ((inside (role G).1 (role G).2 L).length + (inside (role G).1 (role G).2 ev).length) ≤ 2 * c₀ * p :=
  High4.division_sum (division hA hS hab hL hp hev role hin hc) (by omega)

end RangeLIS.Curve.Rates
