import RangeLIS.Curve.RLegs

/-!
# The short proof, §11.1 "All pairs feasible": **lem:steep** (a), (b), (c)

"Let `Ω = 8(n+2)²`. We extend transfers and legs to all pairs (eq:steep): `T(x,z) = -Ω (x-z)` for `x > z`, `A(x,p) = -Ω (x-p₂)` for `x > p₂`, `C(p,z) = -Ω (p₂-z)` for `z < p₂`.  The scores `ch(v,(b,z))` from a fixed vertex `v`, a *source*, are extended in the same way as `C(v,z)`."

| text | here |
|---|---|
| the points of the slab, `ch(u,v)` | `Z : List Point` with `Sorted Z` (one point in a slot) and different heights; `score Z u v` (`PaperText.E.ch_eq_score`: the same number) |
| `A`, `C` extended | `legFirst Z a mk Ω`, `legSecond Z b mk Ω` of `Curve/RBirthDefs.lean`, `mk p` the pivots |
| `T` extended | `transfer Z a b Ω`; it is `legFirst` for the pivots `(b,z)` and `legSecond` for the pivots `(a,x)`, by `rfl` |
| `ch(v,(b,·))` extended | `source Z b Ω v`; it is a row of `legSecond` |
| "ordered, with all pairs feasible" | `Rising (full …)` |
| "an event changes them by a patch, the same one as before" | `Edit (full …) _ _ A`, `A` = the pairs that were feasible and change |

An antichain by increasing heights is `Northwest`; that is weaker: heights and slots may repeat.  So the transfer calculation of lem:fixed, whose names `(a,x)` are no antichain (referee, F1), is covered, too.
`Ω` is any number larger than the range of heights; `Om n` is the one of the paper.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open WaveLIS
open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed Edit Top Wins)
open RangeLIS.BelowHalf.Ord (Northwest column_nw gridMask gridMask_ok)
open RangeLIS.BelowHalf.Sel (Marks)

/-- `Ω = 8 (n+2)²`. -/
def Om (n : ℕ) : ℤ := 8 * ((n : ℤ) + 2) ^ 2

theorem Om_big (n : ℕ) : (n : ℤ) < Om n ∧ 2 ≤ Om n := by
  unfold Om; constructor <;> nlinarith [Int.natCast_nonneg n]

/-- The extended transfer of the slab `(a,b]`. -/
def transfer (Z : List Point) (a b Ω : ℤ) : Mat := fun x z => if x ≤ z then score Z (a, x) (b, z) else -Ω * (x - z)

/-- The extended scores from the source `v` to the vertices `(b,z)`. -/
def source (Z : List Point) (b Ω : ℤ) (v : Point) : ℤ → ℤ := fun z => if v.2 ≤ z then score Z v (b, z) else -Ω * (v.2 - z)

theorem transfer_first (Z : List Point) (a b Ω : ℤ) : transfer Z a b Ω = legFirst Z a (fun z => (b, z)) Ω := rfl

theorem transfer_second (Z : List Point) (a b Ω : ℤ) : transfer Z a b Ω = legSecond Z b (fun x => (a, x)) Ω := rfl

theorem source_second (Z : List Point) (b Ω : ℤ) (v : ℤ → Point) : (fun i => source Z b Ω (v i)) = legSecond Z b v Ω := rfl

/-- The heights of the transfer profile of the start `x`: it is the source `(a,x)`. -/
theorem source_transfer (Z : List Point) (a b Ω x : ℤ) : source Z b Ω (a, x) = transfer Z a b Ω x := rfl

/-! ### The marks -/

theorem marks_ends {a b : ℤ} (hab : a ≤ b) (z₀ z₁ : ℤ) : Marks a b z₀ z₁ fun z => (b, z) := ⟨fun _ _ _ => ⟨hab, le_rfl⟩, column_nw b _⟩

/-- Sources need no bound in the west: the last one is the furthest west. -/
theorem marks_sources {b i₀ i₁ : ℤ} {v : ℤ → Point} (nw : Northwest (fun i => i₀ ≤ i ∧ i ≤ i₁) v) (h : ∀ i, i₀ ≤ i → i ≤ i₁ → (v i).1 ≤ b) : Marks (v i₁).1 b i₀ i₁ v :=
  ⟨fun i h1 h2 => ⟨(nw i i₁ ⟨h1, h2⟩ ⟨h1.trans h2, le_rfl⟩ h2).1, h i h1 h2⟩, nw⟩

/-! ### (a) -/

variable {Z Z' : List Point} {a b Ω p₀ p₁ : ℤ} {mk : ℤ → Point}

/-- **lem:steep (a), the order**: "The extended scores are ordered, with all pairs feasible": the transfer, the first legs, the second legs, and the family of the sources `v i`. -/
theorem steep_a_order (hZ : Sorted Z) (hn : (Z.map Prod.snd).Nodup) (hΩ : 1 ≤ Ω) (x₀ x₁ z₀ z₁ : ℤ) (hab : a ≤ b) (hm : Marks a b p₀ p₁ mk) :
    Rising (full x₀ x₁ z₀ z₁) (transfer Z a b Ω) ∧ Rising (full x₀ x₁ p₀ p₁) (legFirst Z a mk Ω) ∧ Rising (full p₀ p₁ z₀ z₁) (legSecond Z b mk Ω) ∧
      ∀ (i₀ i₁ : ℤ) (v : ℤ → Point), Northwest (fun i => i₀ ≤ i ∧ i ≤ i₁) v → (∀ i, i₀ ≤ i → i ≤ i₁ → (v i).1 ≤ b) → Rising (full i₀ i₁ z₀ z₁) fun i => source Z b Ω (v i) :=
  ⟨first_rising hZ hn (marks_ends hab z₀ z₁) hΩ _ _, first_rising hZ hn hm hΩ _ _, second_rising hZ hn hm hΩ _ _,
    fun _ _ _ nw h => second_rising hZ hn (marks_sources nw h) hΩ _ _⟩

theorem changed_le (hZ : Sorted Z) {z u v : Point} (h : score (Z.erase z) u v < score Z u v) : u.2 ≤ v.2 := by
  have := changed_dom hZ (z := z) (p := u) (q := v) h
  exact this.1.2.le.trans this.2.2

/-- The extended scores of two families of vertices: rows `x`, columns `p`. -/
theorem first_same (hZ : Sorted Z) (hm : Marks a b p₀ p₁ mk) (z : Point) (x₀ x₁ : ℤ) :
    Edit (full x₀ x₁ p₀ p₁) (legFirst (Z.erase z) a mk Ω) (legFirst Z a mk Ω) fun x p =>
      ((x₀ ≤ x ∧ x ≤ x₁) ∧ p₀ ≤ p ∧ p ≤ p₁) ∧ x ≤ (mk p).2 ∧ score (Z.erase z) (a, x) (mk p) < score Z (a, x) (mk p) := by
  convert first_edit hZ hm z x₀ x₁ Ω using 3 with x p
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, changed_le hZ h.2, h.2⟩⟩

theorem second_same (hZ : Sorted Z) (hm : Marks a b p₀ p₁ mk) (z : Point) (z₀ z₁ : ℤ) :
    Edit (full p₀ p₁ z₀ z₁) (legSecond (Z.erase z) b mk Ω) (legSecond Z b mk Ω) fun p j =>
      ((p₀ ≤ p ∧ p ≤ p₁) ∧ z₀ ≤ j ∧ j ≤ z₁) ∧ (mk p).2 ≤ j ∧ score (Z.erase z) (mk p) (b, j) < score Z (mk p) (b, j) := by
  convert second_edit hZ hm z z₀ z₁ Ω using 3 with p j
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, changed_le hZ h.2, h.2⟩⟩

/-- **lem:steep (a), the patch**: "an event changes them by a patch, the same one as before".  `Z` is the state with the point `z`, `Z.erase z` the one without.  The patch is the set of the feasible pairs whose score changes; no pair that was added belongs to it. -/
theorem steep_a_patch (hZ : Sorted Z) (z : Point) (x₀ x₁ z₀ z₁ : ℤ) (hab : a ≤ b) (hm : Marks a b p₀ p₁ mk) :
    Edit (full x₀ x₁ z₀ z₁) (transfer (Z.erase z) a b Ω) (transfer Z a b Ω)
        (fun x j => ((x₀ ≤ x ∧ x ≤ x₁) ∧ z₀ ≤ j ∧ j ≤ z₁) ∧ x ≤ j ∧ score (Z.erase z) (a, x) (b, j) < score Z (a, x) (b, j)) ∧
      Edit (full x₀ x₁ p₀ p₁) (legFirst (Z.erase z) a mk Ω) (legFirst Z a mk Ω)
        (fun x p => ((x₀ ≤ x ∧ x ≤ x₁) ∧ p₀ ≤ p ∧ p ≤ p₁) ∧ x ≤ (mk p).2 ∧ score (Z.erase z) (a, x) (mk p) < score Z (a, x) (mk p)) ∧
      Edit (full p₀ p₁ z₀ z₁) (legSecond (Z.erase z) b mk Ω) (legSecond Z b mk Ω)
        (fun p j => ((p₀ ≤ p ∧ p ≤ p₁) ∧ z₀ ≤ j ∧ j ≤ z₁) ∧ (mk p).2 ≤ j ∧ score (Z.erase z) (mk p) (b, j) < score Z (mk p) (b, j)) ∧
      ∀ (i₀ i₁ : ℤ) (v : ℤ → Point), Northwest (fun i => i₀ ≤ i ∧ i ≤ i₁) v → (∀ i, i₀ ≤ i → i ≤ i₁ → (v i).1 ≤ b) →
        Edit (full i₀ i₁ z₀ z₁) (fun i => source (Z.erase z) b Ω (v i)) (fun i => source Z b Ω (v i))
          fun i j => ((i₀ ≤ i ∧ i ≤ i₁) ∧ z₀ ≤ j ∧ j ≤ z₁) ∧ (v i).2 ≤ j ∧ score (Z.erase z) (v i) (b, j) < score Z (v i) (b, j) :=
  ⟨first_same hZ (marks_ends hab z₀ z₁) z x₀ x₁, first_same hZ hm z x₀ x₁, second_same hZ hm z z₀ z₁, fun _ _ _ nw h => second_same hZ (marks_sources nw h) z z₀ z₁⟩

/-- **`k` events are `k` signed patches through ordered states** (`Path`), for the four kinds of scores. -/
theorem steep_a_path {k : ℕ} (h : Dates k Z Z') (hΩ : 1 ≤ Ω) (x₀ x₁ z₀ z₁ : ℤ) (hab : a ≤ b) (hm : Marks a b p₀ p₁ mk) :
    Path (full x₀ x₁ z₀ z₁) k (transfer Z a b Ω) (transfer Z' a b Ω) ∧ Path (full x₀ x₁ p₀ p₁) k (legFirst Z a mk Ω) (legFirst Z' a mk Ω) ∧
      Path (full p₀ p₁ z₀ z₁) k (legSecond Z b mk Ω) (legSecond Z' b mk Ω) ∧
      ∀ (i₀ i₁ : ℤ) (v : ℤ → Point), Northwest (fun i => i₀ ≤ i ∧ i ≤ i₁) v → (∀ i, i₀ ≤ i → i ≤ i₁ → (v i).1 ≤ b) →
        Path (full i₀ i₁ z₀ z₁) k (fun i => source Z b Ω (v i)) fun i => source Z' b Ω (v i) :=
  ⟨(legPath k Z Z' a b x₀ x₁ z₀ z₁ z₀ z₁ Ω _ h (marks_ends hab z₀ z₁) hΩ).1, (legPath k Z Z' a b x₀ x₁ p₀ p₁ z₀ z₁ Ω mk h hm hΩ).1, (legPath k Z Z' a b x₀ x₁ p₀ p₁ z₀ z₁ Ω mk h hm hΩ).2,
    fun i₀ i₁ v nw hv => (legPath k Z Z' _ b x₀ x₁ i₀ i₁ z₀ z₁ Ω v h (marks_sources nw hv) hΩ).2⟩

/-! ### (b) -/

/-- A score is at most the difference of the heights. -/
theorem score_heights (hZ : Sorted Z) (hn : (Z.map Prod.snd).Nodup) {u v : Point} (h : u.2 ≤ v.2) : score Z u v ≤ v.2 - u.2 := by
  have h1 := down_near hZ hn u.1 h v
  have h2 : score Z (u.1, v.2) v = 0 := score_flat le_rfl
  have e : ((u.1, u.2) : Point) = u := rfl
  rw [h2, e] at h1; omega

theorem down {c d : ℤ} (hΩ : 1 ≤ Ω) (h : c < d) : -Ω * (d - c) ≤ -Ω := by nlinarith

/-- **lem:steep (b)**: "Let `x ≤ z`. Then `A(x,p) + C(p,z) ≤ T(x,z)` for every vertex `p` of the slab, and equality is possible only if `x ≤ p₂ ≤ z`."  All heights are in a range `h₀ … h₁` that is shorter than `Ω`. -/
theorem steep_b (hZ : Sorted Z) (hn : (Z.map Prod.snd).Nodup) {h₀ h₁ : ℤ} (hΩ : h₁ - h₀ < Ω) {x z p : ℤ} (hp : a ≤ (mk p).1 ∧ (mk p).1 ≤ b) (hp' : h₀ ≤ (mk p).2 ∧ (mk p).2 ≤ h₁)
    (hx : h₀ ≤ x) (hxz : x ≤ z) (hz : z ≤ h₁) :
    legFirst Z a mk Ω x p + legSecond Z b mk Ω p z ≤ transfer Z a b Ω x z ∧
      (legFirst Z a mk Ω x p + legSecond Z b mk Ω p z = transfer Z a b Ω x z → x ≤ (mk p).2 ∧ (mk p).2 ≤ z) := by
  have pos := score_pos Z (a, x) (b, z)
  have one : 1 ≤ Ω := by omega
  unfold legFirst legSecond transfer
  rw [if_pos hxz]
  by_cases c1 : x ≤ (mk p).2 <;> by_cases c2 : (mk p).2 ≤ z
  · rw [if_pos c1, if_pos c2]
    exact ⟨score_join hZ (⟨hp.1, c1⟩ : ((a, x) : Point) ≤ mk p) (⟨hp.2, c2⟩ : mk p ≤ ((b, z) : Point)), fun _ => ⟨c1, c2⟩⟩
  · rw [if_pos c1, if_neg c2]
    have := score_heights hZ hn (u := (a, x)) (v := mk p) c1
    have := down one (not_le.1 c2)
    simp only at *
    omega
  · rw [if_neg c1, if_pos c2]
    have := score_heights hZ hn (u := mk p) (v := (b, z)) c2
    have := down one (not_le.1 c1)
    simp only at *
    omega
  · omega

/-! ### (c) -/

/-- **eq:route** on lists: the longest chain from `v` to `(b,z)` passes the cut `c` at a height between. -/
theorem route (hZ : Sorted Z) {c z : ℤ} {v : Point} (hv : v.1 ≤ c) (hc : c ≤ b) (hz : v.2 ≤ z) : ∃ s, v.2 ≤ s ∧ s ≤ z ∧ score Z v (b, z) = score Z v (c, s) + score Z (c, s) (b, z) := by
  obtain ⟨C, hC, e⟩ := realize hZ v (b, z)
  obtain ⟨h1, h2, h3⟩ := split_vertical hZ hC e ⟨hv.trans hc, hz⟩ c hv hc
  exact ⟨(witness C v c).2, h1.2, h2.2, h3⟩

/-- **lem:steep (c)**: "Let `a ≤ a' ≤ b`, let `v` be a vertex with `v₁ ≤ a'`, and let `F(x) = ch(v,(a',x))` and `F'(z) = ch(v,(b,z))` be extended. Let `T` be the extended transfer of `(a',b]`. Then `F'(z) = max_x (F(x) + T(x,z))` over all heights `x` of a range that contains `v₂` and `z`. The least best `x` is at most `z`." -/
theorem steep_c (hZ : Sorted Z) (hn : (Z.map Prod.snd).Nodup) {h₀ h₁ : ℤ} (hΩ : h₁ - h₀ < Ω) (two : 2 ≤ Ω) {c : ℤ} {v : Point} (hv : v.1 ≤ c) (hc : c ≤ b) (hv' : h₀ ≤ v.2 ∧ v.2 ≤ h₁) :
    Top (full h₀ h₁ h₀ h₁) (source Z c Ω v) (transfer Z c b Ω) (source Z b Ω v) ∧
      ∀ z x, h₀ ≤ z → z ≤ h₁ → IsLeast {x | Wins (full h₀ h₁ h₀ h₁) (source Z c Ω v) (transfer Z c b Ω) (source Z b Ω v) x z} x → x ≤ z := by
  have one : 1 ≤ Ω := by omega
  have hit : ∀ z, h₀ ≤ z → z ≤ h₁ → ∃ x, x ≤ z ∧ Wins (full h₀ h₁ h₀ h₁) (source Z c Ω v) (transfer Z c b Ω) (source Z b Ω v) x z := fun z z1 z2 => by
    by_cases h : v.2 ≤ z
    · obtain ⟨s, s1, s2, e⟩ := route hZ hv hc h
      refine ⟨s, s2, feas_full.2 ⟨⟨by omega, by omega⟩, z1, z2⟩, ?_⟩
      unfold source transfer
      rw [if_pos h, if_pos s1, if_pos s2, e]
    · refine ⟨z, le_rfl, feas_full.2 ⟨⟨z1, z2⟩, z1, z2⟩, ?_⟩
      unfold source transfer
      rw [if_neg h, if_neg h, if_pos le_rfl, score_flat (u := (c, z)) (v := (b, z)) le_rfl, add_zero]
  refine ⟨⟨fun x z f => ?_, fun z hz => ?_⟩, fun z x z1 z2 h => ?_⟩
  · obtain ⟨⟨x1, x2⟩, z1, z2⟩ := feas_full.1 f
    have pos := score_pos Z v (b, z)
    have hF := fun h : v.2 ≤ x => score_heights hZ hn (u := v) (v := (c, x)) h
    have hT := fun h : x ≤ z => score_heights hZ hn (u := (c, x)) (v := (b, z)) h
    simp only at hF hT
    unfold source transfer
    by_cases q1 : v.2 ≤ x <;> by_cases q2 : x ≤ z
    · rw [if_pos q1, if_pos q2, if_pos (q1.trans q2)]
      exact score_join hZ (⟨hv, q1⟩ : v ≤ ((c, x) : Point)) (⟨hc, q2⟩ : ((c, x) : Point) ≤ (b, z))
    · rw [if_pos q1, if_neg q2]
      have := hF q1
      have := down one (not_le.1 q2)
      split_ifs with q3
      · omega
      · nlinarith
    · rw [if_neg q1, if_pos q2]
      have := hT q2
      have := down one (not_le.1 q1)
      split_ifs with q3
      · omega
      · nlinarith
    · rw [if_neg q1, if_neg q2, if_neg (by omega)]
      exact le_of_eq (by ring)
  · obtain ⟨z1, z2⟩ := col_full.1 hz
    obtain ⟨x, -, w⟩ := hit z z1 z2
    exact ⟨x, w.1, w.2⟩
  · obtain ⟨y, y1, w⟩ := hit z z1 z2
    exact (h.2 w).trans y1

/-- For (iii) of def:calculation: "Profiles grow by at most `Ω` from a height to the next and do not fall." -/
theorem source_grow (hZ : Sorted Z) (hn : (Z.map Prod.snd).Nodup) (hΩ : 1 ≤ Ω) {v : Point} (hv : v.1 ≤ b) (z : ℤ) : source Z b Ω v z ≤ source Z b Ω v (z + 1) ∧ source Z b Ω v (z + 1) ≤ source Z b Ω v z + Ω := by
  unfold source
  by_cases h : v.2 ≤ z
  · rw [if_pos h, if_pos (h.trans (by omega))]
    have h1 := up_near hZ hn b (show z ≤ z + 1 by omega) v
    have h2 := score_join hZ (⟨hv, h⟩ : v ≤ ((b, z) : Point)) (⟨le_rfl, by simp⟩ : ((b, z) : Point) ≤ (b, z + 1))
    have h3 := score_pos Z (b, z) (b, z + 1)
    omega
  · rw [if_neg h]
    by_cases h' : v.2 ≤ z + 1
    · obtain e : v.2 = z + 1 := by omega
      rw [if_pos h', score_flat (by simp [e]), e]
      constructor <;> nlinarith
    · rw [if_neg h']
      constructor <;> nlinarith

end RangeLIS.Short
