import RangeLIS.Curve.TAdoptStatements
import RangeLIS.Curve.RIndexGood

/-!
# T2 (10): one leg between any two dates of its life, `acrossGood`

**Paper:** `lem:adoptions`, `lem:edges`.

"For any two dates there screen the difference … use R1 and its list tree on the completed intervals, and the assumed operations on at most two partial intervals.  This gives the same flag bound and cost `≲ 1+b+P+k`."
* `plusT_spec`: two lists of answers added; the flags add up.
* `stored`: the completed intervals, their sum by telescoping, and that there are at most as many as events ("For each completed interval of `c>0` events").
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

/-! ### Lists of answers -/

/-- The answers `R` are right for `D` on the boxes `L`. -/
abbrev Tells (D : Mat) (L : List Box) (R : List (Option ℤ)) : Prop := List.Forall₂ (fun b o => ∀ c ∈ o, ∀ p j, b.Has p j → D p j = c) L R

theorem plusT_spec {D D' : Mat} : ∀ {L : List Box} {R R' : List (Option ℤ)}, Tells D L R → Tells D' L R' → Tells (fun p j => D p j + D' p j) L (plusT R R').val ∧
    (plusT R R').val.countP Option.isNone ≤ R.countP Option.isNone + R'.countP Option.isNone ∧ (plusT R R').cost ≤ L.length + 1
  | [], _, _, .nil, .nil => by simp [plusT, Tells]
  | b :: L, a :: R, a' :: R', .cons h1 h2, .cons h1' h2' => by
    obtain ⟨i1, i2, i3⟩ := plusT_spec h2 h2'
    simp only [plusT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons, List.countP_cons]
    refine ⟨.cons ?_ i1, ?_, by omega⟩
    · intro c hc p j h
      cases a <;> cases a' <;> simp at hc
      beta_reduce; rw [h1 _ rfl p j h, h1' _ rfl p j h, hc]
    · cases a <;> cases a' <;> simp <;> omega

theorem lessT_spec {α : Type} (f g : α → ℤ) : ∀ L : List α, (lessT (L.map f) (L.map g)).val = L.map (fun x => f x - g x) ∧ (lessT (L.map f) (L.map g)).cost = L.length + 1
  | [] => ⟨rfl, rfl⟩
  | x :: L => by
    obtain ⟨h1, h2⟩ := lessT_spec f g L
    simp only [List.map_cons, lessT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h1, h2, List.length_cons, true_and]; omega

/-- **The negative of a difference.** -/
theorem Screen.Good.neg {Q : Screen} {S : Shape} {D D' : Mat} {κ φ ρ : ℕ} (h : Q.Good S D κ φ ρ) (e : ∀ p j, D' p j = -D p j) : Q.neg.Good S D' (κ + 2) φ ρ where
  points L hL ho := by
    obtain ⟨a, b⟩ := h.points L hL ho
    simp only [Screen.neg, val_bind, cost_bind, val_mapL, cost_mapL, a, List.map_map, List.length_map]
    refine ⟨List.map_congr_left fun x _ => (e _ _).symm, ?_⟩
    have : (κ + 2) * (L.length + 1) = κ * (L.length + 1) + 2 * (L.length + 1) := by ring
    omega
  test L hL ho := by
    obtain ⟨a, b, c⟩ := h.test L hL ho
    simp only [Screen.neg, val_bind, cost_bind, val_mapL, cost_mapL]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.forall₂_map_right_iff]
      refine a.imp fun b o ho c hc p j hb => ?_
      cases o with
      | none => simp at hc
      | some v => simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hc; rw [e, ho v rfl p j hb, hc]
    · rw [List.countP_map]
      exact le_trans (List.countP_mono_left fun o _ h => by cases o <;> simp_all) b
    · have : (κ + 2) * (L.length + 1) = κ * (L.length + 1) + 2 * (L.length + 1) := by ring
      have := a.length_eq
      omega

/-! ### Events -/

theorem evs_add (ev : ℕ → ℕ) {u v w : ℕ} (h : u ≤ v) (h' : v ≤ w) : evs ev u v + evs ev v w = evs ev u w := Finset.sum_Ico_consecutive _ h h'

/-! ### The completed intervals -/

variable {E : Adopted} {S : Shape} {M : ℕ → Mat} {ev at_ : ℕ → ℕ} {now κ φ Pa H : ℕ}

/-- The stored comparisons of `k` completed intervals from the adoption `i` on. -/
theorem Adopted.Good.stored (h : E.Good S M ev at_ now κ φ Pa H) : ∀ k i, at_ (i + k) ≤ now → ∃ Ds : List (Mat × ℕ),
    List.Forall₂ (fun t D => Exact t S D.1 κ ∧ Masks S D.2 D.1 ∧ 1 ≤ D.2) (E.testsT k i).val Ds ∧ (∀ p j, matSum Ds p j = M (at_ (i + k)) p j - M (at_ i) p j) ∧
      countSum Ds = evs ev (at_ i) (at_ (i + k)) ∧ k ≤ countSum Ds ∧ (E.testsT k i).cost = k + 1
  | 0, i, _ => ⟨[], by simp [Adopted.testsT], fun p j => by simp [matSum], by simp [countSum, evs], by simp [countSum], rfl⟩
  | k + 1, i, hi => by
    have e : i + (k + 1) = i + 1 + k := by ring
    rw [e] at hi ⊢
    obtain ⟨Ds, d1, d2, d3, d4, d5⟩ := h.stored k (i + 1) hi
    have m := h.dates.monotone
    have a1 : at_ (i + 1) ≤ now := (m (by omega)).trans hi
    obtain ⟨c1, c2⟩ := h.index i a1
    have le : at_ i ≤ at_ (i + 1) := m (by omega)
    refine ⟨(fun p j => M (at_ (i + 1)) p j - M (at_ i) p j, evs ev (at_ i) (at_ (i + 1))) :: Ds, ?_, fun p j => ?_, ?_, ?_, ?_⟩
    · simp only [Adopted.testsT, val_bind, val_pure]
      exact .cons ⟨c2, (h.path _ _ (m (Nat.zero_le _)) le a1).masks, c1⟩ d1
    · have := d2 p j
      simp only [matSum, List.map_cons, List.sum_cons] at this ⊢
      rw [this]; ring
    · rw [← evs_add ev le (m (show i + 1 ≤ i + 1 + k by omega)), ← d3]; simp only [countSum, List.map_cons, List.sum_cons]
    · simp only [countSum, List.map_cons, List.sum_cons] at d4 ⊢; omega
    · simp only [Adopted.testsT, cost_bind, cost_tick, cost_pure, d5]; omega

/-- **One leg between any two dates.** -/
def acrossGood : {P // AcrossGood P} := by
  obtain ⟨P₁, h₁⟩ := sumGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => 6 * κ + 2 * P₁.unit n κ + 14 := by cheap
  refine ⟨P, fun n κ φ Pa H now r₀ r₁ c₀ c₁ E M ev at_ hr hr' hc hc' h v s hv hv' hs hs' => ?_⟩
  have hP := hP n κ
  beta_reduce at hP
  have m := h.dates.monotone
  -- two dates in order
  have key : ∀ u t, at_ 0 ≤ u → u ≤ t → t ≤ now → (E.screen u t).Good (full r₀ r₁ c₀ c₁) (fun p j => M t p j - M u p j) (P.unit n κ - 2) ((φ + 2) * evs ev u t) (P.unit n κ * (Pa + evs ev u t)) := by
    intro u t hu hut ht
    have pa := h.allow.2
    constructor
    · intro L hL ho
      obtain ⟨a1, a2⟩ := h.now_ u hu (hut.trans ht) L hL ho
      obtain ⟨b1, b2⟩ := h.now_ t (hu.trans hut) ht L hL ho
      obtain ⟨c1, c2⟩ := lessT_spec (fun x : ℤ × ℤ => M t x.1 x.2) (fun x => M u x.1 x.2) L
      simp only [Adopted.screen, Adopted.pointsT, val_bind, cost_bind, a1, b1]
      refine ⟨c1, ?_⟩
      rw [c2]
      have k1 : (2 * κ + 1) * (L.length + 1) ≤ (P.unit n κ - 2) * (L.length + 1) := Nat.mul_le_mul_right _ (by omega)
      have k2 : (2 * κ) * (Pa + evs ev u t) ≤ P.unit n κ * (Pa + evs ev u t) := Nat.mul_le_mul_right _ (by omega)
      nlinarith [Nat.zero_le (κ * evs ev u t)]
    · intro L hL ho
      obtain ⟨i1, i2, i3⟩ := h.find u hu (hut.trans ht)
      obtain ⟨j1, j2, j3⟩ := h.find t (hu.trans hut) ht
      simp only [Adopted.screen, Adopted.testT, val_bind, cost_bind]
      generalize (E.find u).val = i at *
      generalize (E.find t).val = j at *
      have ij : i ≤ j := by by_contra hc; have := m (show j + 1 ≤ i by omega); omega
      have k0 : (P.unit n κ) * (L.length + 1) ≤ (P.unit n κ - 2) * (L.length + 1) + 2 * (L.length + 1) := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      by_cases hji : j ≤ i
      · obtain rfl : i = j := by omega
        rw [if_pos hji]
        obtain ⟨a1, a2, a3⟩ := h.near i u t i1 hut j2.le ht L hL ho
        refine ⟨a1, a2.trans (Nat.mul_le_mul_right _ (by omega)), ?_⟩
        have k1 : (κ + 1) * (L.length + 1) ≤ (P.unit n κ - 2) * (L.length + 1) := Nat.mul_le_mul_right _ (by omega)
        have k2 : (3 * κ) * (Pa + evs ev u t) ≤ P.unit n κ * (Pa + evs ev u t) := Nat.mul_le_mul_right _ (by omega)
        have k3 : κ * 1 ≤ κ * Pa := Nat.mul_le_mul_left _ pa
        have k4 : (3 * κ) * (Pa + evs ev u t) = 3 * (κ * Pa) + 3 * κ * evs ev u t := by ring
        have k5 : κ * (L.length + 1 + Pa) = κ * (L.length + 1) + κ * Pa := by ring
        have k6 : (κ + 1) * (L.length + 1) = κ * (L.length + 1) + (L.length + 1) := by ring
        omega
      · rw [if_neg hji]
        have e : i + 1 + (j - (i + 1)) = j := by omega
        have a1 : at_ (i + 1) ≤ at_ j := m (by omega)
        obtain ⟨v1, v2⟩ := h.date (i + 1) (a1.trans (j1.trans ht))
        obtain ⟨w1, w2⟩ := h.date j (j1.trans ht)
        obtain ⟨Ds, d1, d2, d3, d4, d5⟩ := h.stored (j - (i + 1)) (i + 1) (by rw [e]; exact j1.trans ht)
        rw [e] at d2 d3
        obtain ⟨a1', a2, a3⟩ := h.near i u (at_ (i + 1)) i1 i2.le le_rfl (a1.trans (j1.trans ht)) L hL ho
        obtain ⟨b1, b2, b3⟩ := (h₁ n κ r₀ r₁ c₀ c₁ _ Ds hr hr' hc hc' d1).test L hL ho
        obtain ⟨c1, c2, c3⟩ := h.near j (at_ j) t le_rfl j1 j2.le ht L hL ho
        obtain ⟨p1, p2, p3⟩ := plusT_spec a1' b1
        obtain ⟨q1, q2, q3⟩ := plusT_spec p1 c1
        simp only [val_bind, cost_bind, v1, w1]
        have ks : evs ev u (at_ (i + 1)) + evs ev (at_ (i + 1)) (at_ j) + evs ev (at_ j) t = evs ev u t := by
          rw [evs_add ev i2.le a1, evs_add ev (i2.le.trans a1) j1]
        have ec : countSum Ds = evs ev (at_ (i + 1)) (at_ j) := d3
        rw [ec] at b2 b3 d4
        set k := evs ev u t
        set x := evs ev u (at_ (i + 1))
        set y := evs ev (at_ (i + 1)) (at_ j)
        set z := evs ev (at_ j) t
        refine ⟨q1.imp fun b o ho c hc p j' hb => ?_, ?_, ?_⟩
        · rw [← ho c hc p j' hb]; beta_reduce; rw [d2]; ring
        · have : (φ + 2) * k = φ * x + φ * z + 2 * y + (φ * y + 2 * x + 2 * z) := by rw [← ks]; ring
          omega
        · have k1 : (2 * κ + P₁.unit n κ + 2) * (L.length + 1) ≤ (P.unit n κ - 2) * (L.length + 1) := Nat.mul_le_mul_right _ (by omega)
          have k2 : (6 * κ + P₁.unit n κ + 2) * (Pa + k) ≤ P.unit n κ * (Pa + k) := Nat.mul_le_mul_right _ (by omega)
          have k3 : κ * 1 ≤ κ * Pa := Nat.mul_le_mul_left _ pa
          have k4 : (6 * κ + P₁.unit n κ + 2) * (Pa + k) = 6 * (κ * Pa) + 6 * κ * k + P₁.unit n κ * Pa + P₁.unit n κ * k + 2 * Pa + 2 * k := by ring
          have k5 : κ * (L.length + 1 + Pa) = κ * (L.length + 1) + κ * Pa := by ring
          have k6 : (2 * κ + P₁.unit n κ + 2) * (L.length + 1) = 2 * (κ * (L.length + 1)) + P₁.unit n κ * (L.length + 1) + 2 * (L.length + 1) := by ring
          have k7 : P₁.unit n κ * y ≤ P₁.unit n κ * k := Nat.mul_le_mul_left _ (by omega)
          omega
  unfold Adopted.between
  have pu : P.unit n κ - 2 + 2 = P.unit n κ := by omega
  split_ifs with hvs
  · have := key v s hv hvs hs'
    rw [min_eq_left hvs, max_eq_right hvs]
    refine ⟨fun L hL ho => ⟨(this.points L hL ho).1, (this.points L hL ho).2.trans ?_⟩, fun L hL ho => ⟨(this.test L hL ho).1, (this.test L hL ho).2.1, (this.test L hL ho).2.2.trans ?_⟩⟩ <;>
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  · have := (key s v hs (by omega) hv').neg (D' := fun p j => M s p j - M v p j) fun p j => by ring
    rw [min_eq_right (by omega), max_eq_left (by omega)]
    rwa [pu] at this

end RangeLIS.Curve
