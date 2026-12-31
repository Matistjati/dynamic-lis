import RangeLIS.Short.LegRectsFam
import RangeLIS.Curve.LTextCost

/-!
# Static scores of sources, part 5: the reads

**Paper (short proof):** `lem:static-scores`, as `lem:static-index` (b) uses it: "\Cref{lem:static-scores} gives the scores."
-/

set_option autoImplicit false

namespace RangeLIS.Short.LegRects

open RangeLIS.Steps
open WaveLIS
open RangeLIS.Curve (Pts pivot pivot_get pivot_mem score_relabel)
open RangeLIS.Curve.Text (L unit_le lt_L pow_mono six_le)
open DynLIS.CubeBlock (snapOps snapGood)
open DynLIS.CubeOuter (Price lg)

/-- **The sources**: vertices of the closed slab, by increasing heights, and not increasing slots. -/
structure Sources (ps : List Point) (a b c₀ c₁ : ℤ) : Prop where
  inside : ∀ v ∈ ps, (a ≤ v.1 ∧ v.1 ≤ b) ∧ c₀ ≤ v.2 ∧ v.2 ≤ c₁
  chain : ps.Pairwise fun v v' => v'.1 ≤ v.1 ∧ v.2 < v'.2

variable {Z ps : List Point} {a b c₀ c₁ : ℤ}

/-- An antichain is such a list. -/
theorem sources_of_pivots (h : Curve.Pivots ps a b c₀ c₁) : Sources ps a b c₀ c₁ := ⟨h.inside, h.chain.imp fun l => ⟨l.1.le, l.2⟩⟩

theorem src_lt (hp : Sources ps a b c₀ c₁) {p q : ℤ} (h0 : 0 ≤ p) (h : p < q) (h1 : q ≤ (ps.length : ℤ) - 1) : (pivot ps q).1 ≤ (pivot ps p).1 ∧ (pivot ps p).2 < (pivot ps q).2 := by
  have a1 := pivot_get (ps := ps) (p := p) ⟨h0, by omega⟩
  have a2 := pivot_get (ps := ps) (p := q) ⟨by omega, h1⟩
  obtain ⟨i1, e1⟩ := List.getElem?_eq_some_iff.1 a1
  obtain ⟨i2, e2⟩ := List.getElem?_eq_some_iff.1 a2
  have := List.pairwise_iff_getElem.1 hp.chain p.toNat q.toNat i1 i2 (by omega)
  rwa [e1, e2] at this

/-- There are at most as many sources as heights. -/
theorem src_few (hp : Sources ps a b c₀ c₁) (hc : c₀ ≤ c₁) : (ps.length : ℤ) ≤ c₁ - c₀ + 1 := by
  have up : ∀ k : ℕ, (k : ℤ) ≤ (ps.length : ℤ) - 1 → c₀ + k ≤ (pivot ps k).2 := fun k => by
    induction k with
    | zero => intro h; simpa using (hp.inside _ (pivot_mem (ps := ps) (p := 0) ⟨le_rfl, h⟩)).2.1
    | succ k ih =>
      intro h
      have := ih (by push_cast at h; omega)
      have l := (src_lt hp (p := k) (q := (k + 1 : ℕ)) (by omega) (by push_cast; omega) h).2
      push_cast at l ⊢; omega
  by_cases h0 : ps.length = 0
  · omega
  · have h := up (ps.length - 1) (by omega)
    have h' := (hp.inside _ (pivot_mem (ps := ps) (p := (ps.length - 1 : ℕ)) ⟨by omega, by omega⟩)).2.2
    omega

/-- The new sources, one by one. -/
theorem srcsT_spec (w a c₀ : ℤ) : ∀ (ps : List Point) (k : ℤ), (srcsT w a c₀ k ps).cost = ps.length + 1 ∧ (srcsT w a c₀ k ps).val.length = ps.length ∧
    ∀ i : ℕ, (srcsT w a c₀ k ps).val[i]? = ps[i]?.map fun v => (w * (v.1 - a) + (k - i), 2 * (v.2 - c₀) + 1)
  | [], k => ⟨rfl, rfl, fun i => by simp [srcsT]⟩
  | v :: ps, k => by
    obtain ⟨h1, h2, h3⟩ := srcsT_spec w a c₀ ps (k - 1)
    refine ⟨?_, ?_, fun i => ?_⟩
    · simp only [srcsT, cost_bind, cost_tick, cost_pure, h1, List.length_cons]; omega
    · simp only [srcsT, val_bind, val_pure, List.length_cons, h2]
    · simp only [srcsT, val_bind, val_pure]
      cases i with
      | zero => simp
      | succ i => rw [List.getElem?_cons_succ, List.getElem?_cons_succ, h3 i]; push_cast; congr 1; funext v; rw [show k - 1 - (i : ℤ) = k - (i + 1) by ring]

/-- A grid of about `n²` slots costs a power of the logarithm, too. -/
theorem unit_square (P : Price) : ∃ β, ∀ n N : ℕ, N ≤ 4 * (n + 2) ^ 2 → P.unit N 0 ≤ L n ^ β := by
  refine ⟨P.c + 2 * P.e, fun n N h => ?_⟩
  have six := six_le n
  have big : N + 2 < 2 ^ (2 * L n) := by
    have t := lt_L n
    have : 2 ^ (2 * L n) = 2 ^ L n * 2 ^ L n := by rw [two_mul, pow_add]
    rw [this]
    have := Nat.mul_le_mul t t
    have e : 64 * (n + 2) * (64 * (n + 2)) = 4096 * (n + 2) ^ 2 := by ring
    have : 0 < (n + 2) ^ 2 := by positivity
    nlinarith
  have l : lg N ≤ L n ^ 2 := (DynLIS.CubeBlock.K3.lg_le_of_lt big).trans (by nlinarith)
  have c : P.c ≤ L n ^ P.c := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) _)
  calc P.unit N 0 = P.c * lg N ^ P.e := by unfold Price.unit; ring
    _ ≤ L n ^ P.c * (L n ^ 2) ^ P.e := Nat.mul_le_mul c (Nat.pow_le_pow_left l _)
    _ = _ := by rw [← pow_mul, ← pow_add]

/-- **The scores are read directly.** -/
theorem scores_spec : ∃ β, ∀ (n : ℕ) (Z ps : List Point) (a b c₀ c₁ : ℤ), Pts Z a b c₀ c₁ → Sources ps a b c₀ c₁ → a ≤ b → c₀ ≤ c₁ → b - a ≤ n → c₁ - c₀ ≤ n →
    let R := scoresT Z ps a b c₀ c₁
    R.cost ≤ L n ^ β * (1 + Z.length + ps.length) ∧
      ∀ i₀ i z : ℤ, i₀ ≤ i → i ≤ i₀ + ps.length - 1 → (pivot ps (i - i₀)).2 ≤ z → z ≤ c₁ →
        (legRead R.val ps.length a b c₀ i₀ i z).val = score Z (pivot ps (i - i₀)) (b, z) ∧ (legRead R.val ps.length a b c₀ i₀ i z).cost ≤ L n ^ β := by
  obtain ⟨P, hP⟩ := snapGood
  obtain ⟨β, hβ⟩ := unit_square P
  refine ⟨β + 1, fun n Z ps a b c₀ c₁ hZ hp hab hc hn hn' => ?_⟩
  have six := six_le n
  have few := src_few hp hc
  obtain ⟨w, hw⟩ : ∃ w : ℤ, w = ps.length + 1 := ⟨_, rfl⟩
  have w0 : 0 < w := by omega
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (w * (b - a) + ps.length + 2 * (c₁ - c₀) + 1).toNat := ⟨_, rfl⟩
  have pr : 0 ≤ w * (b - a) := mul_nonneg w0.le (by omega)
  have hN' : (N : ℤ) = w * (b - a) + ps.length + 2 * (c₁ - c₀) + 1 := by omega
  have small : N ≤ 4 * (n + 2) ^ 2 := by
    have : w * (b - a) ≤ (n + 2) * n := mul_le_mul (by omega) hn (by omega) (by positivity)
    have : (N : ℤ) ≤ 4 * (n + 2) ^ 2 := by nlinarith
    exact_mod_cast this
  obtain ⟨s1, s2, s3⟩ := srcsT_spec w a c₀ ps ps.length
  let f : Point → Point := fun c => (w * (c.1 - a), 2 * (c.2 - c₀))
  have cmp : ∀ (x y k : ℤ), 1 ≤ k → k ≤ ps.length → (w * (x - a) + k < w * (y - a) ↔ x < y) := fun x y k k1 k2 => by
    constructor
    · intro h; by_contra q; have := mul_le_mul_of_nonneg_left (show y - a ≤ x - a by omega) w0.le; omega
    · intro h; have := mul_le_mul_of_nonneg_left (show x - a + 1 ≤ y - a by omega) w0.le; rw [mul_add, mul_one] at this; omega
  have cmp0 : ∀ x y : ℤ, w * (x - a) < w * (y - a) ↔ x < y := fun x y => by rw [mul_lt_mul_iff_right₀ w0]; omega
  have at_ : ∀ q ∈ (srcsT w a c₀ ps.length ps).val, ∃ (i : ℕ) (v : Point), i < ps.length ∧ ps[i]? = some v ∧ v ∈ ps ∧ q = (w * (v.1 - a) + (ps.length - i), 2 * (v.2 - c₀) + 1) := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    rw [s2] at hi
    have := s3 i
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi] at this
    exact ⟨i, ps[i], hi, List.getElem?_eq_getElem hi, List.getElem_mem hi, Option.some.inj this⟩
  have G := hP N (srcsT w a c₀ ps.length ps).val (Z.map f) (List.pairwise_map.2 (hZ.sorted.imp fun {c c'} l => (cmp0 _ _).2 l))
    (by rw [List.map_map]; exact List.pairwise_map.2 ((List.pairwise_map.1 hZ.keys).imp fun ne e => ne (by simp only [Function.comp, f] at e; omega)))
    (by
      refine List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_
      have ei := s3 i; have ej := s3 j
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)] at ei
      rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega)] at ej
      rw [Option.some.inj ei, Option.some.inj ej]
      have l := List.pairwise_iff_getElem.1 hp.chain i j (by omega) (by omega) hij
      have := mul_le_mul_of_nonneg_left (show ps[j].1 - a ≤ ps[i].1 - a by omega) w0.le
      exact ⟨by dsimp only; omega, by dsimp only; omega⟩)
    (fun z hz => by
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hz
        have i := hZ.inside c hc'
        have := mul_nonneg w0.le (show 0 ≤ c.1 - a by omega)
        have := mul_le_mul_of_nonneg_left (show c.1 - a ≤ b - a by omega) w0.le
        dsimp only [f]; omega
      · obtain ⟨i, v, hi, -, hv, rfl⟩ := at_ z hz
        have j := hp.inside v hv
        have := mul_nonneg w0.le (show 0 ≤ v.1 - a by omega)
        have := mul_le_mul_of_nonneg_left (show v.1 - a ≤ b - a by omega) w0.le
        dsimp only; omega)
    (fun z hz q hq => by
      obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hz
      obtain ⟨i, v, hi, -, hv, rfl⟩ := at_ q hq
      refine ⟨?_, by dsimp only [f]; omega⟩
      dsimp only [f]
      have k := cmp v.1 c.1 (ps.length - i) (by omega) (by omega)
      by_cases l : v.1 < c.1
      · have := k.2 l; omega
      · have := mul_le_mul_of_nonneg_left (show c.1 - a ≤ v.1 - a by omega) w0.le; omega)
  obtain ⟨c1, c2⟩ := G
  have u : P.unit N 0 ≤ L n ^ β := hβ n N small
  have p1 : 1 ≤ L n ^ β := Nat.pow_pos (by omega)
  have ev : (scoresT Z ps a b c₀ c₁).val = (snapOps.build N (srcsT w a c₀ ps.length ps).val (Z.map f)).val := by
    simp only [scoresT, val_bind, val_lenL, val_mapL, ← hw, ← hN]; rfl
  have ec : (scoresT Z ps a b c₀ c₁).cost = (ps.length + 1) + ((Z.length + 1) + ((ps.length + 1) + (snapOps.build N (srcsT w a c₀ ps.length ps).val (Z.map f)).cost)) := by
    simp only [scoresT, cost_bind, val_bind, val_lenL, cost_lenL, val_mapL, cost_mapL, ← hw, ← hN, s1]; rfl
  intro R
  refine ⟨?_, fun i₀ i z h1 h2 h3 h4 => ?_⟩
  · rw [show R.cost = _ from ec]
    rw [List.length_map, s2] at c1
    have k := c1.trans (Nat.mul_le_mul_right _ u)
    have k1 : 6 * (L n ^ β * (1 + Z.length + ps.length)) ≤ L n ^ (β + 1) * (1 + Z.length + ps.length) := by
      calc _ ≤ L n * (L n ^ β * (1 + Z.length + ps.length)) := Nat.mul_le_mul_right _ six
        _ = _ := by ring
    have k2 : 1 + Z.length + ps.length ≤ L n ^ β * (1 + Z.length + ps.length) := Nat.le_mul_of_pos_left _ p1
    rw [show Z.length + ps.length + 1 = 1 + Z.length + ps.length by ring] at k
    omega
  · have g := pivot_get (ps := ps) (p := i - i₀) ⟨by omega, by omega⟩
    have ins := hp.inside _ (pivot_mem (ps := ps) (p := i - i₀) ⟨by omega, by omega⟩)
    have get := s3 (i - i₀).toNat
    rw [g, Option.map_some] at get
    generalize pivot ps (i - i₀) = v at *
    have k0 : ((i - i₀).toNat : ℤ) = i - i₀ := by omega
    have m := mul_le_mul_of_nonneg_left (show v.1 - a ≤ b - a by omega) w0.le
    obtain ⟨w1, w2⟩ := c2 _ _ (w * (b - a) + ps.length, 2 * (z - c₀) + 1) get ⟨by dsimp only; omega, by dsimp only; omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    have er : legRead R.val ps.length a b c₀ i₀ i z = snapOps.read (snapOps.build N (srcsT w a c₀ ps.length ps).val (Z.map f)).val (i - i₀).toNat (w * (b - a) + ps.length, 2 * (z - c₀) + 1) := by
      rw [show R.val = _ from ev, hw]; rfl
    rw [er]
    refine ⟨w1.trans ?_, w2.trans (u.trans (pow_mono n (by omega)))⟩
    refine score_relabel hZ.sorted (fun c _ c' _ => ⟨(cmp0 _ _).symm, by dsimp only [f]; omega⟩) fun c hc' => ?_
    have j := hZ.inside c hc'
    have k := cmp v.1 c.1 (ps.length - (i - i₀).toNat) (by omega) (by omega)
    have := mul_le_mul_of_nonneg_left (show c.1 - a ≤ b - a by omega) w0.le
    simp only [DynLIS.Dom, Prod.le_def, f]
    omega

end RangeLIS.Short.LegRects
