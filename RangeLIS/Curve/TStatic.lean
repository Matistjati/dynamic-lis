import RangeLIS.Curve.TRank
import RangeLIS.Curve.RSweep
import RangeLIS.CubeBlock.Snap

/-!
# T1, "a static transfer `T(x,z)` … with direct reads and preparation `≲ 1+m`": `staticGood`

**Paper:** `lem:static-index`.

* `rankedT_spec`, `sourcesT_spec`: the points at `(m + σ, ρ)` and the sources `(m-i, i)`, "an antichain left of the points".
* `carry_*`: this map respects both orders, the sources and the terminals.
* **`staticGood`**: paper 2, static scores (`snapGood`), applied to them.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock (snapGood snapOps Antichain)
open DynLIS.CubeBlock.K3 (Cheap unit_mono)

/-! ### The points -/

/-- The new place of a point: slots `S`, heights `K`, moved to the right by `m`; doubled. -/
def carry (m : ℕ) (S K : List ℤ) (c : Point) : Point := (2 * ((m : ℤ) + below S c.1), 2 * (below K c.2 : ℤ))

theorem below_split {S₀ S₁ : List ℤ} {c : ℤ} (h : (S₀ ++ c :: S₁).Pairwise (· < ·)) : below (S₀ ++ c :: S₁) c = S₀.length + 1 := by
  obtain ⟨_, h2, h3⟩ := List.pairwise_append.1 h
  have e1 : S₀.countP (fun x => decide (x ≤ c)) = S₀.length := List.countP_eq_length.2 fun x hx => by have := h3 x hx c List.mem_cons_self; simp only [decide_eq_true_eq]; omega
  have e2 : S₁.countP (fun x => decide (x ≤ c)) = 0 := List.countP_eq_zero.2 fun x hx => by have := (List.pairwise_cons.1 h2).1 x hx; simp only [decide_eq_true_eq]; omega
  unfold below
  rw [List.countP_append, List.countP_cons, e1, e2]
  simp

theorem rankedT_spec {K S : List ℤ} {n m : ℕ} (hK : K.Pairwise (· ≤ ·)) (hn : K.length ≤ n) (hS : S.Pairwise (· < ·)) : ∀ (Z : List Point) (S₀ : List ℤ), S = S₀ ++ Z.map Prod.fst →
    (rankedT K.toArray (m + S₀.length + 1) Z).val = Z.map (carry m S K) ∧ (rankedT K.toArray (m + S₀.length + 1) Z).cost ≤ (lg n + 2) * Z.length + 1
  | [], _, _ => ⟨rfl, by simp [rankedT]⟩
  | c :: Z, S₀, h => by
    obtain ⟨h1, h2⟩ := rankedT_spec (m := m) hK hn hS Z (S₀ ++ [c.1]) (by rw [h]; simp)
    obtain ⟨r1, r2⟩ := rankT_spec hK hn c.2
    have e : below S c.1 = S₀.length + 1 := by rw [h] at hS ⊢; exact below_split (S₁ := Z.map Prod.fst) hS
    have a : ((m : ℤ) + S₀.length + 1 + 1) = m + (S₀ ++ [c.1]).length + 1 := by simp; ring
    simp only [rankedT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a, h1, r1, List.map_cons, carry, e, List.length_cons]
    refine ⟨by push_cast; congr 2, ?_⟩
    have : (lg n + 2) * (Z.length + 1) = (lg n + 2) * Z.length + lg n + 2 := by ring
    omega

/-! ### The sources -/

theorem sourcesT_spec : ∀ (u : ℕ) (k : ℤ), let P := (sourcesT u k).val
    P.length = u + 1 ∧ (∀ i : ℕ, i ≤ u → P[i]? = some (2 * ((u : ℤ) - i) + 1, 2 * (k + i) + 1)) ∧
      (∀ p ∈ P, ∃ i : ℕ, i ≤ u ∧ p = (2 * ((u : ℤ) - i) + 1, 2 * (k + i) + 1)) ∧ Antichain P ∧ (sourcesT u k).cost = u + 1
  | 0, k => by
    refine ⟨rfl, fun i hi => ?_, fun p hp => ⟨0, le_rfl, ?_⟩, List.pairwise_singleton _ _, rfl⟩
    · obtain rfl : i = 0 := by omega
      simp [sourcesT]
    · simpa [sourcesT] using hp
  | u + 1, k => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := sourcesT_spec u (k + 1)
    simp only [sourcesT, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    refine ⟨by rw [List.length_cons, h1], fun i hi => ?_, fun p hp => ?_, List.pairwise_cons.2 ⟨fun q hq => ?_, h4⟩, by rw [h5]; ring⟩
    · cases i with
      | zero => simp
      | succ i => rw [List.getElem?_cons_succ, h2 i (by omega)]; push_cast; congr 2 <;> ring
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨0, Nat.zero_le _, by simp⟩
      · obtain ⟨i, hi, rfl⟩ := h3 p hp
        exact ⟨i + 1, by omega, by push_cast; congr 1 <;> ring⟩
    · obtain ⟨i, hi, rfl⟩ := h3 q hq
      constructor <;> dsimp only <;> omega

/-! ### The transfer -/

/-- What `transferT` builds. -/
theorem transferT_eq (Z : List Point) : ∃ K : List ℤ, K.Perm (Z.map Prod.snd) ∧ K.Pairwise (· ≤ ·) ∧ (transferT Z).val.keys = K.toArray ∧ (transferT Z).val.slots = (Z.map Prod.fst).toArray ∧
    (transferT Z).val.snap = (snapOps.build (4 * Z.length + 2) (sourcesT Z.length 0).val (rankedT K.toArray (Z.length + 1) Z).val).val ∧
    ∀ N : ℕ, Z.length ≤ N → (transferT Z).cost ≤ (12 * lg N + 20) * (Z.length + 1) + (rankedT K.toArray (Z.length + 1) Z).cost + (sourcesT Z.length 0).cost +
      (snapOps.build (4 * Z.length + 2) (sourcesT Z.length 0).val (rankedT K.toArray (Z.length + 1) Z).val).cost := by
  obtain ⟨h1, h2, h3⟩ := sortT_spec (fun x y : ℤ => decide (x ≤ y)) (Z.map Prod.snd)
  refine ⟨_, h1, ?_, by simp [transferT, val_bind, val_mapL, val_toArrayL], by simp [transferT, val_bind, val_mapL, val_toArrayL], by simp [transferT, val_bind, val_mapL, val_toArrayL, val_lenL], fun N hN => ?_⟩
  · exact (h2 (fun a b c h h' => by simp only [decide_eq_true_eq] at *; omega) fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega).imp fun h => by simpa using h
  · have c := h3 N (by rw [List.length_map]; exact hN)
    have l := h1.length_eq
    rw [List.length_map] at c l
    simp only [transferT, cost_bind, val_bind, val_mapL, cost_mapL, val_toArrayL, cost_toArrayL, val_lenL, cost_lenL, cost_pure, List.length_map, l]
    have e : (12 * lg N + 20) * (Z.length + 1) = (12 * lg N + 13) * (Z.length + 1) + 7 * (Z.length + 1) := by ring
    omega

variable {Z : List Point} {a b d e : ℤ}

/-- **The static transfer.** -/
def staticGood : {P // StaticGood P} := by
  obtain ⟨P₀, h₀⟩ := snapGood
  obtain ⟨P, hP⟩ : Cheap fun n _ => 13 * lg n + 25 + 2 * P₀.unit (4 * n + 2) 0 := by cheap
  refine ⟨P, fun n Z a b d e hZ hn => ?_⟩
  have hP := hP n 0
  beta_reduce at hP
  obtain ⟨K, k1, k2, k3, k4, k5, k6⟩ := transferT_eq Z
  have kl : K.length = Z.length := by rw [k1.length_eq, List.length_map]
  have hS : (Z.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.2 hZ.sorted
  have k7 := k6 n hn
  obtain ⟨r1, r2⟩ := rankedT_spec (m := Z.length) k2 (kl.le.trans hn) hS Z [] rfl
  simp only [List.length_nil, Nat.cast_zero, add_zero] at r1 r2
  obtain ⟨s1, s2, s3, s4, s5⟩ := sourcesT_spec Z.length 0
  rw [r1] at k5 k7
  set m := Z.length
  set S := Z.map Prod.fst with hSd
  have mS : ∀ c ∈ Z, c.1 ∈ S := fun c hc => List.mem_map_of_mem hc
  have mK : ∀ c ∈ Z, c.2 ∈ K := fun c hc => k1.mem_iff.2 (List.mem_map_of_mem hc)
  have Sl : S.length = m := List.length_map _
  have order : ∀ c ∈ Z, ∀ c' ∈ Z, (c.1 < c'.1 ↔ (carry m S K c).1 < (carry m S K c').1) ∧ (c.2 < c'.2 ↔ (carry m S K c).2 < (carry m S K c').2) := fun c _ c' hc' => by
    have h1 := below_lt_iff (s := c.1) (mS c' hc'); have h2 := below_lt_iff (s := c.2) (mK c' hc')
    simp only [carry]
    constructor
    · rw [← h1]; omega
    · rw [← h2]; omega
  have sorted' : Sorted (Z.map (carry m S K)) := List.pairwise_map.2 (hZ.sorted.imp_of_mem fun p q l => (order _ p _ q).1.1 l)
  have keys' : ((Z.map (carry m S K)).map Prod.snd).Nodup := by
    rw [List.map_map]
    refine List.pairwise_map.2 ((List.pairwise_map.1 hZ.keys).imp_of_mem fun p q ne e => ne ?_)
    have h1 := (order _ p _ q).2; have h2 := (order _ q _ p).2
    simp only [Function.comp] at e
    omega
  have G := h₀ (4 * m + 2) (sourcesT m 0).val (Z.map (carry m S K)) sorted' keys' s4 ?_ ?_
  · obtain ⟨g1, g2⟩ := G
    refine ⟨?_, fun x s z hxz hs => ?_⟩
    · rw [List.length_map, s1, show Z.length = m from rfl] at g1
      have mono : P₀.unit (4 * m + 2) 0 ≤ P₀.unit (4 * n + 2) 0 := unit_mono P₀ (by omega) le_rfl
      have g3 : P₀.unit (4 * m + 2) 0 * (m + (m + 1) + 1) ≤ 2 * P₀.unit (4 * n + 2) 0 * (m + 1) := by
        have : P₀.unit (4 * m + 2) 0 * (m + (m + 1) + 1) = P₀.unit (4 * m + 2) 0 * (2 * (m + 1)) := by ring
        rw [this, show 2 * P₀.unit (4 * n + 2) 0 * (m + 1) = P₀.unit (4 * n + 2) 0 * (2 * (m + 1)) by ring]; exact Nat.mul_le_mul_right _ mono
      have e : (13 * lg n + 25 + 2 * P₀.unit (4 * n + 2) 0) * (m + 1) ≤ P.unit n 0 * (m + 1) := Nat.mul_le_mul_right _ hP
      have e' : (13 * lg n + 25 + 2 * P₀.unit (4 * n + 2) 0) * (m + 1) = (12 * lg n + 20) * (m + 1) + ((lg n + 2) * m + lg n + 2) + 3 * (m + 1) + 2 * P₀.unit (4 * n + 2) 0 * (m + 1) := by ring
      omega
    · obtain ⟨x1, x2⟩ := rankT_spec k2 (kl.le.trans hn) x
      obtain ⟨z1, z2⟩ := rankT_spec k2 (kl.le.trans hn) z
      obtain ⟨t1, t2⟩ := rankT_spec (K := S) (hS.imp fun h => h.le) (n := n) (by omega) s
      have bx := below_le K x; have bz := below_le K z; have bs := below_le S s; have bm := below_mono K hxz
      obtain ⟨g3, g4⟩ := g2 (below K x) _ (2 * ((m : ℤ) + below S s) + 1, 2 * (below K z : ℤ) + 1) (s2 (below K x) (by omega)) ⟨by dsimp only; omega, by dsimp only; omega⟩
        (by dsimp only; push_cast; omega) (by dsimp only; push_cast; omega)
      have rd : ((transferT Z).val.readT x s z).val = _ ∧ ((transferT Z).val.readT x s z).cost = _ := ⟨rfl, rfl⟩
      simp only [Transfer.readT, k3, k4, k5, val_bind, cost_bind, x1, z1, t1, Int.toNat_natCast, List.size_toArray, kl] at rd ⊢
      refine ⟨g3.trans ?_, ?_⟩
      · refine score_relabel hZ.sorted order fun c hc => ?_
        have h1 := below_lt_iff (s := x) (mK c hc); have h2 := below_lt_iff (s := z) (mK c hc); have h3 := below_lt_iff (s := s) (mS c hc)
        have h4 := below_pos (mS c hc); have h5 := (hZ.inside c hc).1.1
        simp only [DynLIS.Dom, Prod.le_def, carry]
        omega
      · have mono : P₀.unit (4 * m + 2) 0 ≤ P₀.unit (4 * n + 2) 0 := unit_mono P₀ (by omega) le_rfl
        omega
  · intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
      have := below_le S c.1; have := below_le K c.2
      simp only [carry]; push_cast; omega
    · obtain ⟨i, hi, rfl⟩ := s3 z hz
      dsimp only; push_cast; omega
  · intro z hz p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
    obtain ⟨i, hi, rfl⟩ := s3 p hp
    simp only [carry]; omega

end RangeLIS.Curve
