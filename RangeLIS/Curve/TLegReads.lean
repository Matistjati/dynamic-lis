import RangeLIS.Curve.TStatic

/-!
# T3, "Prepare direct `A_v, C_v` by paper 2, static scores, using the old pivots as vertices"

**Paper:** `lem:endpoints`.

* `legsReadT_spec`: after one preparation for `≲ 1+m+r`, each score from a start to a pivot, and from a pivot to a terminal, is one read.  "For `A_v` use the turned grid."
* `countT_spec`, `heights_up`, `pivot_marks`: the pivots as marks in the words of the library.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps WaveLIS
open RangeLIS.BelowHalf.Sel (Marks)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock (snapOps snapGood Antichain)
open DynLIS.CubeBlock.K3 (Cheap unit_mono)

variable {Z ps : List Point} {a b d e : ℤ}

theorem revT_spec {α : Type} : ∀ (L r : List α), (revT L r).val = L.reverse ++ r ∧ (revT L r).cost = L.length + 1
  | [], r => ⟨rfl, rfl⟩
  | c :: L, r => by
    obtain ⟨h1, h2⟩ := revT_spec L (c :: r)
    simp only [revT, val_bind, cost_bind, cost_tick, h1, h2, List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons, true_and]
    omega

theorem countT_spec : ∀ (m : ℕ) (k : ℤ), (countT m k).val.Pairwise (· < ·) ∧ (∀ x, x ∈ (countT m k).val ↔ k ≤ x ∧ x < k + m) ∧ (countT m k).val.length = m ∧ (countT m k).cost = m + 1
  | 0, k => ⟨List.Pairwise.nil, fun x => by simp [countT], rfl, rfl⟩
  | m + 1, k => by
    obtain ⟨h1, h2, h3, h4⟩ := countT_spec m (k + 1)
    simp only [countT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons, h3, h4, List.mem_cons, h2]
    exact ⟨List.pairwise_cons.2 ⟨fun y hy => by have := ((h2 y).1 hy).1; omega, h1⟩, fun x => by push_cast; omega, trivial, by omega⟩

/-- The pivots of a frontier: "an antichain", inside the slab. -/
structure Pivots (ps : List Point) (a b d e : ℤ) : Prop where
  inside : ∀ p ∈ ps, (a ≤ p.1 ∧ p.1 ≤ b) ∧ d ≤ p.2 ∧ p.2 ≤ e
  chain : ps.Pairwise (fun p q => q.1 < p.1 ∧ p.2 < q.2)

/-- The pivot number `p`. -/
def pivot (ps : List Point) (p : ℤ) : Point := ps.getD p.toNat (0, 0)

theorem pivot_get {p : ℤ} (h : 0 ≤ p ∧ p ≤ (ps.length : ℤ) - 1) : ps[p.toNat]? = some (pivot ps p) := by
  rw [pivot, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : p.toNat < ps.length)]; rfl

theorem pivot_mem {p : ℤ} (h : 0 ≤ p ∧ p ≤ (ps.length : ℤ) - 1) : pivot ps p ∈ ps := List.mem_of_getElem? (pivot_get h)

theorem pivot_lt (hp : Pivots ps a b d e) {p q : ℤ} (h0 : 0 ≤ p) (h : p < q) (h1 : q ≤ (ps.length : ℤ) - 1) : (pivot ps q).1 < (pivot ps p).1 ∧ (pivot ps p).2 < (pivot ps q).2 := by
  have a1 := pivot_get (ps := ps) (p := p) ⟨h0, by omega⟩
  have a2 := pivot_get (ps := ps) (p := q) ⟨by omega, h1⟩
  obtain ⟨i1, e1⟩ := List.getElem?_eq_some_iff.1 a1
  obtain ⟨i2, e2⟩ := List.getElem?_eq_some_iff.1 a2
  have := List.pairwise_iff_getElem.1 hp.chain p.toNat q.toNat i1 i2 (by omega)
  rwa [e1, e2] at this

theorem pivot_marks (hp : Pivots ps a b d e) : Marks a b 0 ((ps.length : ℤ) - 1) (pivot ps) where
  col p h1 h2 := (hp.inside _ (pivot_mem ⟨h1, h2⟩)).1
  nw p q h h' l := by
    rcases l.eq_or_lt with rfl | l
    · exact ⟨le_rfl, le_rfl⟩
    · have := pivot_lt hp h.1 l h'.2; exact ⟨this.1.le, this.2.le⟩

/-- There are at most as many pivots as heights. -/
theorem heights_up (hp : Pivots ps a b d e) : ∀ k : ℕ, (k : ℤ) ≤ (ps.length : ℤ) - 1 → d + k ≤ (pivot ps k).2
  | 0, h => by simpa using (hp.inside _ (pivot_mem (ps := ps) (p := 0) ⟨le_rfl, h⟩)).2.1
  | k + 1, h => by
    have := heights_up hp k (by push_cast at h; omega)
    have l := (pivot_lt hp (p := k) (q := (k + 1 : ℕ)) (by omega) (by push_cast; omega) h).2
    push_cast at l ⊢; omega

theorem pivots_few (hp : Pivots ps a b d e) (h0 : 0 < ps.length) : (ps.length : ℤ) - 1 ≤ e - d := by
  have h := heights_up hp (ps.length - 1) (by omega)
  have h' := (hp.inside _ (pivot_mem (ps := ps) (p := (ps.length - 1 : ℕ)) ⟨by omega, by omega⟩)).2.2
  omega

/-! ### The two families of scores -/

/-- What the readers of `legsReadT` give. -/
def LegReadsGood (P : Price) : Prop := ∀ (n : ℕ) (Z ps : List Point) (a b d e : ℤ), Pts Z a b d e → Pivots ps a b d e → a ≤ b → d ≤ e → b - a ≤ n → e - d ≤ n → let R := legsReadT a b d e Z ps
  R.cost ≤ P.unit n 0 * (Z.length + ps.length + 1) ∧
    (∀ x p, 0 ≤ p → p ≤ (ps.length : ℤ) - 1 → d ≤ x → x ≤ (pivot ps p).2 → (R.val.readA a b e ps.length x p).val = score Z (a, x) (pivot ps p) ∧ (R.val.readA a b e ps.length x p).cost ≤ P.unit n 0) ∧
    ∀ p j, 0 ≤ p → p ≤ (ps.length : ℤ) - 1 → (pivot ps p).2 ≤ j → j ≤ e → (R.val.readC a b d p j).val = score Z (pivot ps p) (b, j) ∧ (R.val.readC a b d p j).cost ≤ P.unit n 0

def legsReadGood : {P // LegReadsGood P} := by
  obtain ⟨P₀, h₀⟩ := snapGood
  obtain ⟨P, hP⟩ : Cheap fun n _ => 2 * P₀.unit (4 * n + 2) 0 + 6 := by cheap
  refine ⟨P, fun n Z ps a b d e hZ hp hab hde hn1 hn2 => ?_⟩
  have hP := hP n 0
  beta_reduce at hP
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (2 * (b - a) + 2 * (e - d) + 2).toNat := ⟨_, rfl⟩
  have hN' : (N : ℤ) = 2 * (b - a) + 2 * (e - d) + 2 := by omega
  have mono : P₀.unit N 0 ≤ P₀.unit (4 * n + 2) 0 := unit_mono P₀ (by omega) le_rfl
  -- the even places for the points, the odd ones for the pivots
  let f : Point → Point := fun c => (2 * (c.1 - a), 2 * (c.2 - d))
  let g : Point → Point := fun v => (2 * (v.1 - a) + 1, 2 * (v.2 - d) + 1)
  let f' : Point → Point := fun c => (2 * (b - c.1) + 2, 2 * (e - c.2) + 2)
  let g' : Point → Point := fun v => (2 * (b - v.1) + 1, 2 * (e - v.2) + 1)
  have of : ∀ c ∈ Z, ∀ c' ∈ Z, (c.1 < c'.1 ↔ (f c).1 < (f c').1) ∧ (c.2 < c'.2 ↔ (f c).2 < (f c').2) := fun c _ c' _ => by constructor <;> dsimp only [f] <;> omega
  have of' : ∀ c ∈ Z, ∀ c' ∈ Z, (c.1 < c'.1 ↔ (f' c').1 < (f' c).1) ∧ (c.2 < c'.2 ↔ (f' c').2 < (f' c).2) := fun c _ c' _ => by constructor <;> dsimp only [f'] <;> omega
  have G := h₀ N (ps.map g) (Z.map f) (List.pairwise_map.2 (hZ.sorted.imp fun l => by dsimp only [f]; omega))
    (by rw [List.map_map]; exact List.pairwise_map.2 ((List.pairwise_map.1 hZ.keys).imp fun ne e => ne (by simp only [Function.comp, f] at e; omega)))
    (List.pairwise_map.2 (hp.chain.imp fun l => by dsimp only [g]; omega))
    (fun z hz => by
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz; have := hZ.inside c hc; dsimp only [f]; omega
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz; have := hp.inside c hc; dsimp only [g]; omega)
    (fun z hz p hp' => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz; obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp'; dsimp only [f, g]; omega)
  have eZ' : Z.reverse.map f' = (Z.map f').reverse := List.map_reverse
  have ep' : ps.reverse.map g' = (ps.map g').reverse := List.map_reverse
  have G' := h₀ N (ps.reverse.map g') (Z.reverse.map f') (by rw [eZ']; exact turned_order hZ.sorted of')
    (by rw [List.map_map, List.map_reverse, List.nodup_reverse]; exact List.pairwise_map.2 ((List.pairwise_map.1 hZ.keys).imp fun ne e => ne (by simp only [Function.comp, f'] at e; omega)))
    (by rw [ep']; exact List.pairwise_reverse.2 (List.pairwise_map.2 (hp.chain.imp fun l => by dsimp only [g']; omega)))
    (fun z hz => by
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz; have := hZ.inside c (List.mem_reverse.1 hc); dsimp only [f']; omega
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz; have := hp.inside c (List.mem_reverse.1 hc); dsimp only [g']; omega)
    (fun z hz p hp' => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz; obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp'; dsimp only [f', g']; omega)
  obtain ⟨c1, c2⟩ := G
  obtain ⟨d1, d2⟩ := G'
  have ev : (legsReadT a b d e Z ps).val = ⟨(snapOps.build N (ps.reverse.map g') (Z.reverse.map f')).val, (snapOps.build N (ps.map g) (Z.map f)).val⟩ := by
    simp only [legsReadT, val_bind, val_mapL, val_pure, (revT_spec _ _).1, List.append_nil, ← hN]; rfl
  have ec : (legsReadT a b d e Z ps).cost = (snapOps.build N (ps.map g) (Z.map f)).cost + (snapOps.build N (ps.reverse.map g') (Z.reverse.map f')).cost + 3 * (Z.length + 1) + 3 * (ps.length + 1) := by
    simp only [legsReadT, val_bind, cost_bind, val_mapL, cost_mapL, cost_pure, (revT_spec _ _).1, (revT_spec _ _).2, List.append_nil, ← hN, List.length_reverse]
    show _ + (_ + ((snapOps.build N (ps.map g) (Z.map f)).cost + (_ + (_ + (_ + (_ + ((snapOps.build N (ps.reverse.map g') (Z.reverse.map f')).cost + 0))))))) = _
    ring
  simp only [List.length_map, List.length_reverse] at c1 d1
  refine ⟨?_, fun x p p1 p2 hx hx' => ?_, fun p j p1 p2 hj hj' => ?_⟩
  · rw [ec]
    have k := Nat.mul_le_mul_right (Z.length + ps.length + 1) mono
    have k' : (2 * P₀.unit (4 * n + 2) 0 + 6) * (Z.length + ps.length + 1) ≤ P.unit n 0 * (Z.length + ps.length + 1) := Nat.mul_le_mul_right _ hP
    have k'' : (2 * P₀.unit (4 * n + 2) 0 + 6) * (Z.length + ps.length + 1) = 2 * (P₀.unit (4 * n + 2) 0 * (Z.length + ps.length + 1)) + 6 * (Z.length + ps.length + 1) := by ring
    omega
  · rw [ev]
    have i := hp.inside _ (pivot_mem (ps := ps) ⟨p1, p2⟩)
    have get : (ps.reverse.map g')[ps.length - 1 - p.toNat]? = some (g' (pivot ps p)) := by
      rw [List.getElem?_map, List.getElem?_reverse (by omega), show ps.length - 1 - (ps.length - 1 - p.toNat) = p.toNat by omega, pivot_get ⟨p1, p2⟩]; rfl
    obtain ⟨w1, w2⟩ := d2 _ _ (2 * (b - a) + 1, 2 * (e - x) + 1) get ⟨by dsimp only [g']; omega, by dsimp only [g']; omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    refine ⟨w1.trans ?_, w2.trans (by omega)⟩
    rw [eZ']
    refine score_turned hZ.sorted of' fun c hc => ?_
    simp only [DynLIS.Dom, Prod.le_def, f', g']; omega
  · rw [ev]
    have i := hp.inside _ (pivot_mem (ps := ps) ⟨p1, p2⟩)
    have get : (ps.map g)[p.toNat]? = some (g (pivot ps p)) := by rw [List.getElem?_map, pivot_get ⟨p1, p2⟩]; rfl
    obtain ⟨w1, w2⟩ := c2 _ _ (2 * (b - a) + 1, 2 * (j - d) + 1) get ⟨by dsimp only [g]; omega, by dsimp only [g]; omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    refine ⟨w1.trans ?_, w2.trans (by omega)⟩
    refine score_relabel hZ.sorted of fun c hc => ?_
    simp only [DynLIS.Dom, Prod.le_def, f, g]; omega

end RangeLIS.Curve
