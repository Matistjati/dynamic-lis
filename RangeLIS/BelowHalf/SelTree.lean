module

public import RangeLIS.BelowHalf.SelCharge
public import RangeLIS.BelowHalf.StoreFind

/-!
# Part 4, the shared cold selector: reading the tree

* `Tree.Is`: what a right tree is. Its sites are `lo … hi`; leaves are runs; at a node, `turn` separates the names at each argument.
* **`full_does`**: if a name and an argument have all sites of the tree, `full` finds the maximum, on one path.
* **`part_does`**: `part` finds the maximum over the sites `a … b` of the tree, if there are any and all are there. Steps: if one end of `a … b` is outside of the tree,
  one half is covered or missed (`part_left`, `part_right`); in general there is one node at which `a … b` splits into two such parts.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Sel

open Steps Ord
open DynLIS.CubeOuter (lg)
open DynLIS.CubeBlock.K3 (last_cost_le)

variable {B : Frame} {S : Src} {F M : PMat} {lo ad : ℤ → ℤ} {es : List ℤ} {n κ D : ℕ} {i x a b : ℤ}

/-! ### What the hypotheses say about entries -/

theorem Family.fok (H : Family B F M lo ad) (h1 : B.n0 ≤ i) (h2 : i ≤ B.n1) {z : ℤ} (h3 : B.s0 ≤ z) (h4 : z ≤ B.s1) (h5 : lo i ≤ z) : F.ok i z :=
  (H.okF i z).2 ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩

/-- A site is there if a later one is. -/
theorem Family.mok (H : Family B F M lo ad) {z w : ℤ} (h1 : B.s0 ≤ z) (h2 : z ≤ w) (h3 : w ≤ B.s1) (h4 : ad w ≤ x) (h5 : x ≤ B.x1) : M.ok z x :=
  (H.okM z x).2 ⟨⟨h1, h2.trans h3⟩, (H.ad_mono z w h1 h2 h3).trans h4, h5⟩

theorem bid_does (R : S.Reads κ B F M lo ad) {z : ℤ} (h1 : F.ok i z) (h2 : M.ok z x) :
    (Tree.bid S i x z).val = bidV F M i x z ∧ (Tree.bid S i x z).cost ≤ 2 * κ := by
  obtain ⟨a, b⟩ := R.F i z h1
  obtain ⟨c, d⟩ := R.M z x h2
  simp only [Tree.bid, val_bind, val_pure, cost_bind, cost_pure, a, c, bidV]
  exact ⟨trivial, by omega⟩

namespace Tree

/-! ### A right tree -/

theorem lo_one (l r : ℤ) : (one l r).lo = l := rfl
theorem hi_one (l r : ℤ) : (one l r).hi = r := rfl
theorem lo_two (l r : ℤ) (sw : Array (ℤ × ℤ)) (p q : Tree) : (two l r sw p q).lo = l := rfl
theorem hi_two (l r : ℤ) (sw : Array (ℤ × ℤ)) (p q : Tree) : (two l r sw p q).hi = r := rfl

def dep : Tree → ℕ
  | one _ _ => 0
  | two _ _ _ p q => max p.dep q.dep + 1

/-- At the node with the halves `l … m` and `m + 1 … r`: exactly from the name `turn` on the right half is at least as good. -/
def Splits (B : Frame) (F M : PMat) (lo ad : ℤ → ℤ) (sw : Array (ℤ × ℤ)) (l m r : ℤ) : Prop :=
  ∀ i x u v, B.n0 ≤ i → i ≤ B.n1 → lo i ≤ l → ad r ≤ x → x ≤ B.x1 → IsHigh (bidV F M i x) l m u → IsHigh (bidV F M i x) (m + 1) r v →
    ((turn sw x).val ≤ i ↔ u ≤ v)

/-- **A right tree**; every node has at most `n + 1` switches. -/
def Is (B : Frame) (F M : PMat) (lo ad : ℤ → ℤ) (es : List ℤ) (n : ℕ) : Tree → Prop
  | one l r => (B.s0 ≤ l ∧ l ≤ r ∧ r ≤ B.s1) ∧ ∀ z, l ≤ z → z < r → z + 1 ∉ es
  | two l r sw p q => (p.Is B F M lo ad es n ∧ q.Is B F M lo ad es n) ∧ (l = p.lo ∧ r = q.hi ∧ q.lo = p.hi + 1) ∧ sw.size ≤ n + 1 ∧
      Splits B F M lo ad sw p.lo p.hi q.hi

theorem Is.range : ∀ {t : Tree}, t.Is B F M lo ad es n → B.s0 ≤ t.lo ∧ t.lo ≤ t.hi ∧ t.hi ≤ B.s1
  | one _ _, h => h.1
  | two l r sw p q, h => by
    obtain ⟨⟨h1, h2⟩, ⟨rfl, rfl, h3⟩, -⟩ := h
    have a := h1.range; have b := h2.range
    simp only [lo_one, hi_one, lo_two, hi_two]; omega

theorem turn_cost {sw : Array (ℤ × ℤ)} (h : sw.size ≤ n + 1) (x : ℤ) : (turn sw x).cost ≤ lg n + 1 := by
  have := last_cost_le (N := n) (κ := 0) (lo := 0) (hi := (sw.size : ℤ) - 1) (p := fun k => return decide ((sw.getD k.toNat (0, 0)).1 ≤ x)) (by omega)
    fun i _ _ => by simp
  simp only [turn, cost_bind, cost_pure]; omega

/-! ### All sites -/

/-- The name `i` and the argument `x` have all sites of the tree. -/
def Covers (B : Frame) (lo ad : ℤ → ℤ) (i x : ℤ) (t : Tree) : Prop := (B.n0 ≤ i ∧ i ≤ B.n1) ∧ lo i ≤ t.lo ∧ ad t.hi ≤ x ∧ x ≤ B.x1

theorem Covers.halves (H : Family B F M lo ad) {l r : ℤ} {sw : Array (ℤ × ℤ)} {p q : Tree} (h : (two l r sw p q).Is B F M lo ad es n)
    (c : Covers B lo ad i x (two l r sw p q)) : Covers B lo ad i x p ∧ Covers B lo ad i x q := by
  obtain ⟨⟨h1, h2⟩, ⟨rfl, rfl, h3⟩, -⟩ := h
  obtain ⟨c1, c2, c3, c4⟩ := c
  have a := h1.range; have b := h2.range
  simp only [lo_one, hi_one, lo_two, hi_two] at c2 c3
  exact ⟨⟨c1, c2, (H.ad_mono _ _ (by omega) (by omega) b.2.2).trans c3, c4⟩, c1, by omega, c3, c4⟩

theorem full_does (H : Family B F M lo ad) (R : S.Reads κ B F M lo ad) (hr : Runs B F M es) : ∀ (t : Tree), t.Is B F M lo ad es n → Covers B lo ad i x t →
    IsHigh (bidV F M i x) t.lo t.hi (full S i x t).val ∧ (full S i x t).cost ≤ t.dep * (lg n + 2) + 2 * κ + 1
  | one l r, h, ⟨c1, c2, c3, c4⟩ => by
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
    simp only [lo_one, hi_one, lo_two, hi_two] at c2 c3 ⊢
    obtain ⟨e1, e2⟩ := bid_does (i := i) (x := x) R (H.fok c1.1 c1.2 (h1.trans h2) h3 (c2.trans h2)) (H.mok (h1.trans h2) le_rfl h3 c3 c4)
    simp only [full, val_bind, cost_bind, cost_tick, dep, e1]
    exact ⟨run_last hr h2 h4 (fun z a b => H.fok c1.1 c1.2 (h1.trans a) (b.trans h3) (c2.trans a)) fun z a b => H.mok (h1.trans a) b h3 c3 c4, by omega⟩
  | two l r sw p q, h, c => by
    obtain ⟨cp, cq⟩ := c.halves H h
    obtain ⟨⟨h1, h2⟩, ⟨rfl, rfl, h3⟩, h4, h5⟩ := h
    obtain ⟨p1, p2⟩ := full_does H R hr p h1 cp
    obtain ⟨q1, q2⟩ := full_does H R hr q h2 cq
    have a := h1.range; have b := h2.range
    have k := turn_cost h4 x
    rw [h3] at q1
    have t := h5 i x _ _ c.1.1 c.1.2 cp.2.1 cq.2.2.1 cq.2.2.2 p1 q1
    have j := p1.join q1 (by omega) (by omega)
    have dp : p.dep * (lg n + 2) ≤ max p.dep q.dep * (lg n + 2) := Nat.mul_le_mul_right _ (le_max_left _ _)
    have dq : q.dep * (lg n + 2) ≤ max p.dep q.dep * (lg n + 2) := Nat.mul_le_mul_right _ (le_max_right _ _)
    simp only [full, val_bind, cost_bind, cost_tick, val_ite, cost_ite, dep, lo_one, hi_one, lo_two, hi_two, Nat.add_mul (max p.dep q.dep), Nat.one_mul]
    split_ifs with e
    · rw [max_eq_right (t.1 e)] at j; exact ⟨j, by omega⟩
    · rw [max_eq_left (not_le.1 fun e' => e (t.2 e')).le] at j; exact ⟨j, by omega⟩

/-! ### A part of the sites -/

/-- Some sites of the tree are in `a … b`, and all these are there for the name and the argument. -/
def Meets (B : Frame) (lo ad : ℤ → ℤ) (i x a b : ℤ) (t : Tree) : Prop :=
  (B.n0 ≤ i ∧ i ≤ B.n1) ∧ max a t.lo ≤ min b t.hi ∧ lo i ≤ max a t.lo ∧ ad (min b t.hi) ≤ x ∧ x ≤ B.x1

/-- What `part` does, in at most `k` steps. -/
def Does (S : Src) (F M : PMat) (i x a b : ℤ) (t : Tree) (k : ℕ) : Prop :=
  IsHigh (bidV F M i x) (max a t.lo) (min b t.hi) (part S i x a b t).val ∧ (part S i x a b t).cost ≤ k

theorem part_one (H : Family B F M lo ad) (R : S.Reads κ B F M lo ad) (hr : Runs B F M es) {l r : ℤ} (h : (one l r).Is B F M lo ad es n)
    (c : Meets B lo ad i x a b (one l r)) : Does S F M i x a b (one l r) (2 * κ + 1) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  obtain ⟨c1, c2, c3, c4, c5⟩ := c
  simp only [lo_one, hi_one, lo_two, hi_two, Does] at c2 c3 c4 ⊢
  have g1 : B.s0 ≤ max a l := h1.trans (le_max_right _ _)
  have g2 : min b r ≤ B.s1 := (min_le_right _ _).trans h3
  obtain ⟨e1, e2⟩ := bid_does (i := i) (x := x) R (H.fok c1.1 c1.2 (g1.trans c2) g2 (c3.trans c2)) (H.mok (g1.trans c2) le_rfl g2 c4 c5)
  simp only [part, val_bind, cost_bind, cost_tick, e1]
  exact ⟨run_last hr c2 (fun z a b => h4 z (by omega) (by omega)) (fun z a b => H.fok c1.1 c1.2 (g1.trans a) (b.trans g2) (c3.trans a))
    fun z a b => H.mok (g1.trans a) b g2 c4 c5, by omega⟩

/-- One node: given what `part` does for the halves that it is asked for. `k₁`, `k₂`: steps for one half only; `kp`, `kq`: for both. -/
theorem part_node (H : Family B F M lo ad) (R : S.Reads κ B F M lo ad) (hr : Runs B F M es) {l r : ℤ} {sw : Array (ℤ × ℤ)} {p q : Tree} {K k₁ k₂ kp kq : ℕ}
    (h : (two l r sw p q).Is B F M lo ad es n) (hK : (two l r sw p q).dep * (lg n + 2) + 2 * κ + 1 ≤ K) (c : Meets B lo ad i x a b (two l r sw p q))
    (hp : Meets B lo ad i x a b p → b ≤ p.hi → Does S F M i x a b p k₁) (hq : Meets B lo ad i x a b q → p.hi < a → Does S F M i x a b q k₂)
    (hp' : Meets B lo ad i x a b p → p.hi < b → Does S F M i x a b p kp) (hq' : Meets B lo ad i x a b q → a ≤ p.hi → Does S F M i x a b q kq) :
    Does S F M i x a b (two l r sw p q) (1 + max K (max (max k₁ k₂) (kp + kq))) := by
  have h' := h
  obtain ⟨⟨h1, h2⟩, ⟨rfl, rfl, h3⟩, h4, h5⟩ := h
  have g1 := h1.range; have g2 := h2.range
  obtain ⟨c1, c2, c3, c4, c5⟩ := c
  simp only [lo_one, hi_one, lo_two, hi_two, Does] at c2 c3 c4 ⊢
  simp only [part, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
  by_cases e1 : a ≤ p.lo ∧ q.hi ≤ b
  · rw [if_pos e1, if_pos e1]
    rw [max_eq_right e1.1, min_eq_right e1.2] at *
    obtain ⟨u, v⟩ := full_does (i := i) (x := x) H R hr _ h' ⟨c1, c3, c4, c5⟩
    exact ⟨u, by omega⟩
  rw [if_neg e1, if_neg e1]
  by_cases e2 : b ≤ p.hi
  · rw [if_pos e2, if_pos e2]
    obtain ⟨u, v⟩ := hp ⟨c1, by omega, c3, by rw [min_eq_left e2]; rwa [min_eq_left (by omega)] at c4, c5⟩ e2
    rw [min_eq_left e2] at u
    rw [min_eq_left (by omega)]
    exact ⟨u, by omega⟩
  rw [if_neg e2, if_neg e2]
  by_cases e3 : p.hi < a
  · rw [if_pos e3, if_pos e3]
    obtain ⟨u, v⟩ := hq ⟨c1, by omega, by omega, c4, c5⟩ e3
    rw [max_eq_left (by omega)] at u
    rw [max_eq_left (by omega)]
    exact ⟨u, by omega⟩
  rw [if_neg e3, if_neg e3]
  obtain ⟨u, v⟩ := hp' ⟨c1, by omega, c3, (H.ad_mono _ _ (by omega) (by omega) (by omega)).trans c4, c5⟩ (by omega)
  obtain ⟨u', v'⟩ := hq' ⟨c1, by omega, by omega, c4, c5⟩ (by omega)
  rw [min_eq_right (by omega)] at u
  rw [max_eq_right (by omega), h3] at u'
  exact ⟨u.join u' (by omega) (by omega), by omega⟩

/-- A tree whose sites are all in `a … b`. -/
theorem part_all (H : Family B F M lo ad) (R : S.Reads κ B F M lo ad) (hr : Runs B F M es) {K : ℕ} (hK : D * (lg n + 2) + 2 * κ + 1 ≤ K) {t : Tree}
    (h : t.Is B F M lo ad es n) (hD : t.dep ≤ D) (c : Meets B lo ad i x a b t) (h1 : a ≤ t.lo) (h2 : t.hi ≤ b) : Does S F M i x a b t (K + 1) := by
  cases t with
  | one l r => exact (part_one H R hr h c).imp id fun e => by omega
  | two l r sw p q =>
    have hd := Nat.mul_le_mul_right (lg n + 2) hD
    obtain ⟨c1, c2, c3, c4, c5⟩ := c
    unfold Does
    rw [max_eq_right h1] at c3 ⊢
    rw [min_eq_right h2] at c4 ⊢
    obtain ⟨u, v⟩ := full_does (i := i) (x := x) H R hr _ h ⟨c1, c3, c4, c5⟩
    simp only [lo_one, hi_one, lo_two, hi_two] at h1 h2
    simp only [part, val_bind, cost_bind, cost_tick, if_pos (And.intro h1 h2)]
    exact ⟨u, by omega⟩

/-- `a` lies at or before the first site. -/
theorem part_left (H : Family B F M lo ad) (R : S.Reads κ B F M lo ad) (hr : Runs B F M es) {K : ℕ} (hK : D * (lg n + 2) + 2 * κ + 1 ≤ K) :
    ∀ (t : Tree), t.Is B F M lo ad es n → t.dep ≤ D → Meets B lo ad i x a b t → a ≤ t.lo → Does S F M i x a b t (t.dep * (K + 2) + K + 1)
  | one l r, h, _, c, _ => (part_one H R hr h c).imp id fun e => by omega
  | two l r sw p q, h, hD, c, h1 => by
    have hd := Nat.mul_le_mul_right (lg n + 2) hD
    have g1 := h.1.1.range
    obtain ⟨e1, e2, e3⟩ := h.2.1
    simp only [lo_two] at h1
    simp only [dep] at hD
    have dp : p.dep * (K + 2) ≤ max p.dep q.dep * (K + 2) := Nat.mul_le_mul_right _ (le_max_left _ _)
    have dq : q.dep * (K + 2) ≤ max p.dep q.dep * (K + 2) := Nat.mul_le_mul_right _ (le_max_right _ _)
    refine (part_node (K := K) (k₂ := 0) H R hr h (by omega) c (fun m _ => part_left H R hr hK p h.1.1 (by omega) m (by omega)) (fun _ _ => by omega)
      (fun m _ => part_all H R hr hK h.1.1 (by omega) m (by omega) (by omega)) fun m _ => part_left H R hr hK q h.1.2 (by omega) m (by omega)).imp id fun e =>
        e.trans ?_
    simp only [dep, Nat.add_mul (max p.dep q.dep), Nat.one_mul]; omega

/-- `b` lies at or after the last site. -/
theorem part_right (H : Family B F M lo ad) (R : S.Reads κ B F M lo ad) (hr : Runs B F M es) {K : ℕ} (hK : D * (lg n + 2) + 2 * κ + 1 ≤ K) :
    ∀ (t : Tree), t.Is B F M lo ad es n → t.dep ≤ D → Meets B lo ad i x a b t → t.hi ≤ b → Does S F M i x a b t (t.dep * (K + 2) + K + 1)
  | one l r, h, _, c, _ => (part_one H R hr h c).imp id fun e => by omega
  | two l r sw p q, h, hD, c, h1 => by
    have hd := Nat.mul_le_mul_right (lg n + 2) hD
    have g2 := h.1.2.range
    obtain ⟨e1, e2, e3⟩ := h.2.1
    simp only [hi_two] at h1
    simp only [dep] at hD
    have dp : p.dep * (K + 2) ≤ max p.dep q.dep * (K + 2) := Nat.mul_le_mul_right _ (le_max_left _ _)
    have dq : q.dep * (K + 2) ≤ max p.dep q.dep * (K + 2) := Nat.mul_le_mul_right _ (le_max_right _ _)
    refine (part_node (K := K) (k₁ := 0) H R hr h (by omega) c (fun _ _ => by omega) (fun m _ => part_right H R hr hK q h.1.2 (by omega) m (by omega))
      (fun m _ => part_right H R hr hK p h.1.1 (by omega) m (by omega)) fun m _ => part_all H R hr hK h.1.2 (by omega) m (by omega) (by omega)).imp id fun e =>
        e.trans ?_
    simp only [dep, Nat.add_mul (max p.dep q.dep), Nat.one_mul]; omega

theorem part_any (H : Family B F M lo ad) (R : S.Reads κ B F M lo ad) (hr : Runs B F M es) {K : ℕ} (hK : D * (lg n + 2) + 2 * κ + 1 ≤ K) :
    ∀ (t : Tree), t.Is B F M lo ad es n → t.dep ≤ D → Meets B lo ad i x a b t → Does S F M i x a b t (t.dep + 1 + 2 * (D * (K + 2) + K + 1))
  | one l r, h, _, c => (part_one H R hr h c).imp id fun e => by omega
  | two l r sw p q, h, hD, c => by
    have hd := Nat.mul_le_mul_right (lg n + 2) hD
    have g1 := h.1.1.range; have g2 := h.1.2.range
    obtain ⟨e1, e2, e3⟩ := h.2.1
    simp only [dep] at hD
    have dp : p.dep * (K + 2) ≤ D * (K + 2) := Nat.mul_le_mul_right _ (by omega)
    have dq : q.dep * (K + 2) ≤ D * (K + 2) := Nat.mul_le_mul_right _ (by omega)
    refine (part_node (K := K) H R hr h (by omega) c (fun m _ => part_any H R hr hK p h.1.1 (by omega) m) (fun m _ => part_any H R hr hK q h.1.2 (by omega) m)
      (fun m _ => part_right H R hr hK p h.1.1 (by omega) m (by omega)) fun m _ => part_left H R hr hK q h.1.2 (by omega) m (by omega)).imp id fun e =>
        e.trans ?_
    simp only [dep]; omega

/-- **A part of the sites**, in a tree of depth at most `D`. -/
theorem part_does (H : Family B F M lo ad) (R : S.Reads κ B F M lo ad) (hr : Runs B F M es) {t : Tree} (h : t.Is B F M lo ad es n) (hD : t.dep ≤ D)
    (c : Meets B lo ad i x a b t) : Does S F M i x a b t (2 * (D + 1) * (D * (lg n + 2) + 2 * κ + 4)) := by
  refine (part_any H R hr le_rfl t h hD c).imp id fun e => e.trans ?_
  nlinarith

end Tree

end RangeLIS.BelowHalf.Sel
