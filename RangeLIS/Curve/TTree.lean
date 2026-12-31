import RangeLIS.Curve.TLists
import RangeLIS.Curve.TParts

/-!
# T5: the tree over the ordered boxes

**Paper:** `lem:dates`.

"Build one tree halving the list.  For each comparison separately test a node's hull, which is the rectangle from the first lower to the last upper corner … The hulls at each depth are ordered."
`visits p T` counts the nodes that a search visits which goes on below a node if `p` holds for its hull; it is at most `1 + 2 ·` the number of such hulls, level by level.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps

namespace Tree

def leaves : Tree → List Box
  | .leaf b _ => [b]
  | .node _ _ l r => l.leaves ++ r.leaves

/-- The boxes with their constants, all lazy additions included. -/
def ent : ℤ → Tree → List (Box × Option ℤ)
  | c, .leaf b v => [(b, v.map (· + c))]
  | c, .node _ a l r => l.ent (c + a) ++ r.ent (c + a)

/-- The tree without the numbers. -/
def frame : Tree → Tree
  | .leaf b _ => .leaf b (some 0)
  | .node h _ l r => .node h 0 l.frame r.frame

def height : Tree → ℕ
  | .leaf _ _ => 1
  | .node _ _ l r => 1 + max l.height r.height

/-- The hulls at one depth. -/
def level : ℕ → Tree → List Box
  | 0, T => [T.box]
  | _ + 1, .leaf _ _ => []
  | i + 1, .node _ _ l r => level i l ++ level i r

/-- Proper boxes at the leaves, in order, and the right hulls. -/
def Good : Tree → Prop
  | .leaf b _ => b.Proper
  | .node h _ l r => h = l.box.span r.box ∧ (l.box.r₂ ≤ r.box.r₁ ∧ l.box.c₂ ≤ r.box.c₁) ∧ l.Good ∧ r.Good

def visits (p : Box → Bool) : Tree → ℕ
  | .leaf _ _ => 1
  | .node h _ l r => 1 + if p h then l.visits p + r.visits p else 0

theorem ent_fst : ∀ (c : ℤ) (T : Tree), (T.ent c).map Prod.fst = T.leaves
  | _, .leaf _ _ => rfl
  | c, .node _ a l r => by simp [ent, leaves, ent_fst (c + a) l, ent_fst (c + a) r]

theorem box_frame (T : Tree) : T.frame.box = T.box := by cases T <;> rfl

theorem leaves_frame : ∀ T : Tree, T.frame.leaves = T.leaves
  | .leaf _ _ => rfl
  | .node _ _ l r => by simp [frame, leaves, leaves_frame l, leaves_frame r]

theorem good_frame : ∀ T : Tree, T.frame.Good ↔ T.Good
  | .leaf _ _ => Iff.rfl
  | .node _ _ l r => by simp [frame, Good, good_frame l, good_frame r, box_frame]

theorem height_frame : ∀ T : Tree, T.frame.height = T.height
  | .leaf _ _ => rfl
  | .node _ _ l r => by simp [frame, height, height_frame l, height_frame r]

variable {T : Tree}

theorem span_proper {a b : Box} (ha : a.Proper) (hb : b.Proper) (h : a.r₂ ≤ b.r₁ ∧ a.c₂ ≤ b.c₁) : (a.span b).Proper ∧ a.Within (a.span b) ∧ b.Within (a.span b) := by
  unfold Box.Proper Box.Within Box.span at *; dsimp only; omega

theorem Good.proper : ∀ {T : Tree}, T.Good → T.box.Proper
  | .leaf _ _, h => h
  | .node _ _ _ _, h => by
    obtain ⟨rfl, h1, h2, h3⟩ := h
    exact (span_proper h2.proper h3.proper h1).1

theorem Good.level_mem : ∀ {T : Tree}, T.Good → ∀ i, ∀ b ∈ T.level i, b.Proper ∧ b.Within T.box
  | T, h, 0, b, hb => by
    rw [level, List.mem_singleton] at hb; subst hb; exact ⟨h.proper, .refl _⟩
  | .leaf _ _, _, _ + 1, b, hb => by simp [level] at hb
  | .node _ _ l r, h, i + 1, b, hb => by
    obtain ⟨rfl, h1, h2, h3⟩ := h
    obtain ⟨_, h4, h5⟩ := span_proper h2.proper h3.proper h1
    rw [level, List.mem_append] at hb
    rcases hb with hb | hb
    · exact ⟨(h2.level_mem i b hb).1, (h2.level_mem i b hb).2.trans h4⟩
    · exact ⟨(h3.level_mem i b hb).1, (h3.level_mem i b hb).2.trans h5⟩

/-- "The hulls at each depth are ordered." -/
theorem Good.level_ordered : ∀ {T : Tree}, T.Good → ∀ i, Ordered (T.level i)
  | _, _, 0 => List.pairwise_singleton _ _
  | .leaf _ _, _, _ + 1 => List.Pairwise.nil
  | .node _ _ l r, h, i + 1 => by
    obtain ⟨rfl, h1, h2, h3⟩ := h
    refine List.pairwise_append.2 ⟨h2.level_ordered i, h3.level_ordered i, fun a ha b hb => ?_⟩
    have := (h2.level_mem i a ha).2
    have := (h3.level_mem i b hb).2
    unfold Box.Within at *; omega

theorem Good.leaves_mem : ∀ {T : Tree}, T.Good → ∀ b ∈ T.leaves, b.Proper ∧ b.Within T.box
  | .leaf _ _, h, b, hb => by rw [leaves, List.mem_singleton] at hb; subst hb; exact ⟨h, .refl _⟩
  | .node _ _ l r, h, b, hb => by
    obtain ⟨rfl, h1, h2, h3⟩ := h
    obtain ⟨_, h4, h5⟩ := span_proper h2.proper h3.proper h1
    rw [leaves, List.mem_append] at hb
    rcases hb with hb | hb
    · exact ⟨(h2.leaves_mem b hb).1, (h2.leaves_mem b hb).2.trans h4⟩
    · exact ⟨(h3.leaves_mem b hb).1, (h3.leaves_mem b hb).2.trans h5⟩

theorem ordered : ∀ {T : Tree}, T.Good → Ordered T.leaves
  | .leaf _ _, _ => List.pairwise_singleton _ _
  | .node _ _ l r, h => by
    obtain ⟨rfl, h1, h2, h3⟩ := h
    refine List.pairwise_append.2 ⟨ordered h2, ordered h3, fun a ha b hb => ?_⟩
    have := (h2.leaves_mem a ha).2
    have := (h3.leaves_mem b hb).2
    unfold Box.Within at *; omega

/-- The hull has the first corner of a leaf and the last corner of a leaf. -/
theorem Good.corners : ∀ {T : Tree}, T.Good → ∃ a b, a ∈ T.leaves ∧ b ∈ T.leaves ∧ T.box.r₁ = a.r₁ ∧ T.box.c₁ = a.c₁ ∧ T.box.r₂ = b.r₂ ∧ T.box.c₂ = b.c₂
  | .leaf b _, _ => ⟨b, b, by simp [leaves], by simp [leaves], rfl, rfl, rfl, rfl⟩
  | .node _ _ l r, h => by
    obtain ⟨rfl, _, h2, h3⟩ := h
    obtain ⟨a, _, h4, _, h5, h6, _, _⟩ := h2.corners
    obtain ⟨_, b, _, h7, _, _, h8, h9⟩ := h3.corners
    exact ⟨a, b, by simp [leaves, h4], by simp [leaves, h7], h5, h6, h8, h9⟩

/-- Each hull of one depth that is inside `D` has a leaf of its own inside `D`. -/
theorem Good.level_within (D : Box) : ∀ {T : Tree}, T.Good → ∀ i, (T.level i).countP (fun b => decide (b.Within D)) ≤ T.leaves.countP fun b => decide (b.Within D)
  | T, h, 0 => by
    rw [level, List.countP_singleton]
    split_ifs with hw
    · rw [decide_eq_true_eq] at hw
      obtain ⟨b, hb⟩ : ∃ b, b ∈ T.leaves := by
        clear h hw
        induction T with
        | leaf b v => exact ⟨b, by simp [leaves]⟩
        | node _ _ l r ih _ => obtain ⟨b, hb⟩ := ih; exact ⟨b, by simp [leaves, hb]⟩
      exact List.countP_pos_iff.2 ⟨b, hb, by simpa using (h.leaves_mem b hb).2.trans hw⟩
    · omega
  | .leaf _ _, _, _ + 1 => by simp [level]
  | .node _ _ l r, h, i + 1 => by
    obtain ⟨rfl, _, h2, h3⟩ := h
    rw [level, leaves, List.countP_append, List.countP_append]
    exact Nat.add_le_add (h2.level_within D i) (h3.level_within D i)

/-- "There are at most twice the preceding depth's failures to visit, plus the initial root." -/
theorem visits_le (p : Box → Bool) : ∀ (H : ℕ) (T : Tree), T.height ≤ H → T.visits p ≤ 1 + 2 * ∑ i ∈ Finset.range H, (T.level i).countP p
  | _, .leaf _ _, _ => by simp [visits]
  | 0, .node _ _ _ _, h => by simp [height] at h
  | H + 1, .node b a l r, h => by
    have h' : l.height ≤ H ∧ r.height ≤ H := by unfold height at h; omega
    have i1 := visits_le p H l h'.1
    have i2 := visits_le p H r h'.2
    rw [Finset.sum_range_succ', visits]
    have e : ∑ i ∈ Finset.range H, ((node b a l r).level (i + 1)).countP p = ∑ i ∈ Finset.range H, (l.level i).countP p + ∑ i ∈ Finset.range H, (r.level i).countP p := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [level, List.countP_append]
    rw [e, level, List.countP_singleton]
    have eb : (node b a l r).box = b := rfl
    rw [eb]
    split_ifs with hp <;> omega

/-- The same with one bound for each depth. -/
theorem visits_bound (p : Box → Bool) {T : Tree} {H B : ℕ} (hH : T.height ≤ H) (hB : ∀ i, (T.level i).countP p ≤ B) : T.visits p ≤ 1 + 2 * (H * B) := by
  have h1 := visits_le p H T hH
  have h2 : ∑ i ∈ Finset.range H, (T.level i).countP p ≤ H * B := by
    calc _ ≤ ∑ _i ∈ Finset.range H, B := Finset.sum_le_sum fun i _ => hB i
      _ = H * B := by simp
  omega

/-! ### Reading -/

theorem read_val : ∀ (c : ℤ) (T : Tree) (R : List (Option ℤ)), (unrollT c T R).val = (T.ent c).map Prod.snd ++ R
  | c, .leaf b v, R => rfl
  | c, .node _ a l r, R => by simp [unrollT, ent, read_val (c + a) l, read_val (c + a) r]

theorem leaves_pos : ∀ T : Tree, 1 ≤ T.leaves.length
  | .leaf _ _ => le_rfl
  | .node _ _ l r => by have := leaves_pos l; simp [leaves]; omega

theorem read_cost : ∀ (c : ℤ) (T : Tree) (R : List (Option ℤ)), (unrollT c T R).cost + 1 = 2 * T.leaves.length
  | c, .leaf b v, R => rfl
  | c, .node _ a l r, R => by
    have h1 := read_cost (c + a) r R
    have h2 := read_cost (c + a) l (unrollT (c + a) r R).val
    have := leaves_pos l; have := leaves_pos r
    simp only [unrollT, cost_bind, cost_tick, leaves, List.length_append]; omega

end Tree

/-! ### Building -/

theorem buildT_spec : ∀ (d e : ℕ) (L : List Box), L ≠ [] → L.length ≤ d → L.length ≤ 2 ^ e → Ordered L → (∀ b ∈ L, b.Proper) → let r := buildT d L
    r.val.Good ∧ r.val.frame = r.val ∧ r.val.leaves = L ∧ r.val.ent 0 = L.map (fun b => (b, some 0)) ∧ r.val.height ≤ e + 1 ∧ r.cost ≤ 4 * L.length * (e + 1)
  | 0, _, L, h, h1, _, _, _ => absurd (List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h1)) h
  | d + 1, e, [], h, _, _, _, _ => absurd rfl h
  | d + 1, e, [b], _, _, _, _, hp => by
    refine ⟨hp b (by simp), rfl, rfl, rfl, by simp [buildT, Tree.height], ?_⟩
    simp [buildT]; omega
  | d + 1, e, b :: b' :: L', _, h1, h2, ho, hp => by
    set L := b :: b' :: L' with hL
    have h3 : 2 ≤ L.length := by rw [hL]; simp
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := by
      cases e with
      | zero => omega
      | succ e => exact ⟨e, rfl⟩
    rw [pow_succ] at h2
    have hta : (L.take (L.length / 2)).length = L.length / 2 := by rw [List.length_take]; omega
    have htb : (L.drop (L.length / 2)).length = L.length - L.length / 2 := List.length_drop
    have hsplit := List.take_append_drop (L.length / 2) L
    have ho' := ho
    rw [← hsplit] at ho'
    obtain ⟨o1, o2, o3⟩ := List.pairwise_append.1 ho'
    obtain ⟨g1, f1, l1, e1, k1, c1⟩ := buildT_spec d e (L.take (L.length / 2)) (fun h => by rw [h] at hta; simp at hta; omega) (by omega) (by omega) o1 fun b hb => hp b (List.mem_of_mem_take hb)
    obtain ⟨g2, f2, l2, e2, k2, c2⟩ := buildT_spec d e (L.drop (L.length / 2)) (fun h => by rw [h] at htb; simp at htb; omega) (by omega) (by omega) o2 fun b hb => hp b (List.mem_of_mem_drop hb)
    have hv : (buildT (d + 1) L).val = .node ((buildT d (L.take (L.length / 2))).val.box.span (buildT d (L.drop (L.length / 2))).val.box) 0 (buildT d (L.take (L.length / 2))).val
        (buildT d (L.drop (L.length / 2))).val := by rw [hL]; simp [buildT]
    have hc : (buildT (d + 1) L).cost = 1 + (L.length + 1) + (L.length / 2 + 1) + (L.length / 2 + 1) + (buildT d (L.take (L.length / 2))).cost + (buildT d (L.drop (L.length / 2))).cost := by
      rw [hL]; simp [buildT]; ring
    simp only
    rw [hv, hc]
    refine ⟨⟨rfl, ?_, g1, g2⟩, by simp [Tree.frame, f1, f2], by simp [Tree.leaves, l1, l2], ?_, ?_, ?_⟩
    · obtain ⟨_, b₁, _, h4, _, _, h5, h6⟩ := g1.corners
      obtain ⟨a₂, _, h7, _, h8, h9, _, _⟩ := g2.corners
      rw [l1] at h4; rw [l2] at h7
      rw [h5, h6, h8, h9]
      exact o3 b₁ h4 a₂ h7
    · simp only [Tree.ent, add_zero, e1, e2, ← List.map_append, hsplit]
    · simp only [Tree.height]; omega
    · rw [hta] at c1; rw [htb] at c2
      have : 4 * (L.length / 2) * (e + 1) + 4 * (L.length - L.length / 2) * (e + 1) = 4 * L.length * (e + 1) := by
        rw [← add_mul]; congr 1; omega
      have e3 : 4 * L.length * (e + 1 + 1) = 4 * L.length * (e + 1) + 4 * L.length := by ring
      omega

end RangeLIS.Curve
