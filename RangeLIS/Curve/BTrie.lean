import RangeLIS.Curve.Basic
import RangeLIS.BelowHalf.PartBuild

/-!
# The points of a span as a persistent tree

**Paper:** `lem:small`, `lem:small-lists`.

`FlatKit.pts`, `HighKit.pts` ask for the points in the span of a term at **any** date of its life, for `≲ 1 +` their number.  So every version keeps a tree over the slots `(a, b]`; branches without points are cut off.

* `Trie.put`, `Trie.del`: one point comes or goes, `≤ 2 d + 2` steps in a tree of depth `d`;
* `Trie.fill`: the tree of a list;
* `Trie.listT`: the points by increasing slot, `≤ (2 d + 1) · (number of points) + 1` steps.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS

inductive Trie where
  | nil
  | leaf (z : Point)
  | node (l r : Trie)

namespace Trie

def left : Trie → Trie
  | .node l _ => l
  | _ => .nil

def right : Trie → Trie
  | .node _ r => r
  | _ => .nil

/-- A node, or nothing if both sides are empty. -/
def join : Trie → Trie → Trie
  | .nil, .nil => .nil
  | l, r => .node l r

/-- The point `z` comes; the tree has the slots `(a, b]` and the depth given first. -/
def put (z : Point) : ℕ → ℤ → ℤ → Trie → Steps Trie
  | 0, _, _, _ => do tick; return .leaf z
  | d + 1, a, b, t => do
    tick
    if z.1 ≤ (a + b) / 2 then
      let l ← put z d a ((a + b) / 2) t.left
      return .node l t.right
    else
      let r ← put z d ((a + b) / 2) b t.right
      return .node t.left r

/-- The point in the slot `i` goes. -/
def del (i : ℤ) : ℕ → ℤ → ℤ → Trie → Steps Trie
  | 0, _, _, _ => do tick; return .nil
  | d + 1, a, b, t => do
    tick
    if i ≤ (a + b) / 2 then
      let l ← del i d a ((a + b) / 2) t.left
      return join l t.right
    else
      let r ← del i d ((a + b) / 2) b t.right
      return join t.left r

/-- The tree of a list. -/
def fill (d : ℕ) (a b : ℤ) : List Point → Steps Trie
  | [] => do tick; return .nil
  | z :: Z => do
    let t ← fill d a b Z
    put z d a b t

/-- The points of the tree by increasing slot, before the list `L`. -/
def listT : Trie → List Point → Steps (List Point)
  | .nil, L => do tick; return L
  | .leaf z, L => do tick; return z :: L
  | .node l r, L => do
    tick
    let R ← listT r L
    listT l R

/-! ### What the tree means -/

def points : Trie → List Point
  | .nil => []
  | .leaf z => [z]
  | .node l r => points l ++ points r

/-- A right tree: every node has a point below it. -/
def Ok : ℕ → ℤ → ℤ → Trie → Prop
  | _, _, _, .nil => True
  | 0, a, b, .leaf z => a < z.1 ∧ z.1 ≤ b
  | _ + 1, _, _, .leaf _ => False
  | 0, _, _, .node _ _ => False
  | d + 1, a, b, .node l r => (l ≠ .nil ∨ r ≠ .nil) ∧ Ok d a ((a + b) / 2) l ∧ Ok d ((a + b) / 2) b r

theorem ok_nil (d : ℕ) (a b : ℤ) : Ok d a b .nil := by cases d <;> trivial

theorem ok_left {d : ℕ} {a b : ℤ} {t : Trie} (h : Ok (d + 1) a b t) : Ok d a ((a + b) / 2) t.left := by
  cases t with
  | nil => exact ok_nil _ _ _
  | leaf z => exact h.elim
  | node l r => exact h.2.1

theorem ok_right {d : ℕ} {a b : ℤ} {t : Trie} (h : Ok (d + 1) a b t) : Ok d ((a + b) / 2) b t.right := by
  cases t with
  | nil => exact ok_nil _ _ _
  | leaf z => exact h.elim
  | node l r => exact h.2.2

theorem points_split {d : ℕ} {a b : ℤ} {t : Trie} (h : Ok (d + 1) a b t) : t.points = t.left.points ++ t.right.points := by
  cases t with
  | nil => rfl
  | leaf z => exact h.elim
  | node l r => rfl

theorem points_ne {d : ℕ} {a b : ℤ} : ∀ {t : Trie}, Ok d a b t → t ≠ .nil → 1 ≤ t.points.length := by
  induction d generalizing a b with
  | zero => intro t h h0; cases t with
    | nil => exact absurd rfl h0
    | leaf z => simp [points]
    | node l r => exact h.elim
  | succ d ih => intro t h h0; cases t with
    | nil => exact absurd rfl h0
    | leaf z => exact h.elim
    | node l r =>
      rw [points, List.length_append]
      rcases h.1 with h1 | h1
      · have := ih h.2.1 h1; omega
      · have := ih h.2.2 h1; omega

/-- The points are in the slots of the tree, by increasing slot. -/
theorem points_in {d : ℕ} {a b : ℤ} (hab : a ≤ b) : ∀ {t : Trie}, Ok d a b t → (∀ z ∈ t.points, a < z.1 ∧ z.1 ≤ b) ∧ Sorted t.points := by
  induction d generalizing a b with
  | zero => intro t h; cases t with
    | nil => exact ⟨by simp [points], .nil⟩
    | leaf z => exact ⟨fun y hy => by rw [points, List.mem_singleton] at hy; exact hy ▸ h, List.pairwise_singleton _ _⟩
    | node l r => exact h.elim
  | succ d ih => intro t h; cases t with
    | nil => exact ⟨by simp [points], .nil⟩
    | leaf z => exact h.elim
    | node l r =>
      obtain ⟨l1, l2⟩ := ih (by omega) h.2.1
      obtain ⟨r1, r2⟩ := ih (by omega) h.2.2
      refine ⟨fun z hz => ?_, List.pairwise_append.2 ⟨l2, r2, fun x hx y hy => ?_⟩⟩
      · rcases List.mem_append.1 hz with hz | hz
        · have := l1 z hz; omega
        · have := r1 z hz; omega
      · have := l1 x hx; have := r1 y hy
        change x.1 < y.1; omega

theorem join_ok {d : ℕ} {a b : ℤ} {l r : Trie} (hl : Ok d a ((a + b) / 2) l) (hr : Ok d ((a + b) / 2) b r) : Ok (d + 1) a b (join l r) ∧ (join l r).points = l.points ++ r.points := by
  cases l <;> cases r <;> simp_all [join, points, Ok]

/-- **A point comes.** -/
theorem put_spec {d : ℕ} {a b : ℤ} {z : Point} : ∀ {t : Trie}, Ok d a b t → a < z.1 → z.1 ≤ b → b - a ≤ 2 ^ d → (∀ y ∈ t.points, y.1 ≠ z.1) →
    Ok d a b (put z d a b t).val ∧ (∀ y, y ∈ (put z d a b t).val.points ↔ y = z ∨ y ∈ t.points) ∧ (put z d a b t).val.points.length = t.points.length + 1 ∧ (put z d a b t).cost ≤ d + 1 := by
  induction d generalizing a b with
  | zero =>
    intro t h h1 h2 h3 h4
    have e : t = .nil := by
      cases t with
      | nil => rfl
      | leaf y => exact absurd (by have := h.1; have := h.2; simp only [pow_zero] at h3; omega) (h4 y (by simp [points]))
      | node l r => exact h.elim
    subst e
    exact ⟨⟨h1, h2⟩, fun y => by simp [put, points], rfl, le_rfl⟩
  | succ d ih =>
    intro t h h1 h2 h3 h4
    have e := points_split h
    rw [pow_succ] at h3
    have ne : ∀ {s : Trie} {n : ℕ}, s.points.length = n + 1 → s ≠ .nil := fun hs h0 => by rw [h0] at hs; simp [points] at hs
    by_cases c : z.1 ≤ (a + b) / 2
    · obtain ⟨a1, a2, a3, a4⟩ := ih (ok_left h) h1 c (by omega) fun y hy => h4 y (by rw [e]; exact List.mem_append_left _ hy)
      simp only [put, c, if_true, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      refine ⟨⟨Or.inl (ne a3), a1, ok_right h⟩, fun y => ?_, ?_, by omega⟩
      · rw [e, points, List.mem_append, List.mem_append, a2, or_assoc]
      · rw [e, points, List.length_append, List.length_append, a3]; omega
    · obtain ⟨a1, a2, a3, a4⟩ := ih (ok_right h) (by omega) h2 (by omega) fun y hy => h4 y (by rw [e]; exact List.mem_append_right _ hy)
      simp only [put, c, if_false, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      refine ⟨⟨Or.inr (ne a3), ok_left h, a1⟩, fun y => ?_, ?_, by omega⟩
      · rw [e, points, List.mem_append, List.mem_append, a2]; tauto
      · rw [e, points, List.length_append, List.length_append, a3]; omega

/-- **A point goes.** -/
theorem del_spec {d : ℕ} {a b : ℤ} {i : ℤ} : ∀ {t : Trie}, Ok d a b t → a < i → i ≤ b → b - a ≤ 2 ^ d →
    Ok d a b (del i d a b t).val ∧ (∀ y, y ∈ (del i d a b t).val.points ↔ y ∈ t.points ∧ y.1 ≠ i) ∧ (del i d a b t).cost ≤ d + 1 := by
  induction d generalizing a b with
  | zero =>
    intro t h h1 h2 h3
    refine ⟨trivial, fun y => ⟨fun c => by simp [del, points] at c, fun ⟨c1, c2⟩ => ?_⟩, le_rfl⟩
    have := (points_in (by omega) h).1 y c1
    simp only [pow_zero] at h3; omega
  | succ d ih =>
    intro t h h1 h2 h3
    have e := points_split h
    rw [pow_succ] at h3
    by_cases c : i ≤ (a + b) / 2
    · obtain ⟨a1, a2, a3⟩ := ih (ok_left h) h1 c (by omega)
      obtain ⟨j1, j2⟩ := join_ok a1 (ok_right h)
      simp only [del, c, if_true, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      refine ⟨j1, fun y => ?_, by omega⟩
      rw [j2, e, List.mem_append, List.mem_append, a2]
      have := fun hy => (points_in (by omega) (ok_right h)).1 y hy
      constructor
      · rintro (h | h)
        · exact ⟨Or.inl h.1, h.2⟩
        · exact ⟨Or.inr h, by have := this h; omega⟩
      · rintro ⟨h | h, h'⟩
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr h
    · obtain ⟨a1, a2, a3⟩ := ih (ok_right h) (by omega) h2 (by omega)
      obtain ⟨j1, j2⟩ := join_ok (ok_left h) a1
      simp only [del, c, if_false, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      refine ⟨j1, fun y => ?_, by omega⟩
      rw [j2, e, List.mem_append, List.mem_append, a2]
      have := fun hy => (points_in (by omega) (ok_left h)).1 y hy
      constructor
      · rintro (h | h)
        · exact ⟨Or.inl h, by have := this h; omega⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨h | h, h'⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, h'⟩

/-- **The list.** -/
theorem list_spec {d : ℕ} {a b : ℤ} : ∀ {t : Trie}, Ok d a b t → ∀ L, (listT t L).val = t.points ++ L ∧ (listT t L).cost ≤ (2 * d + 1) * t.points.length + 1 ∧ (t ≠ .nil → (listT t L).cost ≤ (2 * d + 1) * t.points.length) := by
  induction d generalizing a b with
  | zero => intro t h L; cases t with
    | nil => simp [listT, points]
    | leaf z => simp [listT, points]
    | node l r => exact h.elim
  | succ d ih => intro t h L; cases t with
    | nil => simp [listT, points]
    | leaf z => exact h.elim
    | node l r =>
      obtain ⟨r1, r2, r3⟩ := ih h.2.2 L
      obtain ⟨l1, l2, l3⟩ := ih h.2.1 (r.points ++ L)
      have main : (listT (.node l r) L).cost ≤ (2 * (d + 1) + 1) * (Trie.node l r).points.length := by
        have p1 := fun h0 => points_ne h.2.1 h0
        have p2 := fun h0 => points_ne h.2.2 h0
        simp only [listT, cost_bind, cost_tick, r1, points, List.length_append]
        have e : (2 * (d + 1) + 1) * (l.points.length + r.points.length) = (2 * d + 1) * l.points.length + (2 * d + 1) * r.points.length + 2 * (l.points.length + r.points.length) := by ring
        rw [e]
        by_cases c1 : l = .nil <;> by_cases c2 : r = .nil
        · exact (h.1.elim (fun h => h c1) fun h => h c2).elim
        · have := r3 c2; have := p2 c2; omega
        · have := l3 c1; have := p1 c1; omega
        · have := r3 c2; have := p2 c2; have := l3 c1; have := p1 c1; omega
      refine ⟨by simp only [listT, val_bind, r1, l1, points, List.append_assoc], main.trans (Nat.le_succ _), fun _ => main⟩

/-- Two sorted lists with the same points are equal. -/
theorem sorted_ext : ∀ {A B : List Point}, Sorted A → Sorted B → (∀ y, y ∈ A ↔ y ∈ B) → A = B := fun hA hB h => by
  have irr : ∀ {L : List Point}, Sorted L → L.Nodup := fun hL => hL.imp fun h e => by rw [e] at h; exact lt_irrefl _ h
  refine List.Perm.eq_of_pairwise (le := fun p r : Point => p.1 < r.1) (fun x y _ _ h1 h2 => absurd (h1.trans h2) (lt_irrefl _)) hA hB ((List.perm_ext_iff_of_nodup (irr hA) (irr hB)).2 h)

/-- **The tree of a sorted list.** -/
theorem fill_spec {d : ℕ} {a b : ℤ} (hd : b - a ≤ 2 ^ d) (hab : a ≤ b) : ∀ {Z : List Point}, Sorted Z → (∀ z ∈ Z, a < z.1 ∧ z.1 ≤ b) →
    Ok d a b (fill d a b Z).val ∧ (fill d a b Z).val.points = Z ∧ (fill d a b Z).cost ≤ (d + 1) * Z.length + 1
  | [], _, _ => ⟨ok_nil _ _ _, rfl, by simp [fill]⟩
  | z :: Z, hs, hz => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hs
    obtain ⟨i1, i2, i3⟩ := fill_spec hd hab h2 fun y hy => hz y (List.mem_cons_of_mem _ hy)
    obtain ⟨p1, p2, -, p4⟩ := put_spec i1 (hz z List.mem_cons_self).1 (hz z List.mem_cons_self).2 hd fun y hy => by rw [i2] at hy; have : z.1 < y.1 := h1 y hy; omega
    refine ⟨p1, sorted_ext (points_in hab p1).2 hs fun y => ?_, ?_⟩
    · change y ∈ (put z d a b (fill d a b Z).val).val.points ↔ _
      rw [p2, i2, List.mem_cons]
    · simp only [fill, cost_bind, List.length_cons]
      have : (d + 1) * (Z.length + 1) = (d + 1) * Z.length + (d + 1) := by ring
      omega

end Trie

end RangeLIS.Curve.Little
