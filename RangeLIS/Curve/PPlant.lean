import RangeLIS.Curve.PNet

/-!
# Making the trees

**Paper:** `lem:sources`.

"consecutive chunks of at most `⌈h/F⌉` sources from left to right": `chunk` has the arithmetic, `Node` the names `a 0 > … > a g` of a node, `Node.spec` that a node is right if its children are.  The induction on the height and the work are in `PLayer.lean`.
**Identifiers.**  The roles of a tree over the sources `lo … hi` have identifiers in `2 (lo - o) … 2 (hi - o)`.  The ranges of the children are disjoint, and between those of the children `k + 1` and `k` there is one number, which is that of the group `k`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open RangeLIS.PaperText.Below
open RangeLIS.Curve.Net (Role Visit)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)
open Steps

/-! ### Arithmetic of the chunks -/

theorem chunk {r F t c j : ℕ} (hF : 2 ≤ F) (hr : 2 ≤ r) (ht : r ≤ F ^ (t + 1)) (hc : c = (r + F - 1) / F) (hj : j = (r + c - 1) / c) : (1 ≤ c ∧ c ≤ F ^ t) ∧ (2 ≤ j ∧ j ≤ F) ∧ c * (j - 1) < r ∧ r ≤ c * j := by
  have a1 : c * F ≤ r + F - 1 := by rw [hc]; exact Nat.div_mul_le_self _ _
  have a2 : r + F - 1 < (c + 1) * F := by rw [hc]; exact (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_succ_self _)
  have a3 : 1 ≤ c := by by_contra q; obtain rfl : c = 0 := by omega
                        omega
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have a4 : (c' + 1) * F = c' * F + F := by ring
  have a5 : (c' + 1 + 1) * F = (c' + 1) * F + F := by ring
  have a6 : c' * 2 ≤ c' * F := Nat.mul_le_mul_left _ hF
  have b1 : j * (c' + 1) ≤ r + (c' + 1) - 1 := by rw [hj]; exact Nat.div_mul_le_self _ _
  have b2 : r + (c' + 1) - 1 < (j + 1) * (c' + 1) := by rw [hj]; exact (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_succ_self _)
  have b3 : (j + 1) * (c' + 1) = (c' + 1) * j + (c' + 1) := by ring
  have b4 : r ≤ (c' + 1) * j := by omega
  have b5 : 2 ≤ j := by
    by_contra q
    have : (c' + 1) * j ≤ (c' + 1) * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have b6 : (j' + 1) * (c' + 1) = (c' + 1) * j' + (c' + 1) := by ring
  have b7 : (c' + 1) * j' < r := by omega
  refine ⟨⟨a3, ?_⟩, ⟨b5, ?_⟩, b7, b4⟩
  · have : c' * F < F ^ t * F := by rw [← pow_succ]; omega
    exact Nat.lt_of_mul_lt_mul_right this
  · have : (c' + 1) * j' < (c' + 1) * F := by omega
    exact Nat.lt_of_mul_lt_mul_left this

theorem tableT_spec {α : Type} (x : α) (f : ℕ → α) (j : ℕ) : (∀ k < j, (tableT x ((List.range j).map f)).val k = f k) ∧ (∀ k, j ≤ k → (tableT x ((List.range j).map f)).val k = x) ∧ (tableT x ((List.range j).map f)).cost = j + 1 := by
  have e : ∀ k, (tableT x ((List.range j).map f)).val k = (((List.range j).map f)[k]?).getD x := fun k => by
    simp [tableT, Array.getD_eq_getD_getElem?]
  refine ⟨fun k hk => ?_, fun k hk => ?_, by simp [tableT]⟩
  · rw [e, List.getElem?_map, List.getElem?_range hk]; rfl
  · rw [e, List.getElem?_eq_none (by simpa using hk)]; rfl

/-! ### Identifiers -/

variable {W : Field} {F : ℕ} {g m : ℕ} {a : ℕ → ℤ} {n₁ o : ℤ} {kid : ℕ → Nest m}

/-- The identifiers of a tree over the sources `lo … hi`. -/
def Marked (o lo hi : ℤ) {h : ℕ} (N : Nest h) : Prop := (N.roles.map Role.id).Nodup ∧ ∀ x ∈ N.roles, 2 * (lo - o) ≤ x.id ∧ (x.id : ℤ) ≤ 2 * (hi - o)

theorem top_lt (hn : ∀ k < g, a (k + 1) ≤ a k) {k k' : ℕ} (h : k < k') (h' : k' ≤ g) : top n₁ a k' < a k := by
  cases k' with
  | zero => omega
  | succ k' => have := down_all (a := a) hn (Nat.le_of_lt_succ h) (by omega); show a k' - 1 < a k; omega

/-- The roles of a row, from the children and the groups. -/
theorem marks_row {w : ℤ} {cut : ℕ → ℤ} {id : ℕ → ℕ} (hn : ∀ k < g, a (k + 1) ≤ a k) (hk : ∀ k ≤ g, Marked o (a k) (top n₁ a k) (kid k)) (hi : ∀ k < g, ∀ k' < g, id k = id k' → k = k')
    (hd : ∀ k < g, ∀ k' ≤ g, 2 * (a k' - o) ≤ id k → (id k : ℤ) ≤ 2 * (top n₁ a k' - o) → False) : ((Nest.row w g cut a n₁ id kid).roles.map Role.id).Nodup := by
  rw [Nest.roles, List.map_append, List.map_map, List.map_flatMap, List.nodup_append']
  refine ⟨?_, List.nodup_flatMap.2 ⟨fun k hk' => (hk k (Nat.lt_succ_iff.1 (List.mem_range.1 hk'))).1, ?_⟩, ?_⟩
  · exact List.nodup_range.map_on fun k h k' h' e => hi k (List.mem_range.1 h) k' (List.mem_range.1 h') e
  · refine (List.pairwise_lt_range).imp_of_mem fun {k k'} h h' hlt => ?_
    have hk1 := Nat.lt_succ_iff.1 (List.mem_range.1 h)
    have hk2 := Nat.lt_succ_iff.1 (List.mem_range.1 h')
    intro z hz hz'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    obtain ⟨x', hx', e⟩ := List.mem_map.1 hz'
    have q := ((hk k hk1).2 x hx).1
    have q' := ((hk k' hk2).2 x' hx').2
    have := top_lt (n₁ := n₁) hn hlt hk2
    rw [e] at q'
    omega
  · intro z hz hz'
    obtain ⟨k, h, rfl⟩ := List.mem_map.1 hz
    obtain ⟨k', h', hz'⟩ := List.mem_flatMap.1 hz'
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hz'
    have hk2 := Nat.lt_succ_iff.1 (List.mem_range.1 h')
    have q := (hk k' hk2).2 x hx
    have e : x.id = id k := e
    rw [e] at q
    exact hd k (List.mem_range.1 h) k' hk2 q.1 q.2

/-! ### One node -/

/-- The names of a node with at least two children: `a 0 > … > a g = lo`. -/
structure Node (W : Field) (w y lo hi : ℤ) (g : ℕ) (cut a : ℕ → ℤ) : Prop where
  good : W.Good lo hi
  slots : ∀ i, lo ≤ i → i ≤ hi → w ≤ (W.p i).1 ∧ (W.p i).1 ≤ y
  names : ∀ k < g, a (k + 1) < a k
  first : a 0 ≤ hi
  last : a g = lo
  cuts : ∀ k < g, cut k = (W.p (a k)).1
  stop : cut g = y

namespace Node

variable {w y lo hi : ℤ} {cut : ℕ → ℤ}

theorem range (h : Node W w y lo hi g cut a) {k : ℕ} (hk : k ≤ g) : lo ≤ a k ∧ a k ≤ hi := by
  have hn : ∀ k < g, a (k + 1) ≤ a k := fun k hk => (h.names k hk).le
  exact ⟨by rw [← h.last]; exact down_all (a := a) hn hk le_rfl, (down_all (a := a) hn (Nat.zero_le k) hk).trans h.first⟩

theorem some (h : Node W w y lo hi g cut a) {k : ℕ} (hk : k ≤ g) : a k ≤ top hi a k ∧ top hi a k ≤ hi := by
  cases k with
  | zero => exact ⟨h.first, le_rfl⟩
  | succ k =>
    have h1 := h.names k (by omega)
    have h2 := h.range (k := k) (by omega)
    show a (k + 1) ≤ a k - 1 ∧ a k - 1 ≤ hi
    omega

theorem strict (h : Node W w y lo hi g cut a) {k : ℕ} (hk : k < g) : cut k < cut (k + 1) := by
  have h1 := h.names k hk
  have h2 := h.range (Nat.succ_le_of_lt hk)
  have h3 := h.range hk.le
  have h4 := (h.good.order _ _ h2.1 h1 h3.2).2
  rw [h.cuts k hk]
  rcases Nat.lt_or_ge (k + 1) g with q | q
  · rw [h.cuts (k + 1) q]; exact h4
  · obtain rfl : g = k + 1 := by omega
    rw [h.stop]; exact h4.trans_le (h.slots _ h2.1 h2.2).2

/-- The sources of a child lie in its slab. -/
theorem kids (h : Node W w y lo hi g cut a) {k : ℕ} (hk : k ≤ g) : ∀ i, a k ≤ i → i ≤ top hi a k → west w cut k ≤ (W.p i).1 ∧ (W.p i).1 ≤ cut k := fun i h1 h2 => by
  have b1 := h.range hk
  have b2 := h.some hk
  have i1 : lo ≤ i := b1.1.trans h1
  have i2 : i ≤ hi := h2.trans b2.2
  constructor
  · cases k with
    | zero => exact (h.slots i i1 i2).1
    | succ k =>
      have h2 : i ≤ a k - 1 := h2
      show cut k ≤ _
      rw [h.cuts k (by omega)]
      exact (h.good.order _ _ i1 (by omega : i < a k) (h.range (by omega)).2).2.le
  · rcases Nat.lt_or_ge k g with q | q
    · rw [h.cuts k q]
      rcases eq_or_lt_of_le h1 with rfl | h1
      · exact le_rfl
      · exact (h.good.order _ _ b1.1 h1 i2).2.le
    · obtain rfl : g = k := by omega
      rw [h.stop]; exact (h.slots i i1 i2).2

theorem west_le (h : Node W w y lo hi g cut a) {k : ℕ} (hk : k ≤ g) : west w cut k ≤ cut k :=
  (h.kids hk _ le_rfl (h.some hk).1).1.trans (h.kids hk _ le_rfl (h.some hk).1).2

/-- **A node is right if its children are right.** -/
theorem spec (h : Node W w y lo hi g cut a) (ho : o ≤ lo) (hg : g + 1 ≤ F) (hk : ∀ k ≤ g, (kid k).Ok W (west w cut k) (cut k) (a k) (top hi a k) ∧ (kid k).Tight F ∧ Marked o (a k) (top hi a k) (kid k)) :
    let N := Nest.row w g cut a hi (fun k => (2 * (a k - o) - 1).toNat) kid
    N.Ok W w y lo hi ∧ N.Tight F ∧ Marked o lo hi N := by
  have hn : ∀ k < g, a (k + 1) ≤ a k := fun k hk => (h.names k hk).le
  have ids : ∀ k < g, (((2 * (a k - o) - 1).toNat : ℕ) : ℤ) = 2 * (a k - o) - 1 := fun k hk => by
    have := h.names k hk
    have := (h.range (by omega : k + 1 ≤ g)).1
    exact Int.toNat_of_nonneg (by omega)
  have lh : lo ≤ hi := (h.range (Nat.zero_le g)).1.trans h.first
  refine ⟨⟨⟨rfl, h.stop, h.last, rfl, lh, by have := h.first; omega⟩, fun k hk => ⟨h.strict hk, hn k hk⟩, fun k h' => (hk k h').1⟩, ⟨hg, Or.inr fun k h' => (h.some h').1, fun k h' => (hk k h').2.1⟩, ?_, fun x hx => ?_⟩
  · refine marks_row hn (fun k h' => (hk k h').2.2) (fun k h1 k' h2 e => ?_) (fun k h1 k' h2 e1 e2 => ?_)
    · have e := congrArg (Nat.cast : ℕ → ℤ) e
      simp only [ids k h1, ids k' h2] at e
      rcases lt_trichotomy k k' with q | q | q
      · have := down_all (a := a) hn (by omega : k + 1 ≤ k') h2.le; have := h.names k h1; omega
      · exact q
      · have := down_all (a := a) hn (by omega : k' + 1 ≤ k) h1.le; have := h.names k' h2; omega
    · simp only [ids k h1] at e1 e2
      rcases Nat.lt_or_ge k k' with q | q
      · have := top_lt (n₁ := hi) hn q h2; omega
      · have := down_all (a := a) hn q h1.le; omega
  · rcases Nest.mem_roles_row.1 hx with ⟨k, h1, rfl⟩ | ⟨k, h1, hx⟩
    · have e := ids k h1
      have := h.names k h1
      have := h.range (by omega : k + 1 ≤ g)
      have := h.range h1.le
      show 2 * (lo - o) ≤ (((2 * (a k - o) - 1).toNat : ℕ) : ℤ) ∧ (((2 * (a k - o) - 1).toNat : ℕ) : ℤ) ≤ 2 * (hi - o)
      rw [e]; omega
    · have q := (hk k h1).2.2.2 x hx
      have := h.range h1
      have := (h.some h1).2
      omega

end Node

end RangeLIS.Curve.Pass
