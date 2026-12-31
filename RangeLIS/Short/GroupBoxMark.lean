import RangeLIS.Short.GroupBoxTall

/-!
# Short proof: lem:group-boxes, "Place": the boxes that one marked term meets

`meets`, `inT`: the hull times the ends meets the term, is contained in it.  **`rect_unique`**: every pair, also one with `x > z`, is in at most one term; so a box contained in a term meets no other one.
**`markT_spec`**: the program finds exactly the boxes that the term meets; at most two of them are not contained.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot Path Box Ordered)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L lt_L six_le)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Short.Pass

/-- The hull times the ends of the box. -/
def hullBox (p : Pre) : Box := ⟨p.q.fst.x, p.q.lst.x, p.q.B.c₁, p.q.B.c₂⟩

/-- It meets the term. -/
def meets (t : Term) (p : Pre) : Bool := decide ((t.X₀ ≤ p.q.lst.x ∧ p.q.fst.x ≤ t.X₁) ∧ t.C₀ ≤ p.q.B.c₂ ∧ p.q.B.c₁ ≤ t.C₁)

/-- Increasing lists with the same members are equal. -/
theorem range_filter {a c l : ℕ} (hc : c ≤ l) (p : ℕ → Bool) (h : ∀ i < l, p i = true ↔ a ≤ i ∧ i < c) : List.range' a (c - a) = (List.range l).filter p := by
  have s1 : (List.range' a (c - a)).Pairwise (· < ·) := List.pairwise_lt_range'
  have s2 : ((List.range l).filter p).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  refine List.Perm.eq_of_pairwise (fun x y _ _ a b => absurd a (by omega)) s1 s2 ((List.perm_ext_iff_of_nodup (s1.imp fun h => h.ne) (s2.imp fun h => h.ne)).2 fun i => ?_)
  rw [List.mem_range'_1, List.mem_filter, List.mem_range]
  constructor
  · intro k; exact ⟨by omega, (h i (by omega)).2 (by omega)⟩
  · rintro ⟨k1, k2⟩; have := (h i k1).1 k2; omega

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ} {P : Mk (X.group f) → Placed}

/-- **Every pair is in at most one term.** -/
theorem rect_unique (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {i j : ℕ} {s t : TermView} (hs : ((X.group f).term i).val = some s) (ht : ((X.group f).term j).val = some t) {x z : ℤ}
    (a : s.box.Site x ∧ s.box.End z) (b : t.box.Site x ∧ t.box.End z) : i = j := by
  rcases le_or_gt x z with c | c
  · exact term_unique A hf hs ht c a b
  · have leaf : ∀ {j t}, ((X.group f).term j).val = some t → t.box.Site x ∧ t.box.End z → t.box.Site z := fun {j t} ht b => by
      have k := (term_good A hf ht).kind
      have := b.1.1; have := b.1.2; have := b.2.1; have := b.2.2
      split_ifs at k
      · exact ⟨by omega, by omega⟩
      · omega
    exact term_unique A hf hs ht le_rfl ⟨leaf hs a, a.2⟩ ⟨leaf ht b, b.2⟩

theorem pre_le' (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {p : Pre} (h : PreGood C W (X.group f) D f u p) : p.q.fst.x ≤ p.q.lst.x := by
  obtain ⟨⟨a, b⟩, ⟨s1, s2⟩, -⟩ := half_facts A hf h.half
  have go := gAt_ok A hf (A.dates.1.trans A.dates.2) le_rfl
  exact lbest_mono go.famF go.ordT a.1 h.half.names.2.2 a.2 b.1 h.half.ends.2.2 b.2 s1 s2

theorem pre_step (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {p p' : Pre} (h : PreGood C W (X.group f) D f u p) (h' : PreGood C W (X.group f) D f u p') (o : After p p') : p.q.lst.x ≤ p'.q.fst.x := by
  obtain ⟨⟨a, b⟩, ⟨s1, s2⟩, -⟩ := half_facts A hf h.half
  obtain ⟨⟨a', b'⟩, ⟨s1', s2'⟩, -⟩ := half_facts A hf h'.half
  have go := gAt_ok A hf (A.dates.1.trans A.dates.2) le_rfl
  exact lbest_mono go.famF go.ordT (a.1.trans h.half.names.2.2) o.1 (h'.half.names.2.2.trans a'.2) (b.1.trans h.half.ends.2.2) o.2 (h'.half.ends.2.2.trans b'.2) s2 s1'

/-- A box that is met has a pair in the term, and a contained one has all. -/
theorem meets_iff {t : Term} {p : Pre} (h1 : p.q.fst.x ≤ p.q.lst.x) (h2 : p.q.B.c₁ ≤ p.q.B.c₂) (hx : t.X₀ ≤ t.X₁) (hc : t.C₀ ≤ t.C₁) :
    (meets t p = true ↔ ∃ x z, (hullBox p).Has x z ∧ Rect t x z) ∧ (inT t p = true ↔ ∀ x z, (hullBox p).Has x z → Rect t x z) := by
  constructor
  · constructor
    · intro h
      obtain ⟨⟨a, b⟩, c, d⟩ := of_decide_eq_true h
      exact ⟨max t.X₀ p.q.fst.x, max t.C₀ p.q.B.c₁, ⟨⟨le_max_right _ _, max_le a h1⟩, le_max_right _ _, max_le c h2⟩, ⟨le_max_left _ _, max_le hx b⟩, le_max_left _ _, max_le hc d⟩
    · rintro ⟨x, z, ⟨⟨a, b⟩, c, d⟩, ⟨e, f⟩, g, h⟩
      simp only [hullBox] at a b c d
      exact decide_eq_true ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  · constructor
    · intro h x z k
      obtain ⟨⟨a, b⟩, c, d⟩ := of_decide_eq_true h
      exact ⟨⟨a.trans k.1.1, k.1.2.trans b⟩, c.trans k.2.1, k.2.2.trans d⟩
    · intro h
      have a := h p.q.fst.x p.q.B.c₁ ⟨⟨le_rfl, h1⟩, le_rfl, h2⟩
      have b := h p.q.lst.x p.q.B.c₂ ⟨⟨h1, le_rfl⟩, h2, le_rfl⟩
      exact decide_eq_true ⟨⟨a.1.1, b.1.2⟩, a.2.1, b.2.2⟩

/-- The numbers of the boxes that the term contains, and of those that it only meets. -/
def inL (t : Term) (pr : ℕ → Pre) (l : ℕ) : List ℕ := (List.range l).filter fun i => inT t (pr i)
def cutL (t : Term) (pr : ℕ → Pre) (l : ℕ) : List ℕ := (List.range l).filter fun i => meets t (pr i) && !inT t (pr i)

/-- What the binary searches find. -/
theorem range_meets (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {t : Term} {pr : ℕ → Pre} {l d : ℕ} (hl : l < 2 ^ d) (good : ∀ i < l, PreGood C W (X.group f) D f u (pr i)) (o : ∀ i j, i < j → j < l → After (pr i) (pr j)) :
    let a := firstT (fun i => decide (t.X₀ ≤ (pr i).q.lst.x ∧ t.C₀ ≤ (pr i).q.B.c₂)) d 0 l
    let c := firstT (fun i => decide (t.X₁ < (pr i).q.fst.x ∨ t.C₁ < (pr i).q.B.c₁)) d 0 l
    List.range' a.val (c.val - a.val) = (List.range l).filter (fun i => meets t (pr i)) ∧ a.cost + c.cost ≤ 2 * d + 2 := by
  have up : ∀ i j, i ≤ j → j < l → (pr i).q.lst.x ≤ (pr j).q.lst.x ∧ (pr i).q.fst.x ≤ (pr j).q.fst.x ∧ (pr i).q.B.c₂ ≤ (pr j).q.B.c₂ ∧ (pr i).q.B.c₁ ≤ (pr j).q.B.c₁ := fun i j ij hj => by
    rcases Nat.lt_or_eq_of_le ij with k | rfl
    · have gi := good i (by omega); have gj := good j hj
      have := pre_step A hf gi gj (o i j k hj); have := (o i j k hj).2
      have := pre_le' A hf gi; have := pre_le' A hf gj; have := gi.half.ends.2.2; have := gj.half.ends.2.2
      omega
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  obtain ⟨a1, a2, a3⟩ := firstT_spec (p := fun i => decide (t.X₀ ≤ (pr i).q.lst.x ∧ t.C₀ ≤ (pr i).q.B.c₂)) d 0 l (Nat.zero_le _) (by omega) fun i j ij hj h => by
    have := of_decide_eq_true h; have := up i j ij hj; exact decide_eq_true (by omega)
  obtain ⟨c1, c2, c3⟩ := firstT_spec (p := fun i => decide (t.X₁ < (pr i).q.fst.x ∨ t.C₁ < (pr i).q.B.c₁)) d 0 l (Nat.zero_le _) (by omega) fun i j ij hj h => by
    have := of_decide_eq_true h; have := up i j ij hj; exact decide_eq_true (by omega)
  intro a c
  refine ⟨range_filter c1.2 _ fun i hi => ?_, (Nat.add_le_add a3 c3).trans (by omega)⟩
  have k1 := a2 i (Nat.zero_le _) hi
  have k2 := c2 i (Nat.zero_le _) hi
  rw [decide_eq_true_iff] at k1 k2
  rw [← k1, ← not_le, ← k2]
  unfold meets
  rw [decide_eq_true_iff]
  omega

/-- **At most two boxes of the list are cut by a term.** -/
theorem cutL_two (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {t : Term} (hx : t.X₀ ≤ t.X₁) (hc : t.C₀ ≤ t.C₁) {pr : ℕ → Pre} {l : ℕ} (good : ∀ i < l, PreGood C W (X.group f) D f u (pr i)) (o : ∀ i j, i < j → j < l → After (pr i) (pr j)) : (cutL t pr l).length ≤ 2 := by
  classical
  have ob : Ordered ((List.range l).map fun i => hullBox (pr i)) := List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {i j} hi hj ij => by
    have hi := List.mem_range.1 hi; have hj := List.mem_range.1 hj
    exact ⟨pre_step A hf (good i hi) (good j hj) (o i j ij hj), (o i j ij hj).2⟩) List.pairwise_lt_range)
  have p2 := Curve.partial_two (rect_boxed t) ob
  rw [countP_map'] at p2
  unfold cutL
  rw [← List.countP_eq_length_filter]
  refine le_trans (List.countP_mono_left fun i hi h => ?_) p2
  have hi := List.mem_range.1 hi
  obtain ⟨m1, m2⟩ := meets_iff (pre_le' A hf (good i hi)) (good i hi).half.ends.2.2 hx hc
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  refine decide_eq_true ⟨m1.1 h1, ?_⟩
  by_contra no
  push Not at no
  rw [m2.2 no] at h2; cases h2

end

end RangeLIS.Short.Grp
