import RangeLIS.PaperText.EMaxima
import RangeLIS.PaperText.EScores

/-!
# `E*.lean`, part 21: `lem:terms` (a section of an earlier version of the text): definitions of leaves, rectangles, terms and spans, and (a)

A term is the *set* of its pairs `(x,z)`. The tree is given by the recursion of `Term`: `Term α β` are the terms of the subtree of the node `[α,β]`. `P` are the points at birth, `p` is the number `P` of the text.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

/-- `T₀(x,z)` of the slab `(a,b]` -/
def tr (P : Finset Pt) (a b x z : ℤ) : ℕ := ch P (a, x) (b, z)

/-- the points of the slab with heights in `(x,z]` -/
def pts (P : Finset Pt) (a b x z : ℤ) : Finset Pt := P.filter fun c => (a < c.1 ∧ c.1 ≤ b) ∧ x < c.2 ∧ c.2 ≤ z

/-- `μ = ⌊(α+β+1)/2⌋` -/
def mid (α β : ℤ) : ℤ := (α + β + 1) / 2

/-- "The values below `256V` are cut into intervals of `V` values, and for each `e ≥ 0` the values from `256·2^e V` up to `512·2^e V` are cut into `256` intervals of `2^e V` values."
`Cls V f k v`: the value `v` is in the interval of the `k` values from `f` on. -/
inductive Cls (V : ℕ) : ℕ → ℕ → ℕ → Prop
  | low (j v : ℕ) : j < 256 → j * V ≤ v → v < (j + 1) * V → Cls V (j * V) V v
  | high (e j v : ℕ) : j < 256 → (256 + j) * (2 ^ e * V) ≤ v → v < (256 + j + 1) * (2 ^ e * V) → Cls V ((256 + j) * (2 ^ e * V)) (2 ^ e * V) v

inductive TKind
  | leaf | low | high
  deriving DecidableEq

/-- the pairs `x < μ ≤ z` of a node -/
def Across (α β : ℤ) (q : ℤ × ℤ) : Prop := (α ≤ q.1 ∧ q.1 < mid α β) ∧ mid α β ≤ q.2 ∧ q.2 ≤ β

/-- "all pairs with both values below `256V` form a single rectangle, the *low* one of the node" -/
def lowRect (P : Finset Pt) (a b : ℤ) (V : ℕ) (α β : ℤ) : Set (ℤ × ℤ) := {q | Across α β q ∧ tr P a b q.1 (mid α β) < 256 * V ∧ tr P a b (mid α β) q.2 < 256 * V}

/-- "A *rectangle* consists of one interval of starts and one of ends": `c = ((f₁,k₁),(f₂,k₂))` are the two intervals of values -/
def rect (P : Finset Pt) (a b : ℤ) (V : ℕ) (α β : ℤ) (c : (ℕ × ℕ) × ℕ × ℕ) : Set (ℤ × ℤ) :=
  {q | Across α β q ∧ Cls V c.1.1 c.1.2 (tr P a b q.1 (mid α β)) ∧ Cls V c.2.1 c.2.2 (tr P a b (mid α β) q.2)}

/-- **The terms** in the subtree of the node `[α,β]`: if at most `p` points have heights in `(α,β]`, one leaf with all pairs `α ≤ x ≤ z ≤ β`; otherwise the rectangles of the node (only non-empty ones)
and the terms of the children `[α,μ-1]` and `[μ,β]`. -/
inductive Term (P : Finset Pt) (a b : ℤ) (p V : ℕ) : ℤ → ℤ → TKind → Set (ℤ × ℤ) → Prop
  | leaf (α β : ℤ) : (pts P a b α β).card ≤ p → α ≤ β → Term P a b p V α β .leaf {q | α ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ β}
  | low (α β : ℤ) : p < (pts P a b α β).card → (lowRect P a b V α β).Nonempty → Term P a b p V α β .low (lowRect P a b V α β)
  | high (α β : ℤ) (c : (ℕ × ℕ) × ℕ × ℕ) (q : ℤ × ℤ) : p < (pts P a b α β).card → q ∈ rect P a b V α β c → q ∉ lowRect P a b V α β → Term P a b p V α β .high (rect P a b V α β c)
  | left (α β : ℤ) (k : TKind) (t : Set (ℤ × ℤ)) : p < (pts P a b α β).card → Term P a b p V α (mid α β - 1) k t → Term P a b p V α β k t
  | right (α β : ℤ) (k : TKind) (t : Set (ℤ × ℤ)) : p < (pts P a b α β).card → Term P a b p V (mid α β) β k t → Term P a b p V α β k t

variable {P : Finset Pt} {a b α β : ℤ} {p V : ℕ}

/-! ### Values and their intervals -/

theorem Cls.exists_of (hV : 1 ≤ V) (v : ℕ) : ∃ f k, Cls V f k v := by
  rcases lt_or_ge v (256 * V) with h | h
  · exact ⟨_, _, .low (v / V) v ((Nat.div_lt_iff_lt_mul hV).2 h) (Nat.div_mul_le_self v V) (by have := Nat.lt_div_mul_add (a := v) hV; rw [Nat.add_mul, Nat.one_mul]; exact this)⟩
  · have h0 : v / (256 * V) ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.div_pos h (by omega))
    set e := Nat.log 2 (v / (256 * V))
    have h1 : 2 ^ e * (256 * V) ≤ v := (Nat.le_div_iff_mul_le (by omega)).1 (Nat.pow_log_le_self 2 h0)
    have h2 : v < 2 ^ (e + 1) * (256 * V) := (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_pow_succ_log_self (by norm_num) _)
    have pos : 0 < 2 ^ e * V := Nat.mul_pos (by positivity) hV
    have q1 : 256 ≤ v / (2 ^ e * V) := (Nat.le_div_iff_mul_le pos).2 (by calc _ = 2 ^ e * (256 * V) := by ring
                                                                         _ ≤ v := h1)
    have q2 : v / (2 ^ e * V) < 512 := (Nat.div_lt_iff_lt_mul pos).2 (by calc v < _ := h2
                                                                         _ = 512 * (2 ^ e * V) := by ring)
    have e1 : 256 + (v / (2 ^ e * V) - 256) = v / (2 ^ e * V) := by omega
    exact ⟨_, _, .high e (v / (2 ^ e * V) - 256) v (by omega) (by rw [e1]; exact Nat.div_mul_le_self v _)
      (by rw [e1, Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add pos)⟩

private theorem mul_close {j j' W v : ℕ} (h1 : j * W ≤ v) (h2 : v < (j' + 1) * W) : j ≤ j' := by
  by_contra h
  exact absurd (h1.trans_lt h2) (not_lt.2 (Nat.mul_le_mul_right W (by omega)))

/-- the intervals of values are disjoint -/
theorem Cls.unique {f k f' k' v : ℕ} (h : Cls V f k v) (h' : Cls V f' k' v) : f = f' ∧ k = k' := by
  have two : ∀ {j v : ℕ}, j < 256 → v < (j + 1) * V → v < 256 * V := fun h1 h2 => h2.trans_le (Nat.mul_le_mul_right V (by omega))
  have big : ∀ {e j v : ℕ}, (256 + j) * (2 ^ e * V) ≤ v → 256 * V ≤ v := fun {e j v} h => le_trans (Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_left V (by positivity))) h
  cases h with
  | low j _ a1 a2 a3 =>
    cases h' with
    | low j' _ b1 b2 b3 => rw [le_antisymm (mul_close a2 b3) (mul_close b2 a3)]; exact ⟨rfl, rfl⟩
    | high e' j' _ b1 b2 b3 => exact absurd (big b2) (not_le.2 (two a1 a3))
  | high e j _ a1 a2 a3 =>
    cases h' with
    | low j' _ b1 b2 b3 => exact absurd (big a2) (not_le.2 (two b1 b3))
    | high e' j' _ b1 b2 b3 =>
      have key : ∀ {e e' j j' : ℕ}, j < 256 → (256 + j') * (2 ^ e' * V) ≤ v → v < (256 + j + 1) * (2 ^ e * V) → e' ≤ e := fun {e e' j j'} c1 c2 c3 => by
        by_contra h
        have : 2 ^ (e + 1) ≤ 2 ^ e' := Nat.pow_le_pow_right (by norm_num) (by omega)
        have d1 : 512 * (2 ^ e * V) ≤ 256 * (2 ^ e' * V) := by
          have := Nat.mul_le_mul_right (256 * V) this
          calc _ = 2 ^ (e + 1) * (256 * V) := by ring
            _ ≤ _ := this
            _ = _ := by ring
        have d2 : 256 * (2 ^ e' * V) ≤ (256 + j') * (2 ^ e' * V) := Nat.mul_le_mul_right _ (by omega)
        have d3 : (256 + j + 1) * (2 ^ e * V) ≤ 512 * (2 ^ e * V) := Nat.mul_le_mul_right _ (by omega)
        omega
      obtain rfl : e = e' := le_antisymm (key b1 a2 b3) (key a1 b2 a3)
      have := mul_close a2 b3
      have := mul_close b2 a3
      obtain rfl : j = j' := by omega
      exact ⟨rfl, rfl⟩

/-- the first value of the interval says whether it is below `256V` -/
theorem Cls.small {f k v : ℕ} (h : Cls V f k v) : v < 256 * V ↔ f < 256 * V := by
  cases h with
  | low j _ a1 a2 a3 =>
    have pos : 0 < V := by
      rcases Nat.eq_zero_or_pos V with z | z
      · subst z; simp at a3
      · exact z
    exact ⟨fun _ => Nat.mul_lt_mul_of_pos_right a1 pos, fun _ => a3.trans_le (Nat.mul_le_mul_right V (by omega))⟩
  | high e j _ a1 a2 a3 =>
    have : 256 * V ≤ (256 + j) * (2 ^ e * V) := Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_left V (by positivity))
    omega

/-! ### (a) -/

theorem mid_bounds (h : α < β) : α < mid α β ∧ mid α β ≤ β := by unfold mid; omega

theorem pts_empty (h : β ≤ α) : (pts P a b α β).card = 0 := by
  rw [pts, Finset.filter_eq_empty_iff.2 fun c _ h' => by have := h'.2; omega]; rfl

/-- a node that is divided has at least two heights -/
theorem divided (h : p < (pts P a b α β).card) : α < β := by
  by_contra n
  rw [pts_empty (not_lt.1 n)] at h
  exact absurd h (Nat.not_lt_zero _)

theorem rect_eq {c c' : (ℕ × ℕ) × ℕ × ℕ} {q : ℤ × ℤ} (h : q ∈ rect P a b V α β c) (h' : q ∈ rect P a b V α β c') : c = c' := by
  obtain ⟨e1, e2⟩ := h.2.1.unique h'.2.1
  obtain ⟨e3, e4⟩ := h.2.2.unique h'.2.2
  exact Prod.ext (Prod.ext e1 e2) (Prod.ext e3 e4)

/-- a high rectangle has no pair of the low one -/
theorem high_not_low {c : (ℕ × ℕ) × ℕ × ℕ} {q q' : ℤ × ℤ} (h : q ∈ rect P a b V α β c) (n : q ∉ lowRect P a b V α β) (h' : q' ∈ rect P a b V α β c) : q' ∉ lowRect P a b V α β := by
  have iff : ∀ {f k v w : ℕ}, Cls V f k v → Cls V f k w → v < 256 * V → w < 256 * V := fun h1 h2 h3 => h2.small.2 (h1.small.1 h3)
  exact fun hl => n ⟨h.1, iff h'.2.1 h.2.1 hl.2.1, iff h'.2.2 h.2.2 hl.2.2⟩

/-- the pairs of a term of the subtree lie in the node -/
theorem Term.inside {k : TKind} {t : Set (ℤ × ℤ)} (h : Term P a b p V α β k t) : ∀ q ∈ t, α ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ β := by
  induction h with
  | leaf α β _ _ => exact fun q hq => hq
  | low α β _ _ => exact fun q hq => ⟨hq.1.1.1, hq.1.1.2.le.trans hq.1.2.1, hq.1.2.2⟩
  | high α β c q _ _ _ => exact fun q hq => ⟨hq.1.1.1, hq.1.1.2.le.trans hq.1.2.1, hq.1.2.2⟩
  | left α β k t h0 _ ih => exact fun q hq => by have := ih q hq; have := mid_bounds (divided h0); omega
  | right α β k t h0 _ ih => exact fun q hq => by have := ih q hq; have := mid_bounds (divided h0); omega

/-- **`lem:terms` (a)**: "Every pair belongs to exactly one term. In a leaf there are at most `P` points at birth." The pairs are those with `x₋ ≤ x ≤ z ≤ x₊`, and `Term … x₋ x₊` are the terms of the whole tree.
Difference: none; the second sentence is `lem_terms_a_leaf` (`ETermsD.lean`). -/
theorem _root_.RangeLIS.PaperText.lem_terms_a (hV : 1 ≤ V) {xm xp x z : ℤ} (hx : xm ≤ x) (hxz : x ≤ z) (hz : z ≤ xp) : ∃! t, (∃ k, Term P a b p V xm xp k t) ∧ (x, z) ∈ t := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, xp - xm < k := ⟨(xp - xm).toNat + 1, by omega⟩
  induction k generalizing xm xp with
  | zero => omega
  | succ k ih =>
    rcases le_or_gt (pts P a b xm xp).card p with small | large
    · refine ⟨_, ⟨⟨.leaf, .leaf xm xp small (by omega)⟩, hx, hxz, hz⟩, ?_⟩
      rintro t ⟨⟨k, ht⟩, -⟩
      cases ht with
      | leaf => rfl
      | low _ _ h => omega
      | high _ _ _ _ h => omega
      | left _ _ _ _ h => omega
      | right _ _ _ _ h => omega
    have mb := mid_bounds (divided large)
    rcases lt_or_ge z (mid xm xp) with c | c
    · obtain ⟨t, ⟨⟨k', h1⟩, h2⟩, u⟩ := ih (xm := xm) (xp := mid xm xp - 1) hx (by omega) (by push_cast at hk; omega)
      refine ⟨t, ⟨⟨k', .left _ _ _ _ large h1⟩, h2⟩, ?_⟩
      rintro t' ⟨⟨k'', ht⟩, m⟩
      cases ht with
      | leaf _ _ h => omega
      | low => exact absurd m.1.2.1 (not_le.2 c)
      | high => exact absurd m.1.2.1 (not_le.2 c)
      | left _ _ _ _ _ h => exact u t' ⟨⟨k'', h⟩, m⟩
      | right _ _ _ _ _ h => have := h.inside _ m; dsimp only at this; omega
    rcases le_or_gt (mid xm xp) x with d | d
    · obtain ⟨t, ⟨⟨k', h1⟩, h2⟩, u⟩ := ih (xm := mid xm xp) (xp := xp) d hz (by push_cast at hk; omega)
      refine ⟨t, ⟨⟨k', .right _ _ _ _ large h1⟩, h2⟩, ?_⟩
      rintro t' ⟨⟨k'', ht⟩, m⟩
      cases ht with
      | leaf _ _ h => omega
      | low => exact absurd m.1.1.2 (not_lt.2 d)
      | high => exact absurd m.1.1.2 (not_lt.2 d)
      | left _ _ _ _ _ h => have := h.inside _ m; dsimp only at this; omega
      | right _ _ _ _ _ h => exact u t' ⟨⟨k'', h⟩, m⟩
    -- a pair of the node itself
    have ac : Across xm xp (x, z) := ⟨⟨hx, d⟩, c, hz⟩
    by_cases l : (x, z) ∈ lowRect P a b V xm xp
    · refine ⟨_, ⟨⟨.low, .low xm xp large ⟨_, l⟩⟩, l⟩, ?_⟩
      rintro t' ⟨⟨k'', ht⟩, m⟩
      cases ht with
      | leaf _ _ h => omega
      | low => rfl
      | high _ _ c q _ h n => exact absurd l (high_not_low h n m)
      | left _ _ _ _ _ h => have := h.inside _ m; dsimp only at this; omega
      | right _ _ _ _ _ h => have := h.inside _ m; dsimp only at this; omega
    · obtain ⟨f₁, k₁, h1⟩ := Cls.exists_of hV (tr P a b x (mid xm xp))
      obtain ⟨f₂, k₂, h2⟩ := Cls.exists_of hV (tr P a b (mid xm xp) z)
      have m₀ : (x, z) ∈ rect P a b V xm xp ((f₁, k₁), (f₂, k₂)) := ⟨ac, h1, h2⟩
      refine ⟨_, ⟨⟨.high, .high xm xp _ _ large m₀ l⟩, m₀⟩, ?_⟩
      rintro t' ⟨⟨k'', ht⟩, m⟩
      cases ht with
      | leaf _ _ h => omega
      | low => exact absurd m l
      | high _ _ c q _ h n => rw [rect_eq m m₀]
      | left _ _ _ _ _ h => have := h.inside _ m; dsimp only at this; omega
      | right _ _ _ _ _ h => have := h.inside _ m; dsimp only at this; omega

end E
end RangeLIS.PaperText
