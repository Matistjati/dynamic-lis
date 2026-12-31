import RangeLIS.Short.SteepProduct
import RangeLIS.Short.ContactsDefs

/-!
# Short proof, §12.3 "Who pays for a patch": **`lem_charge`** (lem:charge)

**Paper:** `sec:charge`.

* `lem_charge`: the sum of `k_t` over the terms whose ends are asked.
* `path_charge`: on `N × Ξ` the family changes by the patches that contain some but not all of its pairs, through ordered families, and by one constant.  `product_charge`: the same for `w_i(p)` and for the products.

**"Boxes with ends in `Z`"** must mean: *all* ends in `Z`.  If a box counts for each term that contains *some* of its ends, the sum is not `≲ k`: `charge_meets`, one box, one patch, as many terms as we like.  (The proof of lem:group-boxes needs only the right reading, because "Place" has put `W × [z₁,z₂]` into the term before.)
-/

set_option autoImplicit false

namespace RangeLIS.Short.Pass

open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed Edit)

/-- A term with the interval of its node: `n₀ … n₁`, at the depth `d`. -/
structure Placed extends Term where
  (n₀ n₁ : ℤ)
  d : ℕ

/-- The boxes `b` (names × ends) of the list with all ends in the term. -/
def Asks (t : Term) (b : Box) : Prop := t.C₀ ≤ b.c₁ ∧ b.c₂ ≤ t.C₁

/-- `a … b` is "the smallest interval of names that contains the names of all boxes of the list with ends in `Z`"; there is such a box. -/
structure NameHull (bs : List Box) (t : Term) (a b : ℤ) : Prop where
  low : ∃ c ∈ bs, Asks t c ∧ c.r₁ = a
  high : ∃ c ∈ bs, Asks t c ∧ c.r₂ = b
  all : ∀ c ∈ bs, Asks t c → a ≤ c.r₁ ∧ c.r₂ ≤ b

variable {τ : Type} [Fintype τ]

/-- What the text says of the terms: "Each term belongs to a node of a binary tree of intervals of heights, and `Ξ` and `Z` lie in the interval of the node.  The tree has `≲ 1` depths (`D`), the nodes of one depth are disjoint, and each has `≲ 1` terms (`c`)." -/
structure Tree (P : τ → Placed) (D c : ℕ) : Prop where
  inside : ∀ t, ((P t).n₀ ≤ (P t).X₀ ∧ (P t).X₁ ≤ (P t).n₁) ∧ (P t).n₀ ≤ (P t).C₀ ∧ (P t).C₁ ≤ (P t).n₁
  depth : ∀ t, (P t).d < D
  disjoint : ∀ s t, (P s).d = (P t).d → (P s).n₀ = (P t).n₀ ∨ (P s).n₁ < (P t).n₀ ∨ (P t).n₁ < (P s).n₀
  few : ∀ s, by classical exact (Finset.univ.filter fun t => (P t).d = (P s).d ∧ (P t).n₀ = (P s).n₀).card ≤ c

/-- Of two boxes of an ordered list, the one with the smaller ends comes first. -/
theorem names_le {bs : List Box} (o : Ordered bs) (ne : ∀ b ∈ bs, b.r₁ ≤ b.r₂ ∧ b.c₁ ≤ b.c₂) {a b : Box} (ha : a ∈ bs) (hb : b ∈ bs) (h : a.c₂ < b.c₁) : a.r₂ ≤ b.r₁ := by
  have na := ne a ha; have nb := ne b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have o := List.pairwise_iff_getElem.1 o
  rcases lt_trichotomy i j with c | rfl | c
  · exact (o i j hi hj c).1
  · omega
  · have := (o j i hj hi c).2; omega

open Classical in
/-- One patch and one depth: at most two nodes, so at most `2c` terms. -/
theorem charge_depth {P : τ → Placed} {D c : ℕ} (H : Tree P D c) {bs : List Box} (o : Ordered bs) (ne : ∀ b ∈ bs, b.r₁ ≤ b.r₂ ∧ b.c₁ ≤ b.c₂) {lo hi : τ → ℤ} {A : ℤ → ℤ → Prop} (hA : Boxed A) (δ : ℕ) :
    (Finset.univ.filter fun t => (P t).d = δ ∧ NameHull bs (P t).toTerm (lo t) (hi t) ∧ Part A ⟨lo t, hi t, (P t).X₀, (P t).X₁⟩).card ≤ 2 * c := by
  set K := Finset.univ.filter fun t => (P t).d = δ ∧ NameHull bs (P t).toTerm (lo t) (hi t) ∧ Part A ⟨lo t, hi t, (P t).X₀, (P t).X₁⟩ with hK
  have mem : ∀ t, t ∈ K ↔ (P t).d = δ ∧ NameHull bs (P t).toTerm (lo t) (hi t) ∧ Part A ⟨lo t, hi t, (P t).X₀, (P t).X₁⟩ := fun t => by simp [hK]
  -- between two terms further apart lies no partial one
  have mid : ∀ s ∈ K, ∀ t ∈ K, ∀ u ∈ K, (P s).n₁ < (P t).n₀ → (P t).n₁ < (P u).n₀ → False := fun s hs t ht u hu h1 h2 => by
    obtain ⟨-, Hs, ⟨p, x, a1, a2⟩, -⟩ := (mem s).1 hs
    obtain ⟨-, Ht, -, q, y, b1, b2⟩ := (mem t).1 ht
    obtain ⟨-, Hu, ⟨r, w, c1, c2⟩, -⟩ := (mem u).1 hu
    have is := H.inside s; have it := H.inside t; have iu := H.inside u
    simp only [Box.Has] at a1 b1 c1
    obtain ⟨b, hb, ab, eb⟩ := Hs.high
    obtain ⟨b', hb', ab', eb'⟩ := Ht.low
    obtain ⟨d, hd, ad, ed⟩ := Ht.high
    obtain ⟨d', hd', ad', ed'⟩ := Hu.low
    unfold Asks at ab ab' ad ad'
    have n1 := names_le o ne hb hb' (by omega)
    have n2 := names_le o ne hd hd' (by omega)
    exact b2 (hA p r x w q y a2 c2 (by omega) (by omega) (by omega) (by omega))
  have im : (K.image fun t => (P t).n₀).card ≤ 2 := by
    by_contra k
    obtain ⟨a, b, d, ha, hb, hd, ab, ad, bd⟩ := Finset.two_lt_card_iff.1 (not_le.1 k)
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hd
    have ds := ((mem s).1 hs).1; have dt := ((mem t).1 ht).1; have du := ((mem u).1 hu).1
    have m := fun s hs t ht u hu => mid s hs t ht u hu
    rcases H.disjoint s t (ds.trans dt.symm) with e | e | e
    · exact ab e
    all_goals rcases H.disjoint t u (dt.trans du.symm) with e' | e' | e'
    any_goals first | exact absurd e' bd | skip
    all_goals rcases H.disjoint s u (ds.trans du.symm) with e'' | e'' | e''
    any_goals first | exact absurd e'' ad | skip
    · exact m s hs t ht u hu e e'
    · exact m s hs t ht u hu e e'
    · exact m s hs u hu t ht e'' e'
    · exact m u hu s hs t ht e'' e
    · exact m t ht s hs u hu e e''
    · exact m t ht u hu s hs e' e''
    · exact m u hu t ht s hs e' e
    · exact m u hu t ht s hs e' e
  calc K.card ≤ (K.image fun t => (P t).n₀).card * c := by
        rw [mul_comm]
        refine Finset.card_le_mul_card_image K c fun a ha => ?_
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha
        refine (Finset.card_le_card fun t ht => ?_).trans (H.few s)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ⟨((mem t).1 ht.1).1.trans ((mem s).1 hs).1.symm, ht.2⟩
    _ ≤ 2 * c := Nat.mul_le_mul_right _ im

open Classical in
/-- `k_t`: "the number of events that concern the term plus the number of the patches of `F^{f-1}` that contain some but not all pairs of `N × Ξ`". -/
noncomputable def charge {k : ℕ} (m : ℕ) (con : Fin k → τ → Prop) (A : ℕ → ℤ → ℤ → Prop) (P : τ → Placed) (lo hi : τ → ℤ) (t : τ) : ℕ :=
  (Finset.univ.filter fun e => con e t).card + ((Finset.range m).filter fun j => Part (A j) ⟨lo t, hi t, (P t).X₀, (P t).X₁⟩).card

open Classical in
/-- **lem:charge (Charging), the sum.**  "The sum of `k_t` over all terms whose ends are asked is `≲ k`."  `k` events, of which each concerns at most `e` terms; `m` patches (`m ≤ 3k`); `bs` the ordered list of boxes. -/
theorem lem_charge {P : τ → Placed} {D c e k m : ℕ} (H : Tree P D c) {bs : List Box} (o : Ordered bs) (ne : ∀ b ∈ bs, b.r₁ ≤ b.r₂ ∧ b.c₁ ≤ b.c₂) {lo hi : τ → ℤ} {A : ℕ → ℤ → ℤ → Prop} (hA : ∀ j < m, Boxed (A j))
    {con : Fin k → τ → Prop} (hcon : ∀ v, (Finset.univ.filter fun t => con v t).card ≤ e) :
    ∑ t ∈ Finset.univ.filter (fun t => NameHull bs (P t).toTerm (lo t) (hi t)), charge m con A P lo hi t ≤ e * k + 2 * c * D * m := by
  unfold charge
  rw [Finset.sum_add_distrib]
  gcongr ?_ + ?_
  · calc _ ≤ ∑ t, (Finset.univ.filter fun v => con v t).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ∑ v, (Finset.univ.filter fun t => con v t).card := by simp only [Finset.card_filter]; exact Finset.sum_comm
      _ ≤ ∑ _v : Fin k, e := Finset.sum_le_sum fun v _ => hcon v
      _ = e * k := by simp [mul_comm]
  · calc _ = ∑ j ∈ Finset.range m, ((Finset.univ.filter fun t => NameHull bs (P t).toTerm (lo t) (hi t)).filter fun t => Part (A j) ⟨lo t, hi t, (P t).X₀, (P t).X₁⟩).card := by
          simp only [Finset.card_filter]; exact Finset.sum_comm
      _ ≤ ∑ _j ∈ Finset.range m, 2 * c * D := Finset.sum_le_sum fun j hj => by
          refine (Finset.card_le_card (t := (Finset.range D).biUnion fun δ => Finset.univ.filter fun t => (P t).d = δ ∧ NameHull bs (P t).toTerm (lo t) (hi t) ∧ Part (A j) ⟨lo t, hi t, (P t).X₀, (P t).X₁⟩) fun t ht => ?_).trans
            ((Finset.card_biUnion_le_card_mul _ _ (2 * c) fun δ _ => charge_depth H o ne (hA j (Finset.mem_range.1 hj)) δ).trans (by rw [Finset.card_range, mul_comm]))
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range] at ht ⊢
          exact ⟨_, H.depth t, rfl, ht.1, ht.2⟩
      _ = 2 * c * D * m := by simp [mul_comm]

/-- The other reading of "ends in `Z`" is wrong: the box of the names `1, 2` and all ends `0 … 2q-1`, the patch of all pairs with the name `1`, and the `q` leaves `[2ν, 2ν+1]` of one depth.  The patch contains some but not all pairs of `[1,2] × Ξ` for each of them. -/
theorem charge_meets (q : ℕ) : Boxed (fun i _ => i = 1) ∧ ∀ ν : ℤ, 0 ≤ ν → ν < q → (∃ z, (0 ≤ z ∧ z ≤ 2 * (q : ℤ) - 1) ∧ 2 * ν ≤ z ∧ z ≤ 2 * ν + 1) ∧ Part (fun i _ => i = 1) ⟨1, 2, 2 * ν, 2 * ν + 1⟩ :=
  ⟨fun s t _ _ z _ h1 h2 h3 h4 _ _ => by omega, fun ν h1 h2 => ⟨⟨2 * ν, by omega, by omega⟩, ⟨1, 2 * ν, ⟨by simp, by simp⟩, rfl⟩, ⟨2, 2 * ν, ⟨by simp, by simp⟩, by simp⟩⟩⟩

/-- If the list has a box with all ends in the term, there is a smallest interval of names. -/
theorem exists_nameHull {bs : List Box} {t : Term} (h : ∃ c ∈ bs, Asks t c) : ∃ a b, NameHull bs t a b := by
  classical
  obtain ⟨c, hc, ac⟩ := h
  have ne : (bs.toFinset.filter fun c => Asks t c).Nonempty := ⟨c, by simp [hc, ac]⟩
  obtain ⟨x, hx, hx'⟩ := Finset.exists_min_image _ Box.r₁ ne
  obtain ⟨y, hy, hy'⟩ := Finset.exists_max_image _ Box.r₂ ne
  simp only [Finset.mem_filter, List.mem_toFinset] at hx hy hx' hy'
  exact ⟨x.r₁, y.r₂, ⟨x, hx.1, hx.2, rfl⟩, ⟨y, hy.1, hy.2, rfl⟩, fun d hd ad => ⟨hx' d ⟨hd, ad⟩, hy' d ⟨hd, ad⟩⟩⟩

end RangeLIS.Short.Pass
