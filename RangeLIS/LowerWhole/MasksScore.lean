module

public import RangeLIS.LowerWhole.MasksScoreDefs

/-!
# The paid score for an arbitrary row

In one fixed line the first coordinate of a column determines the second. Thus the
credit in the lower bound counts hitting columns on that line. Charging every occupied
list just once gives the upper bound.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Masks

theorem prefix_add (f g : ℤ → ℤ) (m : ℤ) :
    prefixPay (fun i => f i + g i) m = prefixPay f m + prefixPay g m := by
  unfold prefixPay
  induction m.toNat with
  | zero => rfl
  | succ n ih => simp only [prefixAux, ih]; omega

def charge (S : Finset ℤ) (i : ℤ) : ℤ := if i ∈ S then 1 else 0

theorem prefix_card (S : Finset ℤ) (m : ℤ) (h : ∀ i ∈ S, 1 ≤ i ∧ i ≤ m) :
    prefixPay (charge S) (m + 1) = S.card := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show charge ∅ = fun _ => 0 by funext a; simp [charge], prefix_nil]
    simp
  | @insert i S hi ih =>
    obtain ⟨hl, hu⟩ := h i (mem_insert_self _ _)
    have he : charge (insert i S) = fun t => (if t = i then 1 else 0) + charge S t := by
      funext t
      by_cases ht : t = i
      · simp [ht, charge, hi]
      · simp [ht, charge]
    rw [he, prefix_add, prefix_only i _ (by omega), ite_eq_left (by omega),
      ih (fun t ht => h t (mem_insert_of_mem ht)), card_insert_of_notMem hi]
    omega

end Masks

namespace Block

open Masks

variable (b : Block) (v : Vector) {i r j ℓ : ℤ}

theorem mem_columns : (i, r) ∈ b.hits v j ↔ b.real i r ∧ b.M j i r ∧ v i r := by
  simp only [hits, mem_filter, mem_product, List.mem_toFinset, mem_ints, Bool.and_eq_true, real]
  tauto

theorem occupied (h : i ∈ (b.hits v j).image Prod.fst) : 1 ≤ i ∧ i ≤ b.A := by
  obtain ⟨⟨a, r⟩, ha, rfl⟩ := mem_image.mp h
  have hr := ((b.mem_columns v).mp ha).1
  exact ⟨hr.1, hr.2.1⟩

theorem paid_upper (hj : b.row j) :
    (lis (b.queryArray v hj) : ℤ) - (b.target j - 1) ≤ ((b.hits v j).image Prod.fst).card := by
  let S := (b.hits v j).image Prod.fst
  have hc : prefixPay (charge S) (b.A + 1) = S.card :=
    prefix_card _ _ fun _ h => b.occupied v h
  have he := b.query_upper v hj (charge S) (by intro i; unfold charge; split <;> omega)
    (fun a r hr hm hv => by
      have ha : a ∈ S := mem_image.mpr ⟨(a, r), (b.mem_columns v).mpr ⟨hr, hm, hv⟩, rfl⟩
      simp [charge, ha])
  rw [hc] at he
  exact sub_le_iff_le_add'.mpr he

theorem line_lists : i ∈ (b.hitsOn v j ℓ).image Prod.fst ↔
    b.real i (ℓ - i * j) ∧ b.M j i (ℓ - i * j) ∧ v i (ℓ - i * j) := by
  constructor
  · intro h
    obtain ⟨⟨a, r⟩, hr, rfl⟩ := mem_image.mp h
    obtain ⟨hc, he⟩ := mem_filter.mp hr
    change ℓ = r + a * j at he
    change b.real a (ℓ - a * j) ∧ b.M j a (ℓ - a * j) ∧ v a (ℓ - a * j)
    rw [show ℓ - a * j = r by omega]
    exact (b.mem_columns v).mp hc
  · intro h
    exact mem_image.mpr ⟨(i, ℓ - i * j), mem_filter.mpr
      ⟨(b.mem_columns v).mpr h, by change ℓ = ℓ - i * j + i * j; omega⟩, rfl⟩

theorem line_card :
    ((b.hitsOn v j ℓ).image Prod.fst).card = (b.hitsOn v j ℓ).card := by
  apply card_image_of_injOn
  rintro ⟨a, x⟩ ha ⟨c, y⟩ hc (e : a = c)
  subst c
  have hx : ℓ = x + a * j := (mem_filter.mp ha).2
  have hy : ℓ = y + a * j := (mem_filter.mp hc).2
  rw [show x = y by omega]

theorem credit_hits (hj : b.row j) (hl : b.group ℓ) :
    (b.paid v hj hl).credit = charge ((b.hitsOn v j ℓ).image Prod.fst) := by
  funext a
  simp only [charge, line_lists, Data.credit, paid, Data.bit, Data.line, Data.gap, data, get,
    col_on, ite_true]
  by_cases hr : b.real a (ℓ - a * j)
  · have hn : a ≠ 0 := by have := hr.1; omega
    cases b.M j a (ℓ - a * j) <;> cases v a (ℓ - a * j) <;> simp [hr, hn, asInt]
  · simp [hr]

theorem line_lower (hj : b.row j) (hl : b.group ℓ) :
    ((b.hitsOn v j ℓ).card : ℤ) ≤ (lis (b.queryArray v hj) : ℤ) - (b.target j - 1) := by
  have he := b.query_lower v hj hl
  rw [Data.gain, b.credit_hits v hj hl, prefix_card, b.line_card] at he
  · exact le_sub_iff_add_le'.mpr he
  · intro a ha
    have hr := ((b.line_lists v).mp ha).1
    exact ⟨hr.1, hr.2.1⟩

theorem most_lower (hj : b.row j) :
    (b.mostHits v j : ℤ) ≤ (lis (b.queryArray v hj) : ℤ) - (b.target j - 1) := by
  let d := (lis (b.queryArray v hj) : ℤ) - (b.target j - 1)
  have hd : 0 ≤ d := (Nat.cast_nonneg _).trans (b.line_lower v hj b.first_group)
  have h : b.mostHits v j ≤ d.toNat := by
    refine Finset.sup_le (fun ℓ hℓ => ?_)
    have hl : b.group ℓ := mem_ints.mp (List.mem_toFinset.mp hℓ)
    have he : ((b.hitsOn v j ℓ).card : ℤ) ≤ d := b.line_lower v hj hl
    omega
  exact (Nat.cast_le (α := ℤ)).mpr h |>.trans_eq (Int.toNat_of_nonneg hd)

theorem most_pos (hj : b.row j) (hs : 0 < (b.hits v j).card) : 1 ≤ b.mostHits v j := by
  obtain ⟨⟨a, r⟩, h⟩ := card_pos.mp hs
  obtain ⟨hr, hm, hv⟩ := (b.mem_columns v).mp h
  obtain ⟨ℓ, hl, hy⟩ := (b.product_iff v hj).mp ⟨a, r, hr, hm, hv⟩
  obtain ⟨c, y, hc, he, hx, hz⟩ := (b.parity v hj hl).mpr hy
  have h : 0 < (b.hitsOn v j ℓ).card := card_pos.mpr
    ⟨(c, y), mem_filter.mpr ⟨(b.mem_columns v).mpr ⟨hc, hx, hz⟩, he⟩⟩
  exact h.trans_le (Finset.le_sup (f := fun t => (b.hitsOn v j t).card)
    (List.mem_toFinset.mpr (mem_ints.mpr hl)))

theorem paid_score (hj : b.row j) : b.PaidScore v j hj := by
  refine ⟨?_, b.most_lower v hj, b.paid_upper v hj, card_image_le⟩
  split
  · exact b.most_pos v hj ‹_›
  · exact Nat.zero_le _

end Block
end RangeLIS.Lower.Whole
