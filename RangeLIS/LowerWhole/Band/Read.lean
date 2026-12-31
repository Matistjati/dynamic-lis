module

public import RangeLIS.LowerWhole.Band.Paid

/-!
# Whole-array lower bound, combinatorial core 19: one length for one bit of the product

`queryArray v`: the array of the variant without a marker, for the vector `v` and a row; it does
not depend on a line. `query_iff`: row `j` of the product is one if and only if the LIS of the
**whole array** is at least `target j`. `query_empty`: it is `target j − 1` if there is no hit in
the row. `query_isolated`: it is `target j` if all hits are in one stage.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole
open RangeLIS

theorem prefix_nil (a : ℤ) : prefixPay (fun _ => 0) a = 0 := by
  unfold prefixPay
  induction a.toNat with
  | zero => rfl
  | succ _ h => rw [prefixAux, h]; rfl

theorem prefix_only (t a : ℤ) (ht : 0 ≤ t) :
    prefixPay (fun z => if z = t then 1 else 0) a = if t < a then 1 else 0 := by
  suffices q : ∀ n : ℕ, prefixAux (fun z => if z = t then 1 else 0) n =
      if t < n then 1 else 0 by
    unfold prefixPay
    rw [q]
    split_ifs <;> omega
  intro n
  induction n with
  | zero => simp [prefixAux, not_lt.mpr ht]
  | succ n ih =>
    rw [prefixAux, ih]
    split_ifs <;> omega

namespace Block
variable (b : Block) (v : Vector) {j a z ℓ : ℤ}

theorem first_group : b.group 1 := by
  have := b.bp
  have := Int.mul_nonneg (by have := b.ap; omega : 0 ≤ b.A) (by have := b.cp; omega : 0 ≤ b.C)
  unfold group w
  omega

def paid (hj : b.row j) (hl : b.group ℓ) :=
  { b.data v hj hl with signed := true }

def queryArray (hj : b.row j) := (b.paid v hj b.first_group).paidArray

theorem query_lower (hj : b.row j) (hl : b.group ℓ) :
    b.target j-1 + (b.paid v hj hl).gain (b.A+1) ≤ (lis (b.queryArray v hj) : ℤ) := by
  have eq : (b.paid v hj hl).top+1 = b.target j := b.target_eq v hj hl
  have h : (b.paid v hj hl).top + (b.paid v hj hl).gain (b.A+1) ≤
      (lis (b.queryArray v hj) : ℤ) := (b.paid v hj hl).paid_lower rfl
  omega

theorem bill (hj : b.row j) (f : ℤ → ℤ) (nn : ∀ i, 0 ≤ f i)
    (hh : ∀ a r, b.real a r → b.M j a r → v a r → 1 ≤ f a) :
    (b.paid v hj b.first_group).Budget f := by
  refine ⟨nn, ?_⟩
  intro a z ha _ bad
  change ¬ b.get (b.M j) a z * (if a = 0 then 0 else b.get v a z) = 0 at bad
  have hn : a ≠ 0 := by omega
  by_cases r : b.real a (b.col a z)
  · apply hh _ _ r
    · by_contra x
      simp [get, hn, r, asInt, x] at bad
    · by_contra y
      simp [get, hn, r, asInt, y] at bad
  · simp [get, r] at bad

theorem query_upper (hj : b.row j) (f : ℤ → ℤ) (nn : ∀ i, 0 ≤ f i)
    (hh : ∀ a r, b.real a r → b.M j a r → v a r → 1 ≤ f a) :
    (lis (b.queryArray v hj) : ℤ) ≤ b.target j-1+prefixPay f (b.A+1) := by
  let d := b.paid v hj b.first_group
  have eq : d.top+1 = b.target j := b.target_eq v hj b.first_group
  have h : (lis (b.queryArray v hj) : ℤ) ≤ d.top+prefixPay f (b.A+1) :=
    d.paid_upper (b.bill v hj f nn hh)
  omega

theorem query_empty (hj : b.row j) (no : ¬b.product v j) :
    (lis (b.queryArray v hj) : ℤ) = b.target j-1 := by
  have h := b.query_upper v hj (fun _ => 0) (fun _ => le_rfl)
    (fun a r hr x y => False.elim (no ⟨a,r,hr,x,y⟩))
  rw [prefix_nil] at h
  let d := b.paid v hj b.first_group
  have h0 : 0 ≤ d.gain (b.A+1) :=
    prefix_mono d.credit_nonneg (le_refl 0) (by have := b.ap; omega)
  have hl : b.target j-1 + d.gain (b.A+1) ≤ (lis (b.queryArray v hj) : ℤ) :=
    b.query_lower v hj b.first_group
  omega

theorem query_hit (hj : b.row j) (yes : b.product v j) :
    b.target j ≤ (lis (b.queryArray v hj) : ℤ) := by
  obtain ⟨k,hk,h⟩ := (b.product_iff v hj).mp yes
  let d := b.paid v hj hk
  have bad : ¬d.clear := fun c =>
    (b.clear_eq v hj hk).mp c ((b.parity v hj hk).mpr h)
  have h1 : 1 ≤ d.gain (b.A+1) := d.gain_on rfl bad
  have hl : b.target j-1 + d.gain (b.A+1) ≤ (lis (b.queryArray v hj) : ℤ) :=
    b.query_lower v hj hk
  omega

/-- Boolean row product by a comparison with a known threshold. -/
theorem query_iff (hj : b.row j) :
    b.product v j ↔ b.target j ≤ (lis (b.queryArray v hj) : ℤ) := by
  refine ⟨b.query_hit v hj, ?_⟩
  intro h
  by_contra n
  have := b.query_empty v hj n
  omega

/-- An isolated vector hit suffices. More generally, all hits may be in one stage. -/
theorem query_isolated (hj : b.row j) (yes : b.product v j)
    (h : ∃ t, ∀ a r, b.real a r → b.M j a r → v a r → a = t) :
    (lis (b.queryArray v hj) : ℤ) = b.target j := by
  obtain ⟨t,only⟩ := h
  have ht : 0 ≤ t := by
    obtain ⟨a,r,hr,x,y⟩ := yes
    have := only a r hr x y
    have := hr.1
    omega
  have up := b.query_upper v hj (fun a => if a = t then 1 else 0)
    (by intro a; split <;> omega) (by
      intro a r hr x y
      rw [ite_eq_left (only a r hr x y)])
  rw [prefix_only _ _ ht] at up
  have := b.query_hit v hj yes
  split_ifs at up <;> omega

theorem query_size (hj : b.row j) :
    ((b.queryArray v hj).length : ℤ)+1 ≤ (b.paid v hj b.first_group).limit := by
  let d := b.paid v hj b.first_group
  exact le_trans d.paid_length.le d.len_array

end Block
end RangeLIS.Lower.Whole
