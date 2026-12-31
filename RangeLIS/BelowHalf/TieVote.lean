module

public import RangeLIS.BelowHalf.MeetGain
public import Mathlib.Data.Fintype.Card

/-!
# The majority of the layer differences

A term has `d` sampled layers, one for each draw, with repetitions. A layer offers for a pair (row, terminal) values that are attained, so at
most the true entry; it may offer nothing. `Offer k z x w`: layer `k` offers `w` for the pair `(z, x)`; several marks give several offers. The
value of the layer at `x` is the best `b z + w` over the rows of the term.

**Certificate** (`Sure`): for every pair more than three quarters of the draws offer the true entry. It is asked in both states.

* `layer_exact`: a layer that offers the true entry of a winner has the value of the term.
* `most_right`: strictly more than half of the draws have the right value in **both** states, even if the winner is not the same.
* **`majority`**: so the term gains one at `x` exactly if strictly more than half of the draws gain one there. A draw without a value does not count.
* `layer_rows`: the rows of the offers that attain the value of the term are its winners.
* `two_stage`, **`layer_extremes`**: the value of a layer from two weighted maxima, rows to marks and marks to terminals, with both extreme rows.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Meet

variable {S : Shape} {M M' : Mat} {b V V' : ℤ → ℤ} {ι : Type*}

/-- An offer is at most the entry, and only for pairs that exist. -/
def Honest (S : Shape) (M : Mat) (Offer : ι → ℤ → ℤ → ℤ → Prop) : Prop := ∀ k z x w, Offer k z x w → S.Feas z x ∧ w ≤ M z x

/-- `v` is the value of the layer `k` at `x`. -/
def Best (b : ℤ → ℤ) (Offer : ι → ℤ → ℤ → ℤ → Prop) (k : ι) (x v : ℤ) : Prop := IsGreatest {v | ∃ z w, Offer k z x w ∧ v = b z + w} v

theorem Best.unique {Offer : ι → ℤ → ℤ → ℤ → Prop} {k : ι} {x v v' : ℤ} (h : Best b Offer k x v) (h' : Best b Offer k x v') : v = v' :=
  IsGreatest.unique h h'

/-- A layer that offers the true entry of a winner has the true value. -/
theorem layer_exact {Offer : ι → ℤ → ℤ → ℤ → Prop} (hV : Top S b M V) (ho : Honest S M Offer) {k : ι} {z x : ℤ} (hz : Wins S b M V z x)
    (h : Offer k z x (M z x)) : Best b Offer k x (V x) := by
  refine ⟨⟨z, _, h, hz.2.symm⟩, ?_⟩
  rintro _ ⟨w, v, hw, rfl⟩
  obtain ⟨f, l⟩ := ho k w x v hw
  linarith [hV.le w x f]

variable [Fintype ι]

open Classical in
/-- More than three quarters of the draws offer the true entry of every pair. -/
def Sure (S : Shape) (M : Mat) (Offer : ι → ℤ → ℤ → ℤ → Prop) : Prop :=
  ∀ z x, S.Feas z x → 3 * Fintype.card ι < 4 * (Finset.univ.filter fun k => Offer k z x (M z x)).card

open Classical in
/-- **Strictly more than half of the draws are right in both states.** -/
theorem most_right {Offer Offer' : ι → ℤ → ℤ → ℤ → Prop} (hV : Top S b M V) (hV' : Top S b M' V') (ho : Honest S M Offer)
    (ho' : Honest S M' Offer') (hc : Sure S M Offer) (hc' : Sure S M' Offer') {x : ℤ} (hx : S.Col x) :
    Fintype.card ι < 2 * (Finset.univ.filter fun k => Best b Offer k x (V x) ∧ Best b Offer' k x (V' x)).card := by
  obtain ⟨z, hz⟩ := hV.hit x hx
  obtain ⟨w, hw⟩ := hV'.hit x hx
  have h1 := hc z x hz.1
  have h2 := hc' w x hw.1
  have sub : (Finset.univ.filter fun k => Offer k z x (M z x)) ∩ (Finset.univ.filter fun k => Offer' k w x (M' w x)) ⊆
      Finset.univ.filter fun k => Best b Offer k x (V x) ∧ Best b Offer' k x (V' x) := fun k hk => by
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨layer_exact hV ho hz hk.1, layer_exact hV' ho' hw hk.2⟩
  have h3 := Finset.card_le_card sub
  have h4 := Finset.card_union_add_card_inter (Finset.univ.filter fun k => Offer k z x (M z x))
    (Finset.univ.filter fun k => Offer' k w x (M' w x))
  have h5 := Finset.card_le_univ ((Finset.univ.filter fun k => Offer k z x (M z x)) ∪ (Finset.univ.filter fun k => Offer' k w x (M' w x)))
  omega

open Classical in
/-- **The majority of the differences is the difference of the term.** -/
theorem majority {Offer Offer' : ι → ℤ → ℤ → ℤ → Prop} (hV : Top S b M V) (hV' : Top S b M' V') (ho : Honest S M Offer)
    (ho' : Honest S M' Offer') (hc : Sure S M Offer) (hc' : Sure S M' Offer') {x : ℤ} (hx : S.Col x) :
    V' x = V x + 1 ↔ Fintype.card ι < 2 * (Finset.univ.filter fun k => ∃ v, Best b Offer k x v ∧ Best b Offer' k x (v + 1)).card := by
  have most := most_right hV hV' ho ho' hc hc' hx
  constructor
  · intro e
    refine most.trans_le (Nat.mul_le_mul_left 2 (Finset.card_le_card fun k hk => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨V x, hk.1, e ▸ hk.2⟩
  · intro h
    -- two sets of more than half of the draws have a common draw
    have : ¬ Disjoint (Finset.univ.filter fun k => Best b Offer k x (V x) ∧ Best b Offer' k x (V' x))
        (Finset.univ.filter fun k => ∃ v, Best b Offer k x v ∧ Best b Offer' k x (v + 1)) := fun d => by
      have h1 := Finset.card_union_of_disjoint d
      have h2 := Finset.card_le_univ ((Finset.univ.filter fun k => Best b Offer k x (V x) ∧ Best b Offer' k x (V' x)) ∪
        (Finset.univ.filter fun k => ∃ v, Best b Offer k x v ∧ Best b Offer' k x (v + 1)))
      omega
    obtain ⟨k, h1, h2⟩ := Finset.not_disjoint_iff.1 this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨v, h3, h4⟩ := h2
    rw [h1.1.unique h3, h1.2.unique h4]

/-! ### The value of one layer from two weighted maxima -/

variable {T : Shape} {B : Mat} {b₁ U : ℤ → ℤ}

/-- A row and a mark that together attain the value of the layer at `x`: the first table is rows to marks (`S`, `M`, output `b₁`), the
second marks to terminals (`T`, `B`, with the weights `b₁`, output `U`). -/
def Pair (S : Shape) (b : ℤ → ℤ) (M : Mat) (T : Shape) (B : Mat) (U : ℤ → ℤ) (z p x : ℤ) : Prop :=
  S.Feas z p ∧ T.Feas p x ∧ b z + M z p + B p x = U x

theorem pair_iff (h₁ : Top S b M b₁) (h₂ : Top T b₁ B U) {z p x : ℤ} :
    Pair S b M T B U z p x ↔ Wins S b M b₁ z p ∧ Wins T b₁ B U p x := by
  constructor
  · rintro ⟨f, g, e⟩
    have h1 := h₁.le z p f
    have h2 := h₂.le p x g
    exact ⟨⟨f, by linarith⟩, g, by linarith⟩
  · rintro ⟨⟨f, e⟩, g, e'⟩
    exact ⟨f, g, by linarith⟩

/-- Two stages give the best offer of the layer: the value is attained, and no row with a mark gives more. -/
theorem two_stage (hS : S.Good) (h₁ : Top S b M b₁) (h₂ : Top T b₁ B U) (marks : ∀ p, T.Row p → S.Col p) {x : ℤ} (hx : T.Col x) :
    IsGreatest {v | ∃ z p, S.Feas z p ∧ T.Feas p x ∧ v = b z + M z p + B p x} (U x) := by
  constructor
  · obtain ⟨p, f, e⟩ := h₂.hit x hx
    obtain ⟨z, g, e'⟩ := h₁.hit p (marks p f.1)
    exact ⟨z, p, g, f, by linarith⟩
  · rintro _ ⟨z, p, g, f, rfl⟩
    linarith [h₁.le z p g, h₂.le p x f]

/-- **The least winning mark with its least winning row gives the least row of the layer**, and the same for the greatest. -/
theorem layer_extremes (hS : S.Good) (hM : Rising S M) (h₁ : Top S b M b₁) (h₂ : Top T b₁ B U) {x p p' z z' : ℤ}
    (hp : IsLeast {p | Wins T b₁ B U p x} p) (hz : IsLeast {z | Wins S b M b₁ z p} z)
    (hp' : IsGreatest {p | Wins T b₁ B U p x} p') (hz' : IsGreatest {z | Wins S b M b₁ z p'} z') :
    IsLeast {z | ∃ p, Pair S b M T B U z p x} z ∧ IsGreatest {z | ∃ p, Pair S b M T B U z p x} z' := by
  refine ⟨⟨⟨p, (pair_iff h₁ h₂).2 ⟨hz.1, hp.1⟩⟩, ?_⟩, ⟨p', (pair_iff h₁ h₂).2 ⟨hz'.1, hp'.1⟩⟩, ?_⟩
  · rintro w ⟨q, h⟩
    obtain ⟨h1, h2⟩ := (pair_iff h₁ h₂).1 h
    by_contra c
    exact c (hz.2 (wins_swap hS hM h₁ hz.1 h1 (not_le.1 c).le (hp.2 h2)).1)
  · rintro w ⟨q, h⟩
    obtain ⟨h1, h2⟩ := (pair_iff h₁ h₂).1 h
    by_contra c
    exact c (hz'.2 (wins_swap hS hM h₁ h1 hz'.1 (not_le.1 c).le (hp'.2 h2)).2)

end RangeLIS.BelowHalf.Meet
