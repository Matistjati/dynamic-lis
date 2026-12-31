import RangeLIS.PaperText.HLeaf

/-!
# The leaves of the text keep their contract (a section of an earlier version of the text, paragraph *Leaves*)

**`leafT_good`**: from the contract `PieceGood O V P` of any small piece `O` (`lem:piece`) the program `leafT O` has the contract `TermGood … .leaf`: every query is right and takes `Õ(S)` steps, an event in the leaf takes `Õ(S)` steps on average, the start `Õ(m+S)`
(the contract allows `Õ(m+RH)`).  `leafT_prices` has the single prices: `Õ(S)` for an event, `Õ(S²)` for the one that builds the piece again, which comes after `S` events; the points come from the search tree in `Õ(S²)` steps.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below
open scoped RangeLIS.BelowHalf.Scale
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame WaveLIS
open RangeLIS.BelowHalf.Route (Shelf)
open RangeLIS.BelowHalf.Piece (Spot PieceOps PieceInv PieceGood Turns Setup)
open RangeLIS.BelowHalf.Scale (side)
open DynLIS.CubeOuter (Price lg)

variable {a c : ℕ} {ι γ τ ν : Type} {O : PieceOps ι γ τ ν} {V : PieceInv ι γ τ ν} {P : Price}

/-- What was given to the piece at its birth, at the date `r`. -/
def leafSetT (C : Ctx a c) (en : Entry) (r : ℕ) : Setup := ⟨leafSpot C.env en.term, C.own en r, noInk (leafSpot C.env en.term), 0⟩

theorem leafSetT_good {C : Ctx a c} {s : ℕ} {en : Entry} (h : Born C s en) (hk : en.term.kind = .leaf) (r : ℕ) : (leafSetT C en r).Good := leafSetup_good h hk r

/-- **The state is right at the date `t`**; the piece was built at the date `r`. -/
structure LeafAtT (V : PieceInv ι γ τ ν) (C : Ctx a c) (s t : ℕ) (en : Entry) (x : LeafStT ι γ) (r : ℕ) : Prop where
  born : Born C s en ∧ en.term.kind = .leaf
  spot : x.q = leafSpot C.env en.term
  since : s ≤ r ∧ r ≤ t
  few : (C.own en r).length ≤ 2 * T⟮side C.n⟯ ^ 2
  calm : (C.calls en r t).length ≤ x.age
  young : x.age < T⟮side C.n⟯
  tree : ∃ k ≤ (C.own en s).length + (t - s), x.pts.Is (leafSpot C.env en.term).n 0 ((C.env.X : ℕ) : ℤ) (C.own en t) k
  geo : V.geo (leafSetT C en r) x.s x.g (C.own en t) x.age

def LeafInvT (V : PieceInv ι γ τ ν) (C : Ctx a c) (s t : ℕ) (en : Entry) (x : LeafStT ι γ) (k : Clocks) : Prop := k = ⟨x.age, 0⟩ ∧ ∃ r, LeafAtT V C s t en x r

/-! ### The slab of a leaf -/

theorem leaf_T (C : Ctx a c) (t : Term) : (leafSpot C.env t).T = T⟮side C.n⟯ := by rw [leafSpot_eq]; rfl

theorem leaf_x₀ (C : Ctx a c) (t : Term) : (leafSpot C.env t).x₀ = 0 := rfl

theorem leaf_x₁ (C : Ctx a c) (t : Term) : (leafSpot C.env t).x₁ = ((C.env.X : ℕ) : ℤ) := rfl

theorem leaf_wide (C : Ctx a c) (t : Term) : ((C.env.X : ℕ) : ℤ) - 0 ≤ (leafSpot C.env t).n := by
  rw [leafSpot_eq]
  change ((C.env.X : ℕ) : ℤ) - 0 ≤ ((C.env.X + 2 * C.env.n + T⟮C.env.R⟯ : ℕ) : ℤ)
  push_cast
  have : (0 : ℤ) ≤ (C.env.R : ℤ) ^ 4 := by positivity
  omega

theorem leaf_in (C : Ctx a c) (en : Entry) (t : ℕ) : ∀ z ∈ C.own en t, 0 < z.1 ∧ z.1 ≤ ((C.env.X : ℕ) : ℤ) := fun z hz => ((own_holds (en := en) (C := C) t).inside z hz).1

/-- "It gets one small piece without inputs", at the date `t`. -/
theorem leaf_piece (hG : PieceGood O V P) {C : Ctx a c} {s : ℕ} {en : Entry} (h : Born C s en) (hk : en.term.kind = .leaf) (t : ℕ) :
    let r := O.build (leafSpot C.env en.term) (noInk (leafSpot C.env en.term)) (C.own en t)
    V.geo (leafSetT C en t) r.val.1 r.val.2 (C.own en t) 0 ∧ r.cost ≤ (leafSpot C.env en.term).unit P 0 * ((C.own en t).length + T⟮side C.n⟯) := by
  obtain ⟨⟨h1, h3⟩, -⟩ := hG (leafSetT C en t) (leafSetT_good h hk t)
  change (O.build (leafSpot C.env en.term) (noInk (leafSpot C.env en.term)) (C.own en t)).cost ≤ (leafSpot C.env en.term).unit P 0 * ((C.own en t).length + (leafSpot C.env en.term).T) at h3
  rw [leaf_T] at h3
  exact ⟨h1, h3⟩

/-! ### Prices -/

variable {R u v m m' k L K : ℕ}

theorem leafT_new_price (hR : 2 ≤ R) (hk : 1 ≤ k) (hL : L ≤ 8 * k) (h : 4 * u + 300 * k ≤ v) : 1 + (u * (m + T⟮R⟯) + (L + 3) * (m + 1)) ≤ v * (m + R * W⟮R⟯) := by
  have h1 : T⟮R⟯ ≤ R * W⟮R⟯ := (Scale.below_capture hR).1
  have h2 : 1 ≤ R * W⟮R⟯ := Nat.one_le_iff_ne_zero.2 (by positivity)
  set M := m + R * W⟮R⟯
  have a1 : u * (m + T⟮R⟯) ≤ u * M := Nat.mul_le_mul_left _ (by omega)
  have a2 : (L + 3) * (m + 1) ≤ 11 * k * M := Nat.mul_le_mul (by omega) (by omega)
  have a3 : M ≤ k * M := Nat.le_mul_of_pos_left _ hk
  calc _ ≤ 2 * (k * M) + u * M + 11 * k * M := by omega
    _ = (u + 13 * k) * M := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem leafT_event_price (hR : 2 ≤ R) (hk : 1 ≤ k) (hL : L ≤ 8 * k) (h : 4 * u + 300 * k ≤ v) (hm : m ≤ 2 * T⟮R⟯ ^ 2) :
    1 + (L + 2 + u * (T⟮R⟯ + m / T⟮R⟯)) ≤ v * T⟮R⟯ ∧ 1 + u * (m / T⟮R⟯ + 1) ≤ v * T⟮R⟯ := by
  have h1 := leaf_div_small hR hm
  have h2 : 1 ≤ T⟮R⟯ := Nat.one_le_iff_ne_zero.2 (by positivity)
  set T := T⟮R⟯
  have k1 : u * (T + m / T) ≤ u * (3 * T) := Nat.mul_le_mul_left u (by omega)
  have k2 : u * (m / T + 1) ≤ u * (3 * T) := Nat.mul_le_mul_left u (by omega)
  have a3 : k ≤ k * T := Nat.le_mul_of_pos_right _ h2
  have e : u * (3 * T) + 11 * (k * T) ≤ v * T := by
    calc _ = (3 * u + 11 * k) * T := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  constructor <;> omega

/-- The event after which the piece is built again: `K` writings are in the tree, `m'` points are present. -/
theorem leafT_again_price (hR : 2 ≤ R) (hk : 1 ≤ k) (hL : L ≤ 8 * k) (h : 4 * u + 300 * k ≤ v) (hK : K ≤ 3 * T⟮R⟯ ^ 2) (hm' : m' ≤ 2 * T⟮R⟯ ^ 2) :
    1 + (L + 2 + ((2 * L + 2) * K + 1 + u * (m' + T⟮R⟯))) ≤ v * (T⟮R⟯ + 1 * T⟮R⟯ ^ 2 + 0 * (R * W⟮R⟯)) := by
  have h2 : 1 ≤ T⟮R⟯ := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h3 : T⟮R⟯ ≤ T⟮R⟯ ^ 2 := Nat.le_self_pow (by norm_num) _
  set T := T⟮R⟯
  have a1 : (2 * L + 2) * K ≤ 18 * k * (3 * T ^ 2) := Nat.mul_le_mul (by omega) hK
  have a2 : u * (m' + T) ≤ u * (3 * T ^ 2) := Nat.mul_le_mul_left _ (by omega)
  have a3 : k ≤ k * T ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
  calc _ ≤ 13 * (k * T ^ 2) + 18 * k * (3 * T ^ 2) + u * (3 * T ^ 2) := by omega
    _ = (3 * u + 67 * k) * T ^ 2 := by ring
    _ ≤ v * T ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-! ### The contract -/

/-- **The prices of the leaves**: an event `Õ(S)`; the one after which the piece is built again, one of `S`, `Õ(S²)`. -/
theorem leafT_prices (hG : PieceGood O V P) : TermPrices (a := a) (c := c) (leafT O) (LeafInvT V) .leaf (leafK a c P) (leafE P) where
  build C s en hs hb hk := by
    obtain ⟨-, h2, h3⟩ := hb.leaf hk
    obtain ⟨i1, i2⟩ := leaf_piece hG hb hk s
    obtain ⟨f1, f2⟩ := Shelf.fill_spec (n := (leafSpot C.env en.term).n) (x₀ := 0) (x₁ := ((C.env.X : ℕ) : ℤ)) (Int.natCast_nonneg _) (leaf_wide C en.term) (own_sorted C en s) (leaf_in C en s)
    have p : 0 < T⟮side C.n⟯ := by have := Scale.two_le_side C.n; positivity
    simp only [leafT, leafStartT, h2, val_bind, val_pure, cost_bind, cost_tick, cost_pure, leaf_x₀, leaf_x₁, Nat.add_zero]
    refine ⟨⟨rfl, s, ⟨⟨hb, hk⟩, rfl, ⟨le_rfl, le_rfl⟩, h3.trans (by omega), (calls_zero C en s).le, p, ⟨_, by omega, f1⟩, i1⟩⟩, (Nat.add_le_add_left (Nat.add_le_add i2 f2) 1).trans ?_⟩
    exact leafT_new_price (Scale.two_le_side C.n) (by have := leaf_two_le_lg C.n; omega) (leaf_lg C en.term) (unit_leafK C en.term P)
  keep C s t en x w := by
    rintro ⟨rfl, r, hx⟩ hs _ ht see
    have e := own_off ht see
    exact ⟨rfl, r, { hx with
      since := ⟨hx.since.1, by have := hx.since.2; omega⟩
      calm := by rw [calls_off hx.since.2 ht see]; exact hx.calm
      tree := by obtain ⟨k, k1, k2⟩ := hx.tree; exact ⟨k, by omega, by rw [e]; exact k2⟩
      geo := by rw [e]; exact hx.geo }⟩
  edit C s t en x w := by
    rintro ⟨rfl, r, hx⟩ hs hE ht see
    obtain ⟨hb, hk⟩ := hx.born
    have R2 := Scale.two_le_side C.n
    have l1 : 1 ≤ PivotAlg.lg C.n := by have := leaf_two_le_lg C.n; omega
    have hl := leaf_lg C en.term
    have hu := unit_leafK C en.term P
    have tn := own_turns ht see
    have calm := (calls_next en hx.since.2 ht).trans (Nat.add_le_add_right hx.calm 1)
    obtain ⟨k, k1, sh⟩ := hx.tree
    have inn : 0 ≤ C.zs[t].head.1 ∧ C.zs[t].head.1 ≤ ((C.env.X : ℕ) : ℤ) := by
      have both : C.zs[t].head ∈ C.own en t ∨ C.zs[t].head ∈ C.own en (t + 1) := by
        unfold Turns at tn
        split_ifs at tn
        · exact .inr tn.1
        · exact .inl tn.1
      rcases both with h | h
      · have := leaf_in C en t _ h; omega
      · have := leaf_in C en (t + 1) _ h; omega
    obtain ⟨p1, p2⟩ := Shelf.put_spec (leaf_wide C en.term) sh tn (own_sorted C en t) (own_sorted C en (t + 1)) inn
    simp only [leafT, leafEventT, hx.spot, leaf_T]
    by_cases hage : x.age + 1 < T⟮side C.n⟯
    · obtain ⟨-, -, g3, -⟩ := (hG (leafSetT C en r) (leafSetT_good hb hk r)).2 x.s x.g _ x.age hx.geo
      obtain ⟨h1, -, h2⟩ := g3 C.zs[t].head C.zs[t].fill _ (by change x.age < (leafSpot C.env en.term).T; rw [leaf_T]; omega) tn (own_holds _)
      change (O.edit (leafSpot C.env en.term) x.s x.g C.zs[t].head C.zs[t].fill).cost ≤ (leafSpot C.env en.term).unit P 0 * ((leafSpot C.env en.term).T + (C.own en r).length / (leafSpot C.env en.term).T) at h2
      rw [leaf_T] at h2
      simp only [if_pos hage, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
      refine ⟨⟨x.age + 1, 0⟩, 0, 0, ⟨rfl, r, ⟨hx.born, rfl, ⟨hx.since.1, by have := hx.since.2; omega⟩, hx.few, calm, hage, ⟨k + 1, by omega, p1⟩, h1⟩⟩, ⟨by simp, by simp⟩, ?_⟩
      have := (leafT_event_price (m := (C.own en r).length) R2 l1 hl hu hx.few).1
      simp only [Nat.zero_mul, Nat.add_zero]
      refine le_trans ?_ this
      exact Nat.add_le_add_left (Nat.add_le_add p2 h2) 1
    · have a1 : x.age + 1 = T⟮side C.n⟯ := by have := hx.young; omega
      have small : (C.own en (t + 1)).length ≤ 2 * T⟮side C.n⟯ ^ 2 := by
        have h1 := own_slow (C := C) (en := en) (show s ≤ t + 1 by omega) (by omega)
        have := Scale.leaf_size R2 (hb.leaf hk).2.2 (show t + 1 - s ≤ E⟮side C.n⟯ by change _ ≤ E⟮side C.n⟯; omega)
        change _ ≤ 2 * T⟮side C.n⟯ ^ 2 at this
        omega
      obtain ⟨q1, q2⟩ := Shelf.list_spec (Int.natCast_nonneg _) p1 (own_sorted C en (t + 1)) (leaf_in C en (t + 1))
      obtain ⟨i1, i2⟩ := leaf_piece hG hb hk (t + 1)
      simp only [if_neg hage, val_bind, val_pure, cost_bind, cost_tick, cost_pure, q1, Nat.add_zero]
      refine ⟨⟨0, 0⟩, 1, 0, ⟨rfl, t + 1, ⟨hx.born, rfl, ⟨by omega, le_rfl⟩, small, (calls_zero C en _).le, by change 0 < T⟮side C.n⟯; omega, ⟨k + 1, by omega, p1⟩, i1⟩⟩, ⟨?_, by simp⟩, ?_⟩
      · change 0 + 1 * (T⟮side C.n⟯ / 2) ≤ x.age + 1
        omega
      · have few : k ≤ 2 * T⟮side C.n⟯ ^ 2 := by
          have := Scale.leaf_size R2 (hb.leaf hk).2.2 (show t - s ≤ E⟮side C.n⟯ by change _ ≤ E⟮side C.n⟯; omega)
          change _ ≤ 2 * T⟮side C.n⟯ ^ 2 at this
          omega
        have tt : 1 ≤ T⟮side C.n⟯ ^ 2 := Nat.one_le_iff_ne_zero.2 (by have := R2; positivity)
        refine le_trans ?_ (leafT_again_price (K := k + 1) (m' := (C.own en (t + 1)).length) R2 l1 hl hu (by omega) small)
        exact Nat.add_le_add_left (Nat.add_le_add p2 (Nat.add_le_add q2 i2)) 1
  ask C s t en x w := by
    rintro ⟨rfl, r, hx⟩ hs ht i j hij
    obtain ⟨hb, hk⟩ := hx.born
    obtain ⟨-, g2, -, -⟩ := (hG (leafSetT C en r) (leafSetT_good hb hk r)).2 x.s x.g _ x.age hx.geo
    have inside : en.term.l ≤ i ∧ i ≤ j ∧ j ≤ en.term.w := ⟨hij.1, hij.2.2.2.2, hij.2.2.2.1⟩
    obtain ⟨h1, h2⟩ := g2 (leaf_covered hb hk hx.since.2 ht (hx.calm.trans hx.young.le)) i j inside.1 inside.2.1 inside.2.2
    change (O.raw (leafSpot C.env en.term) x.s x.g i j).cost ≤ (leafSpot C.env en.term).unit P 0 * ((C.own en r).length / (leafSpot C.env en.term).T + 1) at h2
    rw [leaf_T] at h2
    simp only [leafT, leafAskT, val_bind, cost_bind, cost_tick, hx.spot]
    constructor
    · refine h1.trans ?_
      change strip _ 0 ((2 * C.f.length : ℕ) : ℤ) i j = _
      rw [← wide_eq]
      exact own_score t inside.1 inside.2.2
    · exact (Nat.add_le_add_left h2 1).trans (leafT_event_price (m := (C.own en r).length) (Scale.two_le_side C.n) (by have := leaf_two_le_lg C.n; omega) (leaf_lg C en.term) (unit_leafK C en.term P) hx.few).2

/-- The invariant with the account of the steps that are paid in advance, for `TermGood`. -/
def leafInvT (V : PieceInv ι γ τ ν) (P : Price) (C : Ctx a c) (s t : ℕ) (en : Entry) (x : LeafStT ι γ) (φ : ℕ) : Prop :=
  ∃ w, LeafInvT V C s t en x w ∧ φ = w.pot (unit (leafK a c P) (leafE P) C.n) (side C.n)

/-- **The leaves of the text**, with any small piece that has the contract of `lem:piece`. -/
theorem leafT_good (hG : PieceGood O V P) : TermGood (a := a) (c := c) (leafT O) (leafInvT V P) .leaf (4 * leafK a c P) (leafE P) := (leafT_prices hG).good

end RangeLIS.PaperText.Below
