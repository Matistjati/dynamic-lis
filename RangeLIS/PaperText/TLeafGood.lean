import RangeLIS.PaperText.TLeafSlab

/-!
# The leaves keep their contract, for `S` as a free number

**`leafQ_good`**: for any structures `K` with the contracts of `lem:general` (`Imported`) and any selector `O` with the contract of `lem:pick` (`LayerPick`), the program `leafQ K O` has the contract `TermGood … .leaf` of `QSpec.lean`:
build `Õ(m+S)`, an event in the leaf `Õ(S)` on average, a query `Õ(R⁴ + √(n/S))`.

"Use §3 on this slab and height range, rebuilding after every `S` local events.": an event holds `v S` steps for the next build (`age · v S` in the potential), and a build costs `Õ(m+S) = Õ(S²)` ("Initial and subsequent builds cost at most `Õ(S²)` each.").  Inside, the logs of the selectors have their own potential (`NestAt`), which is not needed any more after a build.
The points come from the search tree by slots: `Õ(S²)` steps, also when the leaf has many events of an epoch behind it (`E ≤ S²`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame
open WaveLIS (Point Sorted)
open RangeLIS.BelowHalf.Route (Shelf)
open RangeLIS.BelowHalf.Piece (Spot Setup Turns Keep Imported Covered)
open DynLIS.CubeOuter (Price lg)

variable {a c : ℕ} {σs σl τ : Type} {K : BelowHalf.Piece.Inner σs σl} {O : PickOps σl τ}

/-- **The state `y` is right at the date `t`**; the last build was at the date `r`. -/
structure LeafAtQ (V : Keep σs σl) (inv : RowInvQ σl τ) (K : BelowHalf.Piece.Inner σs σl) (PL R : Price) (C : Run a c) (s t : ℕ) (en : Entry) (y : LeafQ σs σl τ) (r φ : ℕ) : Prop where
  born : Born C s en ∧ en.term.kind = .leaf
  spot : y.q = spotQ C.par en.term
  since : s ≤ r ∧ r ≤ t
  few : (C.own en r).length ≤ 2 * C.S ^ 2
  calm : (C.calls en r t).length ≤ y.age
  young : y.age < C.S
  tree : ∃ k ≤ (C.own en s).length + (t - s), y.pts.Is (spotQ C.par en.term).n 0 ((C.par.X : ℕ) : ℤ) (C.own en t) k
  nest : NestAt K V inv PL R (leafSetQ C en r) y.x (C.own en t) y.age φ

/-- One unit of the leaf, with the price `P` of the inner partition. -/
def unitQ (a c : ℕ) (P : Price) (n : ℕ) : ℕ := unit (leafK a c P) (leafE P) n

/-- **The invariant**, with the steps that are paid in advance: those of the selectors, and `v S` for each event since the last build. -/
def LeafInvQ (V : Keep σs σl) (inv : RowInvQ σl τ) (K : BelowHalf.Piece.Inner σs σl) (PL R P : Price) (C : Run a c) (s t : ℕ) (en : Entry) (y : LeafQ σs σl τ) (φ : ℕ) : Prop :=
  ∃ r φ₁, LeafAtQ V inv K PL R C s t en y r φ₁ ∧ φ = φ₁ + y.age * (unitQ a c P C.n * C.S)

/-! ### Prices -/

variable {u v m m' k L N S : ℕ}

theorem leaf_new_price (hS : 1 ≤ S) (hk : 1 ≤ k) (hL : L ≤ 8 * k) (h : 4 * u + 300 * k ≤ v) : 1 + (u * (m + S) + (L + 3) * (m + 1)) ≤ v * (m + S) := by
  have a2 : (L + 3) * (m + 1) ≤ 11 * k * (m + S) := Nat.mul_le_mul (by omega) (by omega)
  have a3 : m + S ≤ k * (m + S) := Nat.le_mul_of_pos_left _ hk
  calc _ ≤ k * (m + S) + u * (m + S) + 11 * k * (m + S) := by omega
    _ = (u + 12 * k) * (m + S) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem leaf_event_price (hS : 1 ≤ S) (hk : 1 ≤ k) (hL : L ≤ 8 * k) (h : 4 * u + 300 * k ≤ v) : 1 + (L + 2) + u * S ≤ v * S := by
  have a3 : k ≤ k * S := Nat.le_mul_of_pos_right _ hS
  calc _ ≤ 11 * (k * S) + u * S := by omega
    _ = (u + 11 * k) * S := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- The event after which everything is built again: `N` writings are in the tree, `m'` points are present. -/
theorem leaf_again_price (hS : 1 ≤ S) (hk : 1 ≤ k) (hL : L ≤ 8 * k) (h : 4 * u + 300 * k ≤ v) (hN : N ≤ 3 * S ^ 2) (hm' : m' ≤ 2 * S ^ 2) :
    1 + (L + 2 + ((2 * L + 2) * N + 1 + u * (m' + S))) ≤ v * S ^ 2 := by
  have h3 : S ≤ S ^ 2 := Nat.le_self_pow (by norm_num) _
  have a1 : (2 * L + 2) * N ≤ 18 * k * (3 * S ^ 2) := Nat.mul_le_mul (by omega) hN
  have a2 : u * (m' + S) ≤ u * (3 * S ^ 2) := Nat.mul_le_mul_left _ (by omega)
  have a3 : k ≤ k * S ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
  calc _ ≤ 12 * (k * S ^ 2) + 18 * k * (3 * S ^ 2) + u * (3 * S ^ 2) := by omega
    _ = (3 * u + 66 * k) * S ^ 2 := by ring
    _ ≤ v * S ^ 2 := Nat.mul_le_mul_right _ (by omega)

theorem leaf_ask_price {G r : ℕ} (hk : 1 ≤ k) (h : 4 * u + 300 * k ≤ v) (hr : r ≤ G) (hG : 2 ≤ G) : 1 + u * (1 + 29 * (r + 1)) ≤ 20 * v * G := by
  calc _ ≤ 1 + u * (45 * G) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) 1
    _ ≤ G + u * (45 * G) := by omega
    _ = (45 * u + 1) * G := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-! ### The slab of all slots -/

theorem slab_wide (C : Run a c) (t : BelowHalf.Term) : ((C.par.X : ℕ) : ℤ) - 0 ≤ (spotQ C.par t).n := by
  rw [slab_eq]
  change ((2 * C.f.length : ℕ) : ℤ) - 0 ≤ ((2 * C.f.length + 2 * C.n + C.S : ℕ) : ℤ)
  push_cast; omega

theorem leaf_slots (C : Run a c) (en : Entry) (t : ℕ) : ∀ z ∈ C.own en t, 0 < z.1 ∧ z.1 ≤ ((C.par.X : ℕ) : ℤ) := fun z hz => ((leaf_holds C en t).inside z hz).1

/-- The slot of an event in the leaf. -/
theorem leaf_slot {C : Run a c} {en : Entry} {t : ℕ} (h : t < C.zs.length) (see : en.term.Sees C.zs[t].head.2) : 0 ≤ C.zs[t].head.1 ∧ C.zs[t].head.1 ≤ ((C.par.X : ℕ) : ℤ) := by
  have tn := own_turns (C := C.toCtx) h see
  have both : C.zs[t].head ∈ C.own en t ∨ C.zs[t].head ∈ C.own en (t + 1) := by
    unfold Turns at tn
    split_ifs at tn
    · exact .inr tn.1
    · exact .inl tn.1
  rcases both with h | h
  · have := leaf_slots C en t _ h; omega
  · have := leaf_slots C en (t + 1) _ h; omega

/-! ### The contract -/

/-- **The leaves**: build `Õ(m+S)`, an event `Õ(S)` on average, a query `Õ(R⁴ + √(n/S))`. -/
theorem leafQ_terms {V : Keep σs σl} {inv : RowInvQ σl τ} {PL PS R : Price} (H : Imported K V PL PS) (hO : LayerPick O inv R) :
    TermGood (a := a) (c := c) (leafQ K O) (LeafInvQ V inv K PL R (nestP PL PS R).1) .leaf (20 * leafK a c (nestP PL PS R).1) (leafE (nestP PL PS R).1) := by
  obtain ⟨P, hP⟩ := nestP PL PS R
  dsimp only
  have big : ∀ n, unit (20 * leafK a c P) (leafE P) n = 20 * unitQ a c P n := fun n => by unfold unitQ unit; ring
  have low : ∀ (C : Run a c) (t : BelowHalf.Term) {x : ℕ}, x ≤ P.unit (spotQ C.par t).n 0 → ∀ y, x * ((spotQ C.par t).ws.length + 1) ^ 2 * y ≤ (spotQ C.par t).unit P 0 * y := fun C t x hx y =>
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hx)
  have l1 : ∀ n, 1 ≤ lg n := fun n => DynLIS.CubeBlock.K3.one_le_lg n
  refine ⟨fun C s en hs hb hk => ?_, fun C s t en y φ => ?_, fun C s t en y φ => ?_, fun C s t en y φ => ?_⟩
  · -- build
    obtain ⟨-, h2, h3⟩ := leaf_born hb hk
    have S1 : 1 ≤ C.S := by have := C.sized.S_two; omega
    obtain ⟨i1, i2⟩ := nest_new H hO (leafSetQ_good hb hk s)
    have i2 := i2.trans (low C en.term (hP _).1 _)
    obtain ⟨f1, f2⟩ := Shelf.fill_spec (n := (spotQ C.par en.term).n) (x₀ := 0) (x₁ := ((C.par.X : ℕ) : ℤ)) (Int.natCast_nonneg _) (slab_wide C en.term) (own_sorted C.toCtx en s) (leaf_slots C en s)
    simp only [leafQ, leafStartQ, h2, val_bind, val_pure, cost_bind, cost_tick, cost_pure, Nat.add_zero]
    refine ⟨⟨s, 0, ⟨⟨hb, hk⟩, rfl, ⟨le_rfl, le_rfl⟩, by omega, (calls_zero C.toCtx en s).le, S1, ⟨_, by omega, f1⟩, i1⟩, by simp⟩, ?_⟩
    rw [hk, big]
    refine (Nat.add_le_add_left (Nat.add_le_add i2 f2) 1).trans ((leaf_new_price S1 (l1 C.n) (slab_lg C en.term) (leaf_price C en.term P)).trans ?_)
    exact Nat.mul_le_mul_right _ (by unfold unitQ; omega)
  · -- an event elsewhere
    rintro ⟨r, φ₁, hx, rfl⟩ hs _ ht see
    have e := own_off (C := C.toCtx) ht see
    exact ⟨r, φ₁, { hx with
      since := ⟨hx.since.1, by have := hx.since.2; omega⟩
      calm := by rw [calls_off (C := C.toCtx) hx.since.2 ht see]; exact hx.calm
      tree := by obtain ⟨k, k1, k2⟩ := hx.tree; exact ⟨k, by omega, by rw [e]; exact k2⟩
      nest := by rw [e]; exact hx.nest }, rfl⟩
  · -- an event in the leaf
    rintro ⟨r, φ₁, hx, rfl⟩ hs hE ht see
    obtain ⟨hb, hk⟩ := hx.born
    have S1 : 1 ≤ C.S := by have := C.sized.S_two; omega
    have hl := slab_lg C en.term
    have hu : 4 * (spotQ C.par en.term).unit P 0 + 300 * lg C.n ≤ unitQ a c P C.n := leaf_price C en.term P
    have tn := own_turns (C := C.toCtx) ht see
    have calm := (calls_next (C := C.toCtx) en hx.since.2 ht).trans (Nat.add_le_add_right hx.calm 1)
    obtain ⟨k, k1, sh⟩ := hx.tree
    obtain ⟨p1, p2⟩ := Shelf.put_spec (slab_wide C en.term) sh tn (own_sorted C.toCtx en t) (own_sorted C.toCtx en (t + 1)) (leaf_slot ht see)
    have hq : (spotQ C.par en.term).T = C.S := rfl
    rw [big]
    generalize hv : unitQ a c P C.n = v at hu ⊢
    simp only [leafQ, leafEventQ, hx.spot, hq]
    by_cases hage : y.age + 1 < C.S
    · obtain ⟨φ', h1, h2⟩ := nest_edit H hO (leafSetQ_good hb hk r) hx.few hx.nest (by change y.age < C.S; omega) tn (leaf_holds C en (t + 1))
      have h2 := h2.trans (Nat.add_le_add_left (low C en.term (hP _).2.1 _) _)
      simp only [if_pos hage, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
      refine ⟨φ' + (y.age + 1) * (v * C.S), ⟨r, φ', ⟨hx.born, rfl, ⟨hx.since.1, by have := hx.since.2; omega⟩, hx.few, calm, hage, ⟨k + 1, by omega, p1⟩, h1⟩, by rw [hv]⟩, ?_⟩
      have := leaf_event_price (u := (spotQ C.par en.term).unit P 0) S1 (l1 C.n) hl hu
      have h2 : (nestEdit K O (spotQ C.par en.term) y.x C.zs[t].head C.zs[t].fill).cost + φ' ≤ φ₁ + (spotQ C.par en.term).unit P 0 * C.S := h2
      have e1 : (y.age + 1) * (v * C.S) = y.age * (v * C.S) + v * C.S := by ring
      have e2 : 20 * v * C.S = 20 * (v * C.S) := by ring
      omega
    · have a1 : y.age + 1 = C.S := by have := hx.young; omega
      obtain ⟨b1, b2⟩ := leaf_few hb hk (show s ≤ t + 1 by omega) (show t + 1 ≤ C.zs.length by omega) (by omega)
      obtain ⟨q1, q2⟩ := Shelf.list_spec (Int.natCast_nonneg _) p1 (own_sorted C.toCtx en (t + 1)) (leaf_slots C en (t + 1))
      obtain ⟨i1, i2⟩ := nest_new H hO (leafSetQ_good hb hk (t + 1))
      have i2 := i2.trans (low C en.term (hP _).1 _)
      simp only [if_neg hage, val_bind, val_pure, cost_bind, cost_tick, cost_pure, q1, Nat.add_zero]
      refine ⟨0, ⟨t + 1, 0, ⟨hx.born, rfl, ⟨by omega, le_rfl⟩, b2, (calls_zero C.toCtx en _).le, by change 0 < C.S; omega, ⟨k + 1, by omega, p1⟩, i1⟩, by simp⟩, ?_⟩
      have sq : C.S ≤ C.S ^ 2 := Nat.le_self_pow (by norm_num) _
      have := leaf_again_price (N := k + 1) (m' := (C.own en (t + 1)).length) S1 (l1 C.n) hl hu (by omega) b2
      have e1 : v * C.S ^ 2 = y.age * (v * C.S) + v * C.S := by rw [pow_two, ← a1]; ring
      have e2 : 20 * v * C.S = 20 * (v * C.S) := by ring
      refine (Nat.add_le_add_left (Nat.add_le_add p2 (Nat.add_le_add q2 i2)) 1).trans (this.trans ?_)
      omega
  · -- a query
    rintro ⟨r, φ₁, hx, rfl⟩ hs ht i j hij
    obtain ⟨hb, hk⟩ := hx.born
    have S1 : 1 ≤ C.S := by have := C.sized.S_two; omega
    obtain ⟨g1, g2⟩ := nest_ask H hO (leafSetQ_good hb hk r) hx.nest (leaf_cert hb hk hx.since.2 ht (hx.calm.trans hx.young.le)) hij.1 hij.2.2.2.2 hij.2.2.2.1 (μ := 29 * (Nat.sqrt (C.n / C.S) + 1)) fun y hy =>
      leaf_reach S1 (le_trans hy (Nat.mul_le_mul_left _ (own_le C.toCtx en r)))
    have g2 := g2.trans (low C en.term (hP _).2.2 _)
    simp only [leafQ, leafAskQ, val_bind, cost_bind, cost_tick, hx.spot]
    constructor
    · refine Eq.trans g1 ?_
      change strip _ 0 ((C.par.X : ℕ) : ℤ) i j = _
      rw [par_X]
      exact own_score (C := C.toCtx) t hij.1 hij.2.2.2.1
    · rw [big]
      exact (Nat.add_le_add_left g2 1).trans (leaf_ask_price (l1 C.n) (leaf_price C en.term P) C.sized.root C.sized.A_two)

/-- **The leaf part of the theorem**, for any structures of `lem:general` and any selector. -/
theorem leafQ_good {PL PS R : Price} (H : ∃ V, Imported K V PL PS) (hO : ∃ inv, LayerPick O inv R) (a c : ℕ) :
    ∃ (Inv : Run a c → ℕ → ℕ → Entry → (leafQ K O).State → ℕ → Prop) (K' e : ℕ), TermGood (leafQ K O) Inv .leaf K' e := by
  obtain ⟨V, H⟩ := H
  obtain ⟨inv, hO⟩ := hO
  exact ⟨_, _, _, leafQ_terms H hO⟩

end RangeLIS.PaperText.Below.Trade
