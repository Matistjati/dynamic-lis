module

public import RangeLIS.BelowHalf.LeafTermFacts
public import RangeLIS.BelowHalf.LeafTermMerge
public import RangeLIS.BelowHalf.LeafTermPrice

/-!
# Range LIS with both operations below `√n`: the leaves of the outer partition satisfy the contract `TermGood`

**`leafGood`**: from the contract `Piece.GeoGood K V P` of the geometry of a small piece, for any indices `K` and any invariant `V`, the programs of the leaves (`leafBuild K`, `leafEdit K`, `leafAsk K`) satisfy
`TermGood … .leaf (4 * leafK a c P) (leafE P)`: exact answers at every date, `Õ(T)` steps for a query and on average for an own phase, `Õ(m + R W)` to build (`install_spec` has `m + T`). **`GeoGood` is the only hypothesis.**

`leafPrices` is the same with the prices: `T` for an own phase, and `T ^ 2` for the one that installs the piece again, which comes after `T` own phases.
`TermGood.mono`: a larger constant and a larger power of the logarithm, since `Parts` wants the same two numbers for all kinds.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open scoped Scale
open Steps WaveLIS
open DynLIS.CubeOuter (Price)
open PivotAlg (lg)
open Piece (Spot Setup Inst Geo GeoGood Laidout Turns)
open Scale (side)

variable {a c : ℕ} {σs σl : Type} {K : Piece.Inner σs σl} {V : Setup → Inst σs σl → Geo σs σl → List Point → ℕ → Prop} {P : Price}

/-! ### The installation -/

/-- The setup of the piece of a leaf that is installed at the date `r`. An abbreviation, no definition: it is no program. -/
local notation "leafSetup[" C ", " en ", " r "]" => Piece.Setup.mk (leafSpot (Ctx.env C) (Entry.term en)) (Ctx.own C en r) (noInk (leafSpot (Ctx.env C) (Entry.term en))) 0

theorem leafSetup_good {C : Ctx a c} {s : ℕ} {en : Entry} (h : Born C s en) (hk : en.term.kind = .leaf) (r : ℕ) : leafSetup[C, en, r].Good where
  spot := leafSpot_good h hk
  holds := own_holds r
  inputs := by
    have := (leafSpot_good h hk).heights
    exact ⟨fun _ _ _ => ⟨le_rfl, this.2.1⟩, fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ _ => le_rfl, fun _ _ _ _ _ _ _ _ _ _ => le_rfl⟩
  reads := ⟨fun _ _ _ _ _ _ => ⟨rfl, le_rfl⟩, fun _ _ _ => ⟨rfl, le_rfl⟩⟩

/-- **An installation at the date `t`** is right, with age 0. -/
theorem install_spec (hG : GeoGood K V P) {C : Ctx a c} {s t : ℕ} {en : Entry} (h : Born C s en) (hk : en.term.kind = .leaf) (hs : s ≤ t)
    (hm : (C.own en t).length ≤ 2 * T⟮side C.n⟯ ^ 2) :
    let r := install K (leafSpot C.env en.term) (C.own en t)
    LeafAt K V P C s t en r.val t ∧ r.val.age = 0 ∧ r.cost ≤ 1 + (leafSpot C.env en.term).unit P 0 * ((C.own en t).length + T⟮side C.n⟯) := by
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := hG leafSetup[C, en, t] (leafSetup_good h hk t)
  have T0 : (leafSpot C.env en.term).T = T⟮side C.n⟯ := by rw [leafSpot_eq]; rfl
  change _ ≤ (leafSpot C.env en.term).unit P 0 * ((C.own en t).length + (leafSpot C.env en.term).T) at h3
  rw [T0] at h3
  have p : 0 < T⟮side C.n⟯ := by have := Scale.two_le_side C.n; positivity
  simp only [install, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
  refine ⟨?_, trivial, by rw [Nat.add_zero]; exact Nat.add_le_add_left h3 1⟩
  exact ⟨⟨h, hk⟩, rfl, ⟨hs, le_rfl⟩, rfl, hm, (calls_zero C en t).le, p, .of_eq (List.append_nil _), rfl, h1, h2⟩

/-! ### An own phase -/

/-- The log after an own phase. -/
theorem leaf_log_step {X X' base ins outs : List Point} {z : Point} {up : Bool} (h : (X ++ outs).Perm (ins ++ base)) (t : Turns up z X X') :
    (X' ++ if up then outs else z :: outs).Perm ((if up then z :: ins else ins) ++ base) := by
  unfold Turns at t
  cases up with
  | true =>
    simp only [if_true] at t ⊢
    have := List.perm_cons_erase t.1
    rw [← t.2] at this
    exact (this.append_right outs).trans (h.cons z)
  | false =>
    simp only [Bool.false_eq_true, if_false] at t ⊢
    have := List.perm_cons_erase t.1
    rw [← t.2] at this
    exact List.perm_middle.trans ((this.symm.append_right outs).trans h)

theorem leaf_log_size {ins outs : List Point} {z : Point} (up : Bool) :
    (if up then z :: ins else ins).length + (if up then outs else z :: outs).length = ins.length + outs.length + 1 := by
  cases up <;> simp <;> omega

/-! ### The prices, and the contract -/

/-- **For a leaf.** -/
theorem leafPrices (hG : GeoGood K V P) : TermPrices (a := a) (c := c) ⟨LeafSt σs σl, leafBuild K, leafEdit K, leafAsk K⟩ (LeafInv K V P) .leaf (leafK a c P) (leafE P) where
  build C s en hs hb hk := by
    obtain ⟨-, h2, h3⟩ := hb.leaf hk
    obtain ⟨i1, i2, i3⟩ := install_spec hG hb hk le_rfl (h3.trans (by omega))
    have hu := unit_leafK C en.term P
    have hl := leaf_two_le_lg C.n
    simp only [leafBuild, val_bind, cost_bind, cost_tick]
    rw [h2]
    refine ⟨⟨by rw [i2], s, i1⟩, ?_⟩
    have := leaf_build_price (m := (C.own en s).length) (Scale.two_le_side C.n) (show 4 * (leafSpot C.env en.term).unit P 0 + 2 ≤ unit (leafK a c P) (leafE P) C.n by omega)
    omega
  keep C s t en x w := by
    intro h _ _ ht see
    obtain ⟨rfl, r, hx⟩ := h
    refine ⟨rfl, r, ?_⟩
    have e := own_off ht see
    exact { hx with
      since := ⟨hx.since.1, by have := hx.since.2; omega⟩
      calm := by rw [calls_off hx.since.2 ht see]; exact hx.calm
      log := by rw [e]; exact hx.log
      geo := by rw [e]; exact hx.geo }
  edit C s t en x w := by
    rintro ⟨rfl, r, hx⟩ hs hE ht see
    obtain ⟨hb, hk⟩ := hx.born
    have R2 := Scale.two_le_side C.n
    have hl := leaf_two_le_lg C.n
    have hu := unit_leafK C en.term P
    have tn := own_turns ht see
    have log := leaf_log_step hx.log tn
    have size := leaf_log_size (ins := x.ins) (outs := x.outs) (z := C.zs[t].head) C.zs[t].fill
    have calm := (calls_next en hx.since.2 ht).trans (Nat.add_le_add_right hx.calm 1)
    have T0 : x.q.T = T⟮side C.n⟯ := by rw [hx.spot, leafSpot_eq]; rfl
    have e : x.setup = leafSetup[C, en, r] := by unfold LeafSt.setup; rw [hx.spot, hx.base]
    simp only [leafEdit, LeafSt.push]
    generalize hi : (if C.zs[t].fill then C.zs[t].head :: x.ins else x.ins) = ins at *
    generalize ho : (if C.zs[t].fill then x.outs else C.zs[t].head :: x.outs) = outs at *
    rw [T0]
    by_cases hage : x.age + 1 < T⟮side C.n⟯
    · -- an edit of the piece
      have := (hG x.setup (e ▸ leafSetup_good hb hk r)).2 x.s x.g _ x.age hx.laid hx.geo
      obtain ⟨⟨h1, -⟩, h2⟩ := this.2.2 C.zs[t].head C.zs[t].fill _ (by change x.age < x.q.T; rw [T0]; omega) tn (by change x.q.Holds _; rw [hx.spot]; exact own_holds _)
      simp only [if_pos hage, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
      refine ⟨⟨x.age + 1, 0⟩, 0, 0, ⟨rfl, r, ⟨hx.born, hx.spot, ⟨hx.since.1, by have := hx.since.2; omega⟩, hx.base, hx.size, calm, hage, log, by rw [size, hx.logs], hx.laid, h1⟩⟩,
        ⟨by simp, by simp⟩, ?_⟩
      change (Piece.edit K x.q x.s x.g C.zs[t].head C.zs[t].fill).cost ≤ x.q.unit P 0 * (x.q.T + x.base.length / x.q.T) at h2
      rw [T0, show x.q.unit P 0 = (leafSpot C.env en.term).unit P 0 by rw [hx.spot]] at h2
      have := (leaf_edit_price (m := x.base.length) R2 (show 4 * (leafSpot C.env en.term).unit P 0 + 2 ≤ unit (leafK a c P) (leafE P) C.n by omega) hx.size).1
      simp only [Nat.zero_mul, Nat.add_zero]
      omega
    · -- a restart
      have a1 : x.age + 1 = T⟮side C.n⟯ := by have := hx.young; omega
      have sum : ins.length + outs.length = T⟮side C.n⟯ := by rw [size, hx.logs, a1]
      have small : (C.own en (t + 1)).length ≤ 2 * T⟮side C.n⟯ ^ 2 := by
        have h1 := own_slow (C := C) (en := en) (show s ≤ t + 1 by omega) (by omega)
        have h2 := (hb.leaf hk).2.2
        have := Scale.leaf_size R2 h2 (show t + 1 - s ≤ E⟮side C.n⟯ by change _ ≤ E⟮side C.n⟯; omega)
        change _ ≤ 2 * T⟮side C.n⟯ ^ 2 at this
        omega
      obtain ⟨i1, i2, i3⟩ := install_spec hG hb hk (show s ≤ t + 1 by omega) small
      have big : x.base.length ≤ C.n := by rw [hx.base]; exact own_le C en r
      have qn : (leafSpot C.env en.term).n = 2 * C.f.length + 2 * C.n + T⟮side C.n⟯ := by rw [leafSpot_eq]; rfl
      have mc := mergeS_cost (N := (leafSpot C.env en.term).n) x.base ins outs (by omega) (by omega)
      rw [show ins.length + x.base.length + outs.length = x.base.length + T⟮side C.n⟯ by omega] at mc
      simp only [if_neg hage, val_bind, cost_bind, cost_tick, mergeS_spec (own_sorted C en _) log, hx.spot]
      refine ⟨⟨0, 0⟩, 1, 0, ⟨by rw [i2], t + 1, i1⟩, ⟨?_, by simp⟩, ?_⟩
      · change 0 + 1 * (T⟮side C.n⟯ / 2) ≤ x.age + 1
        omega
      · have := leaf_restart_price (m := x.base.length) (m' := (C.own en (t + 1)).length) R2 (by omega) (leaf_lg C en.term) hu hx.size small
        refine le_trans ?_ this
        refine Nat.add_le_add_left (Nat.add_le_add ?_ i3) 1
        exact mc
  ask C s t en x w := by
    rintro ⟨rfl, r, hx⟩ hs ht i j hij
    obtain ⟨hb, hk⟩ := hx.born
    have R2 := Scale.two_le_side C.n
    have hl := leaf_two_le_lg C.n
    have hu := unit_leafK C en.term P
    have T0 : x.q.T = T⟮side C.n⟯ := by rw [hx.spot, leafSpot_eq]; rfl
    have e : x.setup = leafSetup[C, en, r] := by unfold LeafSt.setup; rw [hx.spot, hx.base]
    have cov : Piece.Covered x.q x.base (C.own en t) := by
      rw [hx.spot, hx.base]
      exact leaf_covered hb hk hx.since.2 ht (hx.calm.trans hx.young.le)
    have inside : en.term.l ≤ i ∧ i ≤ j ∧ j ≤ en.term.w := ⟨hij.1, hij.2.2.2.2, hij.2.2.2.1⟩
    have := ((hG x.setup (e ▸ leafSetup_good hb hk r)).2 x.s x.g _ x.age hx.laid hx.geo).2.1 cov i j
      (by change x.q.a ≤ i; rw [hx.spot]; exact inside.1) inside.2.1 (by change j ≤ x.q.b; rw [hx.spot]; exact inside.2.2)
    obtain ⟨h1, h2⟩ := this
    simp only [leafAsk, LeafSt.ask, val_bind, cost_bind, cost_tick]
    constructor
    · refine h1.trans ?_
      change strip _ x.q.x₀ x.q.x₁ i j = _
      rw [hx.spot]
      change strip _ 0 ((2 * C.f.length : ℕ) : ℤ) i j = _
      rw [← wide_eq]
      exact own_score t inside.1 inside.2.2
    · change (Piece.raw K x.q x.s x.g i j).cost ≤ x.q.unit P 0 * (x.base.length / x.q.T + 1) at h2
      rw [T0, show x.q.unit P 0 = (leafSpot C.env en.term).unit P 0 by rw [hx.spot]] at h2
      have := (leaf_edit_price (m := x.base.length) R2 (show 4 * (leafSpot C.env en.term).unit P 0 + 2 ≤ unit (leafK a c P) (leafE P) C.n by omega) hx.size).2
      omega

/-- The invariant with a potential, for `TermGood`. -/
def leafInv (K : Piece.Inner σs σl) (V : Setup → Inst σs σl → Geo σs σl → List Point → ℕ → Prop) (P : Price) (C : Ctx a c) (s t : ℕ) (en : Entry) (x : LeafSt σs σl) (φ : ℕ) : Prop :=
  ∃ w, LeafInv K V P C s t en x w ∧ φ = w.pot (unit (leafK a c P) (leafE P) C.n) (side C.n)

/-- **The leaves of the outer partition satisfy their contract**, if the geometry of a small piece does. -/
theorem leafGood (hG : GeoGood K V P) : TermGood (a := a) (c := c) ⟨LeafSt σs σl, leafBuild K, leafEdit K, leafAsk K⟩ (leafInv K V P) .leaf (4 * leafK a c P) (leafE P) := (leafPrices hG).good

/-- A larger constant and a larger power. -/
theorem TermGood.mono {O : TermOps} {Inv : Ctx a c → ℕ → ℕ → Entry → O.State → ℕ → Prop} {k : Kind} {K e K' e' : ℕ} (h : TermGood O Inv k K e) (hK : K ≤ K') (he : e ≤ e') :
    TermGood O Inv k K' e' := by
  have u : ∀ n, unit K e n ≤ unit K' e' n := fun n => Nat.mul_le_mul hK (Nat.pow_le_pow_right (by have := leaf_two_le_lg n; omega) he)
  refine ⟨fun C s en h1 h2 h3 => ?_, h.keep, fun C s t en x φ h1 h2 h3 h4 h5 => ?_, fun C s t en x φ h1 h2 h3 i j h4 => ?_⟩
  · obtain ⟨a1, a2⟩ := h.build C s en h1 h2 h3
    exact ⟨a1, a2.trans (Nat.mul_le_mul_right _ (u _))⟩
  · obtain ⟨φ', a1, a2⟩ := h.edit C s t en x φ h1 h2 h3 h4 h5
    exact ⟨φ', a1, a2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (u _)) _)⟩
  · obtain ⟨a1, a2⟩ := h.ask C s t en x φ h1 h2 h3 i j h4
    exact ⟨a1, a2.trans (Nat.mul_le_mul_right _ (u _))⟩

end RangeLIS.BelowHalf.Frame
