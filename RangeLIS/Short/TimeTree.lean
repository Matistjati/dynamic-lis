import RangeLIS.Short.TimeCoins

/-!
# Short proof, the bill: the potential of a height tree

**Paper:** `lem:units` (b): "it concerns the units on one path of the height tree"; (d): the number of leaves and crossings of a new tree; `lem:suspend`.

`ℓ` with `e - d < 2^ℓ`: the depth of a tree on the heights `[d, e]` is at most `ℓ`.
* `tree_event`: an event is counted on one path, at most `ℓ + 1` units;
* `build_coin`: a new tree of `m` points costs at most `1 + 4 (ℓ + 1) m`;
* `tree_renew`: what a save replaces was paid before.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

/-- The sum over the units. -/
def Tree.sum (f : Part → ℕ) (t : Tree) : ℕ := (t.parts.map f).sum

theorem Tree.sum_leaf (f : Part → ℕ) (U : Part) : (Tree.leaf U).sum f = f U := by simp [Tree.sum, Tree.parts]
theorem Tree.sum_cross (f : Part → ℕ) (U : Part) (lo hi : Tree) : (Tree.cross U lo hi).sum f = f U + (lo.sum f + hi.sum f) := by simp [Tree.sum, Tree.parts]

variable {b u ρ τ D D' ℓ : ℕ} {W : Truth} {G : Given} {fin : Prop} {U : Part} {v : Ev}

/-- What the numbers of eq:sizes give. -/
structure Nice (n S : ℕ) : Prop where
  two : 2 ≤ S
  le : Curve.Sample.bins n ≤ S

theorem Nice.quota {n S : ℕ} (h : Nice n S) : 1 ≤ quota n S ∧ S ≤ 2 * Curve.Sample.bins n * Clock.quota n S := by
  have M := Curve.Sample.bins_pos n
  have h1 : 1 ≤ S / Curve.Sample.bins n := (Nat.one_le_div_iff M).2 h.le
  refine ⟨h1, ?_⟩
  unfold Clock.quota
  have h2 := Nat.div_add_mod S (Curve.Sample.bins n)
  have h3 := Nat.mod_lt S M
  have h4 : Curve.Sample.bins n * 1 ≤ Curve.Sample.bins n * (S / Curve.Sample.bins n) := Nat.mul_le_mul_left _ h1
  rw [Nat.mul_assoc]; omega

theorem size_mul {S m : ℕ} (hS : 1 ≤ S) : m ≤ S ^ 2 * sizeOf S m := by
  have h0 : 0 < S ^ 2 := by positivity
  have h1 := Nat.div_add_mod (m + S ^ 2 - 1) (S ^ 2)
  have h2 := Nat.mod_lt (m + S ^ 2 - 1) h0
  have h3 : S ^ 2 * ((m + S ^ 2 - 1) / S ^ 2) ≤ S ^ 2 * sizeOf S m := Nat.mul_le_mul_left _ (le_max_right _ _)
  omega

/-- Every unit of the clock can be suspended when it is old enough. -/
theorem Fit.fine (hW : W.Ok b) (hn : Nice W.n G.N.S) (h : Fit u W G τ D fin U) (g : U.Good G.N) : U.Fine (Curve.Sample.bins W.n) (Clock.quota W.n G.N.S) where
  S1 := by rw [h.same.1]; have := hn.two; omega
  M1 := Curve.Sample.bins_pos _
  u1 := hn.quota.1
  Su := by rw [h.same.1]; exact hn.quota.2
  x1 := by
    unfold Part.Good at g
    cases hk : U.kind <;> simp only [hk] at g
    · exact g.2.2.ge
    · rw [g.2.2]; exact one_size _ _
    · rw [g.2]; exact one_size _ _
    · exact g.2.ge
  few := by
    have : 2 * U.G.N.g * U.G.src.length ≤ U.G.N.S := h.right.few
    rw [Nat.mul_assoc] at this; omega
  size := by
    have S1 := hn.two
    have q : 1 ≤ G.N.S ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [h.same.1]
    unfold Part.Good at g
    cases hk : U.kind <;> simp only [hk] at g
    · rw [g.2.2, Nat.mul_one]
      rcases g.2.1 with g1 | g1
      · exact g1
      · have := pts_few (J := U.G.I) (D := U.G.I.D₀) hW h.inside.2.1
        rw [← show U.G.Z = _ from h.right.list] at this
        omega
    · rw [g.2.2]; exact size_mul (by omega)
    · rw [g.2]; exact size_mul (by omega)
    · rw [g.2, Nat.mul_one]; refine g.1.trans ?_; rw [pow_two]; exact Nat.mul_le_mul_right _ S1

/-- `c`: saved for each event of a unit in use. -/
def coinC (ρ n S : ℕ) : ℕ := (20 + 6 * ρ) * Curve.Sample.bins n * S

/-! ### An event -/

theorem heard_none (R : Rule) : ∀ {t : Tree} {d e : ℤ}, t.Ok u W G τ D fin d e → ¬ (d < v.c.2 ∧ v.c.2 ≤ e) → t.event R τ D' v = t
  | .leaf U, d, e, ⟨r, _⟩, h => by unfold Tree.event; rw [ite_eq_right]; unfold Part.Hears; rw [r.1, r.2]; exact h
  | .cross U lo hi, d, e, ⟨r, _⟩, h => by unfold Tree.event; rw [ite_eq_right]; unfold Part.Hears; rw [r.1, r.2]; exact h

/-- **An event concerns the units of one path.**  `u` is the `u` of eq:sizes. -/
theorem tree_event (hW : W.Ok b) (hn : Nice W.n G.N.S) : ∀ {t : Tree} {d e : ℤ} (ℓ : ℕ), t.Ok (quota W.n G.N.S) W G τ D False d e → e - d < 2 ^ ℓ →
    (t.event (paper (quota W.n G.N.S)) τ D' v).sum (Part.coin ρ (coinC ρ W.n G.N.S)) ≤ t.sum (Part.coin ρ (coinC ρ W.n G.N.S)) + (ℓ + 1) * (G.N.S + coinC ρ W.n G.N.S + ρ) := by
  have one : ∀ {U : Part}, Fit (quota W.n G.N.S) W G τ D False U → U.Good G.N → (U.event (paper (quota W.n G.N.S)) τ D' v).coin ρ (coinC ρ W.n G.N.S) ≤ U.coin ρ (coinC ρ W.n G.N.S) + (G.N.S + coinC ρ W.n G.N.S + ρ) := fun {U} f g => by
    have := coin_event (ρ := ρ) (τ := τ) (D := D') (v := v) (f.fine hW hn g) fun hs => (f.young hs).1
    unfold coinC; rwa [f.same.1] at this
  intro t
  induction t with
  | leaf U =>
    rintro d e ℓ h hl
    obtain ⟨f, g⟩ := h.good U (List.mem_singleton.2 rfl)
    unfold Tree.event
    split_ifs
    · rw [Tree.sum_leaf, Tree.sum_leaf]
      exact (one f g).trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _)
    · exact Nat.le_add_right _ _
  | cross U lo hi ih ih' =>
    rintro d e ℓ h hl
    obtain ⟨f, g⟩ := h.good U List.mem_cons_self
    obtain ⟨-, -, -, y, a, a'⟩ := h
    unfold Tree.event
    split_ifs
    swap
    · exact Nat.le_add_right _ _
    rw [Tree.sum_cross, Tree.sum_cross]
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by
      rcases ℓ with _ | m
      · have := y.1; simp at hl; omega
      · rfl⟩
    rw [pow_succ] at hl
    have k := one f g
    rw [Nat.succ_mul (m + 1)]
    by_cases q : v.c.2 ≤ (d + e + 1) / 2
    · rw [heard_none (v := v) (D' := D') _ a' (by omega)]
      have := ih m a (by omega)
      omega
    · rw [heard_none (v := v) (D' := D') _ a (by omega)]
      have := ih' m a' (by omega)
      omega

/-! ### A new tree -/

theorem coin_new {κ : Kind} {d e : ℤ} {x : ℕ} {mid : ℤ} {Z : List PaperText.Below.Pt} {c : ℕ} : (treePart G D κ d e x mid Z).coin ρ c = 1 + Z.length + if κ = .cross then G.N.S ^ 2 else 0 := by
  unfold Part.coin Part.age Part.base Job.base treePart evs; simp

theorem filter_two (Z : List PaperText.Below.Pt) {p q : PaperText.Below.Pt → Prop} [DecidablePred p] [DecidablePred q] (h : ∀ c, p c → ¬ q c) : (Z.filter fun c => decide (p c)).length + (Z.filter fun c => decide (q c)).length ≤ Z.length := by
  induction Z with
  | nil => exact le_rfl
  | cons c Z ih =>
    have := h c
    by_cases h1 : p c <;> by_cases h2 : q c <;> simp_all <;> omega

/-- **A new tree** costs at most `1 + 4 (ℓ + 1) m`. -/
theorem build_coin {c : ℕ} : ∀ (f ℓ : ℕ) {d e : ℤ} {Z : List PaperText.Below.Pt}, e - d < 2 ^ ℓ → (build G D f d e Z).sum (Part.coin ρ c) ≤ 1 + 4 * (ℓ + 1) * Z.length
  | 0, ℓ, d, e, Z, _ => by
    unfold build; rw [Tree.sum_leaf, coin_new]
    have : 1 * Z.length ≤ 4 * (ℓ + 1) * Z.length := Nat.mul_le_mul_right _ (by omega)
    simp only [reduceCtorEq, if_false]; omega
  | f + 1, ℓ, d, e, Z, hl => by
    unfold build
    split_ifs with hc
    · rw [Tree.sum_leaf, coin_new]
      have : 1 * Z.length ≤ 4 * (ℓ + 1) * Z.length := Nat.mul_le_mul_right _ (by omega)
      simp only [reduceCtorEq, if_false]; omega
    · obtain ⟨c1, c2⟩ := not_or.1 hc
      dsimp only
      rw [Tree.sum_cross, coin_new, if_pos rfl]
      obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by
        rcases ℓ with _ | m
        · simp at hl; omega
        · rfl⟩
      rw [pow_succ] at hl
      have a := build_coin (c := c) f m (d := d) (e := (d + e + 1) / 2 - 1) (Z := Z.filter fun c => decide (d < c.2 ∧ c.2 ≤ (d + e + 1) / 2 - 1)) (by omega)
      have a' := build_coin (c := c) f m (d := (d + e + 1) / 2) (e := e) (Z := Z.filter fun c => decide ((d + e + 1) / 2 < c.2 ∧ c.2 ≤ e)) (by omega)
      have s := filter_two Z (p := fun c => d < c.2 ∧ c.2 ≤ (d + e + 1) / 2 - 1) (q := fun c => (d + e + 1) / 2 < c.2 ∧ c.2 ≤ e) (fun c h h' => by omega)
      have s := Nat.mul_le_mul_left (4 * (m + 1)) s
      rw [Nat.mul_add] at s
      have e1 : 4 * (m + 1 + 1) * Z.length = 4 * (m + 1) * Z.length + 4 * Z.length := by ring
      rw [e1]; omega

end RangeLIS.Short.Clock
