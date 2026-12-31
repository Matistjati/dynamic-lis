import RangeLIS.Curve.MTextLists

/-!
# Paper, §13: **`lem_small_lists_b`** (lem:small-lists (b)), the three programs together

**Paper:** `lem:small-lists`.

The table is in `MTextLists`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.MText

open Steps WaveLIS
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Desk₀)
open RangeLIS.Curve.Quest RangeLIS.Curve.Quest.Lab
open DynLIS.CubeBlock.K3 (Cheap)
open RangeLIS.BelowHalf.Store (Table TableGood)
open DynLIS.CubeOuter (Price)

theorem finds_mono {x : Desk₀} {g : Gen} {K u : ℕ} (h : Finds x g K) (hu : K ≤ u) : Finds x g u := fun y =>
  let ⟨a, b, c⟩ := h y
  ⟨a, b.trans (Nat.mul_le_mul_right _ hu), c.trans hu⟩

/-- What is given at an event that is seen at the date `D`: the present state `x` knows the triangle, the last key was `b`, the period does not change, and `y` is the height of the event. -/
structure AtEvent (B : Lab) (g : Gen) (x : Desk₀) (s : St) (v : Ev) (b D : ℕ) : Prop where
  desk : B.Desk g x D
  date : B.u < D ∧ D ≤ B.L
  finds : Finds x g B.K
  lent : B.Lends x s.π ∧ B.φ.Ok B.I B.W.n B.S (B.per b)
  turns : ∀ C ∈ g.terms, B.hi C = true → C.dom.Sees v.c.2 → Turns x.kit C (B.tale C) (B.ev C) B.K D
  last : b < 2 * D ∧ ∀ C ∈ g.terms, ∀ w, b / 2 ≤ w → w + 1 < D → B.ev C w = 0
  sees : ∀ C ∈ g.terms, (C.dom.Sees v.c.2 → 1 ≤ B.ev C (D - 1)) ∧ (¬ C.dom.Sees v.c.2 → B.ev C (D - 1) = 0)
  period : ∀ k, b < k → k ≤ 2 * D → B.per k = B.per b

/-- What is given at a change of the family at the date `D`: the new family is that of the period `D`, and differs from the old one by the steps `L`. -/
structure AtChange (B : Lab) (g : Gen) (x : Desk₀) (s : St) (L : List Shift) (D : ℕ) : Prop where
  desk : B.Desk g x D
  date : B.u ≤ D ∧ D ≤ B.L
  finds : Finds x g B.K
  lent : B.Lends x s.π ∧ B.Lends x D
  period : B.per (2 * D + 1) = D
  /-- "each by one on an interval of sites for one input" -/
  unit : ∀ v ∈ L, v.2.2.2.natAbs = 1
  steps : ∀ C ∈ g.terms, ∀ i y, (full B.φ.n₀ B.φ.n₁ C.dom.r₁ C.dom.r₂).Feas i y → B.Φ C (2 * D + 1) i y = B.Φ C (2 * D) i y + nameLine (localOf B.φ.lo C.dom.r₁ C.dom.r₂ (named B.φ.n₀ B.φ.n₁ (Quest.cutting C.dom.r₁ C.dom.r₂ L))) i y

/-- **lem:small-lists (b).**  The prices are absolute; `B.Ok g P`: the numbers of `B` are large enough for them.  `Lab.StIs … s`: all solvers and selectors in `s` are right. -/
theorem lem_small_lists_b : ∃ P P₂ P₄ P₅ P₆ P₇ : Price, ∀ (B : Lab) (g : Gen) (m u : ℕ), B.Ok g P → SmallGen B g m u → (∃ o, g.terms.map Term.name = List.range' o g.terms.length) → (∀ C ∈ g.terms, C.dom.r₂ ≤ C.dom.c₂) → B.u ≤ B.L → B.K ≤ u →
    /- "built in ≲ S + m time" -/
    (∀ (x : Desk₀) (e : ℕ), B.Desk g x B.u → B.Lends x B.u → B.per (keyOf B.u B.u) = B.u → B.N = 2 * x.fx.sd.n ^ e + 2 → let r := startT x e true B.u g B.u
      B.StIs g true (keyOf B.u B.u) (keyOf B.u B.u) r.val ∧ r.cost ≤ startC B x P P₂ e * (9 * u ^ 2) * (B.S + m)) ∧
    /- "kept up to date in ≲ S time for an event" -/
    (∀ (x : Desk₀) (s : St) (v : Ev) (a b D : ℕ), B.StIs g true a b s → B.u ≤ a / 2 → a ≤ b → AtEvent B g x s v b D → let r := moveT x g D v s
      B.StIs g true a (2 * D) r.val ∧ r.cost ≤ moveC B P₄ * (8 * u ^ 3) * B.S) ∧
    /- "changed in ≲ 1 + N + e time if the family changes by e steps" -/
    ∀ (x : Desk₀) (s : St) (L : List Shift) (a D : ℕ), B.StIs g true a (2 * D) s → B.u ≤ a / 2 → a ≤ 2 * D → AtChange B g x s L D → let r := setT x g D L s
      B.StIs g true a (2 * D + 1) r.val ∧ r.cost ≤ setC B P₅ P₆ P₇ g.terms.length * (5 * u) * (1 + L.length) := by
  obtain ⟨P₁, h₁⟩ := clipBirthGood
  obtain ⟨P₂, h₂⟩ := birthGood
  obtain ⟨P₃, h₃⟩ := flatPickPrf
  obtain ⟨P₄, h₄⟩ := refitGood
  obtain ⟨P₅, h₅⟩ := reweighGood
  obtain ⟨P₆, h₆⟩ := jointGood
  obtain ⟨P₇, h₇⟩ := RangeLIS.BelowHalf.Store.tableGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => P₁.unit n κ + P₃.unit n κ := by cheap
  beta_reduce at hP
  refine ⟨P, P₂, P₄, P₅, P₆, P₇, fun B g m u hB t row box hu hK => ⟨fun x e hD hL hper hN => ?_, fun x s v a b D h ha hab E => ?_, fun x s L a D h ha hab E => ?_⟩⟩
  · obtain ⟨a, -, c⟩ := start_spec (real := true) h₁ h₂ h₃ hP hB hD hL hper hN
    refine ⟨a, c.trans ?_⟩
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (first_sum hD hL t hu)
  · have nm : (B.φ.n₁ + 1 - B.φ.n₀).toNat ≤ B.S := by have := E.lent.2.few t.real; omega
    obtain ⟨a1, -, c⟩ := move_spec h₃ h₄ (fun n κ => (Nat.le_add_left _ _).trans (hP n κ)) hB E.desk E.date.2 row h E.lent.1 E.lent.2 E.turns ⟨E.last.1, ha, hab⟩ E.finds E.sees E.last.2 E.period (f := eventP B u) fun C hC hc γ l hl => by
      have T := E.desk.high C hC hc
      have hγ : γ < (B.tale C).m := by rw [← T.size]; exact (List.getElem?_eq_some_iff.1 hl).1
      have q1 := t.fresh C hC hc γ hγ D E.date.1 E.date.2
      have q2 := (t.layers C hC hc).2 γ hγ
      unfold eventP
      calc _ ≤ (1 + (B.φ.n₁ + 1 - B.φ.n₀).toNat + (B.tale C).marks γ) * 1 := Nat.mul_le_mul_left _ q1
        _ ≤ _ := by omega
    refine ⟨a1, c.trans ?_⟩
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ (move_sum E.desk t (finds_mono E.finds hK) E.date.1 E.date.2 fun C hC hc => ?_)
    obtain ⟨k, -, e⟩ := hB.flat C hC hc
    have := (k.last D (by rw [e]; exact E.date.1.le) (E.date.2.trans hB.span.2.2)).1
    rwa [e] at this
  · obtain ⟨a1, -, c⟩ := set_spec h₅ h₆ h₇ hB E.desk E.date row h E.lent.1 E.lent.2 E.period ha hab E.finds box E.steps
    refine ⟨a1, c.trans ?_⟩
    rw [Nat.mul_assoc]
    have q := touch_sum (finds_mono E.finds hK) box L E.unit
    have u1 := t.size.1.2
    refine Nat.mul_le_mul_left _ ?_
    have q1 : L.length ≤ u * L.length := Nat.le_mul_of_pos_left _ u1
    have e1 : 4 * u * L.length = 4 * (u * L.length) := by ring
    have e2 : 5 * u * (1 + L.length) = 5 * u + 5 * (u * L.length) := by ring
    omega

end RangeLIS.Curve.MText
