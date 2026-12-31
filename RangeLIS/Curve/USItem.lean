import RangeLIS.Curve.USFlatLife

/-!
# One term of a generation, of either kind

**Paper:** `lem:joint`, `lem:layer-solvers`.

`Lab`: what is fixed for the life of one generation, without programs: the family, the tales of its terms, the period `per k` at the key `k`, and the numbers.
`ItemIs`: the searches of one term are right on the keys `a … b`; `item_start`, `item_move`, `item_set`: the three programs, with value and price.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Quest

open Steps WaveLIS
open RangeLIS.Curve.Little (Log)
open RangeLIS.Curve.Ind (Fam Lent TermKit Desk₀ topOf unitsOf)
open RangeLIS.BelowHalf.Store (Table TableGood)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open DynLIS.CubeOuter (Price lg)

/-- **A generation through its life**, from the birth `u` to its last date `E`; `L`: the last date at which it is in use, so `E - 1` if it has closed.  `κ`: the price of a lent or stored read; `κ'`: of a read through the restricted oracles; `H`: more than all events; `A C`: the allowance of a flat term. -/
structure Lab where
  φ : Fam
  W : Ind.Truth
  I : Ind.Place
  S : ℕ
  κ₀ : ℕ
  K : ℕ
  κ : ℕ
  κ' : ℕ
  N : ℕ
  H : ℕ
  Λ : ℤ
  ext : ℤ
  u : ℕ
  L : ℕ
  E : ℕ
  hi : Term → Bool
  tale : Term → Tale
  flat : Term → FlatTale
  ev : Term → ℕ → ℕ
  A : Term → ℕ
  per : ℕ → ℕ

namespace Lab

variable (B : Lab)

/-- The weights of a term at the key `k` under real names. -/
def Φ (C : Term) (k : ℕ) : Mat := wts B.φ B.Λ C.dom.r₁ (B.per k)

/-- **The tale of the generation `g` is a true one**, and the prices are large enough. -/
structure Ok (g : Gen) (P : Price) : Prop where
  slope : 2 * (B.W.n : ℤ) < B.ext ∧ B.ext + B.W.n < B.Λ
  price : (B.K ≤ B.κ ∧ 4 * B.κ₀ ≤ B.κ) ∧ B.κ ≤ B.κ' ∧ P.unit B.W.n B.κ ≤ B.κ'
  span : B.u ≤ B.E ∧ 2 * B.E + 1 < B.N ∧ B.L ≤ B.E
  high : ∀ C ∈ g.terms, B.hi C = true → (B.tale C).Ok B.I.d B.I.e (B.ev C) B.W.n B.E ∧ (B.tale C).z = C.dom ∧ (B.tale C).ext = B.ext ∧ (B.tale C).u = B.u ∧ (B.tale C).m ≤ B.K
  flat : ∀ C ∈ g.terms, B.hi C = false → (B.flat C).Ok B.I.d B.I.e (B.ev C) B.W.n (B.A C) B.E ∧ (B.flat C).z = C.dom ∧ (B.flat C).u = B.u
  few : ∀ C ∈ g.terms, ∀ s t, evs (B.ev C) s t ≤ B.H
  /-- an adoption is caused by an event in the span -/
  caused : ∀ C ∈ g.terms, B.hi C = true → ∀ γ < (B.tale C).m, ∀ i, (B.tale C).ad γ (i + 1) ≤ B.L → 1 ≤ B.ev C ((B.tale C).ad γ (i + 1) - 1)

/-- **What the present state says**, at the date `D`; `now`: the last event was seen by the term, and the date is its date. -/
structure Desk (g : Gen) (x : Desk₀) (D : ℕ) : Prop where
  ext : x.kit.ext = B.ext
  bits : B.W.n < 2 ^ x.kit.b
  high : ∀ C ∈ g.terms, B.hi C = true → Tells x.kit C (B.tale C) B.W.n B.K D
  flat : ∀ C ∈ g.terms, B.hi C = false → FlatTells x.kit C (B.flat C) B.K D

/-- The lent family is right for the period `π`. -/
abbrev Lends (x : Desk₀) (π : ℕ) : Prop := LentOk x B.φ B.W B.I B.W.n B.S B.κ₀ B.Λ π

/-- **The searches of the term `C` are right on the keys `a … b`.**  `π`: the only period, for artificial names. -/
def ItemIs (real : Bool) (π a b : ℕ) (C : Term) (i : Item) : Prop :=
  if B.hi C then
    if real then ∃ cs, i = .high cs ∧ HighIs cs (B.tale C) B.φ (B.Φ C) a b B.N B.W.n B.κ'
    else ∃ Ks, i = .kin Ks B.u ∧ KinIs Ks (B.tale C) B.φ (wts B.φ B.Λ C.dom.r₁ π) B.W.n B.κ'
  else
    if real then ∃ c d, i = .flat c ∧ (d ≤ lg B.W.n + 1 ∧ C.dom.r₂ - C.dom.r₁ < 2 ^ d) ∧ FlatIs c (B.flat C) B.φ (B.ev C) B.ext (B.Φ C) (B.A C) d a b B.N B.W.n B.κ'
    else ∃ c d, i = .flat c ∧ FlatKin c (B.flat C) B.φ B.ext (wts B.φ B.Λ C.dom.r₁ π) d a b B.N B.W.n B.κ'

/-- No adoption of a high cell and no event in the span of the term after the date `s` and before `t`. -/
def Calm (C : Term) (s t : ℕ) : Prop := (B.hi C = true → ∀ γ < (B.tale C).m, ∀ i, (B.tale C).ad γ i < t → (B.tale C).ad γ i ≤ s) ∧ ∀ v, s ≤ v → v + 1 < t → B.ev C v = 0

/-! ### Waiting -/

/-- **No event in the span, no adoption.** -/
theorem calm_of {B : Lab} {g : Gen} {P : Price} {C : Term} {s t : ℕ} (hB : B.Ok g P) (hC : C ∈ g.terms) (hs : B.u ≤ s) (ht : t ≤ B.L + 1) (no : ∀ v, s ≤ v → v + 1 < t → B.ev C v = 0) : B.Calm C s t := by
  refine ⟨fun hh γ hγ i hi => ?_, no⟩
  by_contra k
  obtain ⟨e0, -, -, e2, -⟩ := hB.high C hC hh
  obtain ⟨-, d0⟩ := e0.dates γ hγ
  cases i with
  | zero => rw [d0, e2] at k; exact k hs
  | succ i =>
    have h1 := hB.caused C hC hh γ hγ i (by omega)
    have h2 := no ((B.tale C).ad γ (i + 1) - 1) (by omega) (by omega)
    omega

variable {B} {g : Gen} {P : Price} {x : Desk₀} {C : Term} {real : Bool} {π a b D : ℕ} {i : Item}

/-- **Nothing changes for the term** until the key `b'`. -/
theorem ItemIs.wait (h : B.ItemIs real π a b C i) (hB : B.Ok g P) (hC : C ∈ g.terms) (ha : B.u ≤ a / 2) {b' : ℕ} (hb : b ≤ b') (calm : real = true → B.Calm C (b / 2) (b' / 2 + 1) ∧ ∀ k, b < k → k ≤ b' → SameOn C.dom B.φ (B.Φ C k) (B.Φ C b)) : B.ItemIs real π a b' C i := by
  unfold ItemIs at h ⊢
  cases hh : B.hi C <;> cases real <;> simp only [hh, if_true, if_false, Bool.false_eq_true] at h ⊢
  · obtain ⟨c, d, e, h⟩ := h; exact ⟨c, d, e, h.wait hb⟩
  · obtain ⟨-, e1, e2⟩ := hB.flat C hC hh
    obtain ⟨⟨-, c2⟩, c3⟩ := calm rfl
    obtain ⟨c, d, e, hd, h⟩ := h
    exact ⟨c, d, e, hd, h.wait (by rw [e2]; exact ha) hb (fun t t1 t2 => c2 t t1 (by omega)) (by rw [e1]; exact c3)⟩
  · exact h
  · obtain ⟨e0, e1, -, e2, -⟩ := hB.high C hC hh
    obtain ⟨⟨c1, -⟩, c3⟩ := calm rfl
    obtain ⟨cs, e, h⟩ := h
    exact ⟨cs, e, h.wait e0 (by rw [e2]; exact ha) hb (fun γ hγ i hi => c1 hh γ hγ i (by omega)) (by rw [e1]; exact c3)⟩

/-! ### The birth -/

/-- The price of one term at the birth `D`, as `startP` has it. -/
def firstP (B : Lab) (x : Desk₀) (real : Bool) (D : ℕ) (C : Term) : ℕ :=
  if B.hi C then ((x.kit.stand C).map fun l => ((B.tale C).Z D).length + (l.p₁ + 1 - l.p₀).toNat + (if real then (B.φ.n₁ + 1 - B.φ.n₀).toNat else 0) + 1).sum + ((B.tale C).Z D).length
  else flatNeed ((B.flat C).slab B.φ 0) ((B.flat C).Z D) ((B.flat C).R D)

/-- **R2, R5 and O4 at the birth of one term.** -/
theorem item_start {P₁ P₂ P₃ : Price} (h₁ : ClipBirthGood P₁) (h₂ : BirthGood P₂) (h₃ : FlatPickGood P₃) (hP : ∀ n κ, P₁.unit n κ + P₃.unit n κ ≤ P.unit n κ) (hB : B.Ok g P) (hD : B.Desk g x B.u) (hC : C ∈ g.terms) (hL : B.Lends x π) (hper : B.per (keyOf π B.u) = π) :
    B.ItemIs real π (keyOf π B.u) (keyOf π B.u) C (itemT x real π B.u B.N C).val ∧
      (itemT x real π B.u B.N C).cost ≤ (P.unit B.W.n B.κ + P₂.unit B.W.n 0 + Log.price.1.unit B.N 0 + B.K + x.kit.b + 4) * (firstP B x real B.u C + 1) := by
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hB.price
  have hPn := hP B.W.n B.κ
  unfold ItemIs firstP
  cases hh : B.hi C <;> simp only [if_true, if_false, Bool.false_eq_true]
  · obtain ⟨f1, f2, f3⟩ := hB.flat C hC hh
    have FT := hD.flat C hC hh
    have key : ∀ (Φ : ℕ → Mat) (V : ℕ → ℕ → Prop), V (keyOf π B.u) B.u → Φ (keyOf π B.u) = wts B.φ B.Λ (B.flat C).z.r₁ π → _ := fun Φ V hV hΦ =>
      item_flat (Φ := Φ) (V := V) (κ' := B.κ') (N := B.N) h₃ ⟨by omega, k3⟩ f1 FT hL ⟨k1, k2⟩ (by rw [hD.ext]; exact hB.slope) hD.bits ⟨f3, hB.span.1⟩ real hV hΦ
    have cost : ∀ c d, c ≤ P₃.unit B.W.n B.κ * (flatNeed ((B.flat C).slab B.φ d) ((B.flat C).Z B.u) ((B.flat C).R B.u) + 1) + Log.price.1.unit B.N 0 + B.K + x.kit.b + 2 →
        c ≤ (P.unit B.W.n B.κ + P₂.unit B.W.n 0 + Log.price.1.unit B.N 0 + B.K + x.kit.b + 4) * (flatNeed ((B.flat C).slab B.φ 0) ((B.flat C).Z B.u) ((B.flat C).R B.u) + 1) := fun c d hc => by
      have e : flatNeed ((B.flat C).slab B.φ d) ((B.flat C).Z B.u) ((B.flat C).R B.u) = flatNeed ((B.flat C).slab B.φ 0) ((B.flat C).Z B.u) ((B.flat C).R B.u) := rfl
      rw [e] at hc
      have q1 : 1 ≤ flatNeed ((B.flat C).slab B.φ 0) ((B.flat C).Z B.u) ((B.flat C).R B.u) + 1 := by omega
      generalize flatNeed ((B.flat C).slab B.φ 0) ((B.flat C).Z B.u) ((B.flat C).R B.u) + 1 = q at *
      have a1 := Nat.mul_le_mul_right q (show P₃.unit B.W.n B.κ ≤ P.unit B.W.n B.κ by omega)
      have a2 := Nat.mul_le_mul_left (P₂.unit B.W.n 0 + Log.price.1.unit B.N 0 + B.K + x.kit.b + 4) q1
      have : (P.unit B.W.n B.κ + P₂.unit B.W.n 0 + Log.price.1.unit B.N 0 + B.K + x.kit.b + 4) * q = P.unit B.W.n B.κ * q + (P₂.unit B.W.n 0 + Log.price.1.unit B.N 0 + B.K + x.kit.b + 4) * q := by ring
      omega
    cases real <;> simp only [if_true, if_false, Bool.false_eq_true]
    · obtain ⟨c, d, e, e1, e2, e3, e4, e5⟩ := key (fun _ => wts B.φ B.Λ (B.flat C).z.r₁ π) (fun _ v => v = (B.flat C).u) f3.symm rfl
      exact ⟨⟨c, d, e, by unfold FlatKin; rw [← hD.ext, ← f2]; exact e2⟩, cost _ d e5⟩
    · have hk : keyOf π B.u / 2 = B.u := keyOf_half _ _
      obtain ⟨c, d, e, e1, e2, e3, e4, e5⟩ := key (B.Φ C) ((B.flat C).Near (B.ev C) (B.A C)) ⟨⟨by rw [f3], by rw [hk]⟩, by rw [hk]; unfold evs; simp⟩ (by unfold Φ; rw [hper, f2])
      exact ⟨⟨c, d, e, by rw [← f2]; exact e1, by rw [← hD.ext]; exact e2, by rw [hk, f3, topOf_self, e3]⟩, cost _ d e5⟩
  · obtain ⟨f1, f2, f4, f3, -⟩ := hB.high C hC hh
    have HT := hD.high C hC hh
    have up : ∀ q c : ℕ, c ≤ (P₁.unit B.W.n B.κ + P₂.unit B.W.n 0 + Log.price.1.unit B.N 0 + 4) * (q + 1) + B.K * (((B.tale C).Z B.u).length + 1) →
        c ≤ (P.unit B.W.n B.κ + P₂.unit B.W.n 0 + Log.price.1.unit B.N 0 + B.K + x.kit.b + 4) * (q + ((B.tale C).Z B.u).length + 1) := fun q c hc => by
      have a1 := Nat.mul_le_mul_right (q + 1) (show P₁.unit B.W.n B.κ + P₂.unit B.W.n 0 + Log.price.1.unit B.N 0 + 4 ≤ P.unit B.W.n B.κ + P₂.unit B.W.n 0 + Log.price.1.unit B.N 0 + 4 by omega)
      have a2 := Nat.mul_le_mul_left (P.unit B.W.n B.κ + P₂.unit B.W.n 0 + Log.price.1.unit B.N 0 + 4) (show q + 1 ≤ q + ((B.tale C).Z B.u).length + 1 by omega)
      have a3 := Nat.mul_le_mul_left B.K (show ((B.tale C).Z B.u).length + 1 ≤ q + ((B.tale C).Z B.u).length + 1 by omega)
      have : (P.unit B.W.n B.κ + P₂.unit B.W.n 0 + Log.price.1.unit B.N 0 + B.K + x.kit.b + 4) * (q + ((B.tale C).Z B.u).length + 1) =
        (P.unit B.W.n B.κ + P₂.unit B.W.n 0 + Log.price.1.unit B.N 0 + 4) * (q + ((B.tale C).Z B.u).length + 1) + B.K * (q + ((B.tale C).Z B.u).length + 1) + x.kit.b * (q + ((B.tale C).Z B.u).length + 1) := by ring
      omega
    have sl : 2 * (B.W.n : ℤ) < (B.tale C).ext ∧ (B.tale C).ext + B.W.n < B.Λ := by rw [f4]; exact hB.slope
    cases real <;> simp only [if_true, if_false, Bool.false_eq_true]
    · obtain ⟨Ks, e, e1, e2⟩ := item_kin (N := B.N) h₁ le_rfl f1 HT hL ⟨k1, k2⟩ sl ⟨f3, hB.span.1⟩
      refine ⟨⟨Ks, e, by rw [← f2]; exact e1.mono (by omega)⟩, up _ _ (e2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _))⟩
    · obtain ⟨cs, e, e1, e2⟩ := item_high (N := B.N) (Φ := B.Φ C) h₁ h₂ le_rfl f1 HT hL ⟨k1, k2⟩ sl ⟨f3, hB.span.1⟩ (by unfold Φ; rw [hper, f2])
      exact ⟨⟨cs, e, e1.mono (by omega)⟩, up _ _ e2⟩

/-! ### An event in the span -/

/-- **R5 after an event that the term sees**, at the present date `D`; `per b` is the present period.  `f`: the price of an adoption as `moveP` has it. -/
theorem item_move {P₃ P₄ : Price} (h₃ : FlatPickGood P₃) (h₄ : RefitGood P₄) (hP : ∀ n κ, P₃.unit n κ ≤ P.unit n κ) (hB : B.Ok g P) (hD : B.Desk g x D) (hDE : D ≤ B.E) (hC : C ∈ g.terms) (hL : B.Lends x π) (hL₀ : B.φ.Ok B.I B.W.n B.S (B.per b))
    (ht : B.hi C = true → Turns x.kit C (B.tale C) (B.ev C) B.K D) (h : B.ItemIs true π a b C i) (hb : b < 2 * D ∧ B.u ≤ a / 2) (calm : B.Calm C (b / 2) D) (yes : 1 ≤ B.ev C (D - 1)) (hΦ : ∀ k, b < k → k ≤ 2 * D → SameOn C.dom B.φ (B.Φ C k) (B.Φ C b))
    (hw : SameOn C.dom B.φ (wts B.φ B.Λ C.dom.r₁ π) (B.Φ C b)) {f : StandLayer → ℕ} (hf : B.hi C = true → ∀ (γ : ℕ) (l : StandLayer), (x.kit.stand C)[γ]? = some l → (1 + (B.φ.n₁ + 1 - B.φ.n₀).toNat + (B.tale C).marks γ) * evs (B.ev C) ((B.tale C).ref γ (D - 1)) D ≤ f l) :
    B.ItemIs true π a (2 * D) C (moveItemT x π D C i).val ∧
      (moveItemT x π D C i).cost ≤ (P₄.unit (B.W.n + B.K * ((B.W.n + 1) * B.H)) B.κ' * (B.K + 1) + 3 * Log.price.1.unit B.N 0 + B.κ' + 3 * B.K + 4) *
        (1 + if B.hi C then (if (x.kit.turned C).isSome then ((x.kit.stand C).map f).sum else 0) else if topOf (B.ev C) (B.flat C).last B.u (D - 1) < (B.flat C).last D then flatNeed ((B.flat C).slab B.φ 0) ((B.flat C).Z ((B.flat C).last D)) ((B.flat C).R ((B.flat C).last D)) + 1 else 0) := by
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hB.price
  have sp := hB.span
  have hPn := hP B.W.n B.κ
  unfold ItemIs at h ⊢
  cases hh : B.hi C <;> simp only [hh, if_true, if_false, Bool.false_eq_true] at h ⊢
  · obtain ⟨f1, f2, f3⟩ := hB.flat C hC hh
    obtain ⟨c, d, rfl, hd, h⟩ := h
    obtain ⟨c', e1, e2, e3⟩ := move_flat (π₀ := B.per b) h₃ ⟨by omega, k3⟩ f1 (hD.flat C hC hh) hL hL₀ ⟨k1, k2⟩ (by rw [hD.ext]; exact hB.slope) (by rw [f2]; exact hd) hDE (by rw [hD.ext]; exact h) ⟨hb.1, by rw [f3]; exact hb.2⟩ (by omega) calm.2 yes
      (by rw [f2]; exact hΦ) (by rw [f2]; exact hw) (by unfold Φ; rw [f2])
    refine ⟨⟨c', d, e1, hd, by rw [← hD.ext]; exact e2⟩, e3.trans ?_⟩
    rw [f3]
    have e : flatNeed ((B.flat C).slab B.φ d) ((B.flat C).Z ((B.flat C).last D)) ((B.flat C).R ((B.flat C).last D)) = flatNeed ((B.flat C).slab B.φ 0) ((B.flat C).Z ((B.flat C).last D)) ((B.flat C).R ((B.flat C).last D)) := rfl
    rw [e]
    split_ifs
    · generalize flatNeed ((B.flat C).slab B.φ 0) ((B.flat C).Z ((B.flat C).last D)) ((B.flat C).R ((B.flat C).last D)) + 1 = q
      have a1 := Nat.mul_le_mul_right q (hPn.trans k4)
      rw [Nat.mul_add, Nat.mul_one]
      have a2 := Nat.mul_le_mul_right q (show B.κ' ≤ P₄.unit (B.W.n + B.K * ((B.W.n + 1) * B.H)) B.κ' * (B.K + 1) + 3 * Log.price.1.unit B.N 0 + B.κ' + 3 * B.K + 4 by omega)
      omega
    · rw [Nat.add_zero, Nat.mul_one]; omega
  · obtain ⟨f1, f2, f4, f3, f5⟩ := hB.high C hC hh
    obtain ⟨cs, rfl, h⟩ := h
    obtain ⟨cs', e1, e2, e3⟩ := move_high (H := B.H) (f := f) h₄ f1 (hD.high C hC hh) (ht hh) hL ⟨k1.trans k3, k2.trans k3⟩ hDE h ⟨hb.1, by rw [f3]; exact hb.2⟩ (by omega) (calm.1 hh) (by rw [f2]; exact hΦ) (by rw [f2]; exact hw) (fun s => hB.few C hC s D) (hf hh)
    refine ⟨⟨cs', e1, e2⟩, e3.trans ?_⟩
    generalize (if (x.kit.turned C).isSome then ((x.kit.stand C).map f).sum else 0) = q
    have a1 := Nat.mul_le_mul_right (1 + q) (show P₄.unit (B.W.n + B.K * ((B.W.n + 1) * B.H)) B.κ' * (B.K + 1) + 3 * Log.price.1.unit B.N 0 + 4 + 3 * B.K ≤ P₄.unit (B.W.n + B.K * ((B.W.n + 1) * B.H)) B.κ' * (B.K + 1) + 3 * Log.price.1.unit B.N 0 + B.κ' + 3 * B.K + 4 by omega)
    have a2 := Nat.mul_le_mul_left (3 * B.K) (show 1 ≤ 1 + q by omega)
    have := Nat.add_mul (P₄.unit (B.W.n + B.K * ((B.W.n + 1) * B.H)) B.κ' * (B.K + 1) + 3 * Log.price.1.unit B.N 0 + 4) (3 * B.K) (1 + q)
    omega

/-! ### A new family -/

/-- **B5, R5 for a new family** at the present date `D`; `G`: the changes that the term has got. -/
theorem item_set {P₅ P₆ P₂ : Price} (h₅ : ReweighGood P₅) (h₆ : JointGood P₆) (h₂ : TableGood Table.Is P₂) (hB : B.Ok g P) (hD : B.Desk g x D) (hDE : B.u ≤ D ∧ D ≤ B.E) (hC : C ∈ g.terms) (hL : B.Lends x π) (hL' : B.Lends x D) (hper : B.per (2 * D + 1) = D)
    (h : B.ItemIs true π a (2 * D) C i) (ha : B.u ≤ a / 2) (hw : SameOn C.dom B.φ (wts B.φ B.Λ C.dom.r₁ π) (B.Φ C (2 * D))) {o t : ℕ} {T : Table (List Shift)} {G : List Shift} (hT : (T.get ((C.name - o : ℕ) : ℤ)).val.getD [] = G ∧ (T.get ((C.name - o : ℕ) : ℤ)).cost ≤ t)
    (hG : ∀ i y, (full B.φ.n₀ B.φ.n₁ C.dom.r₁ C.dom.r₂).Feas i y → B.Φ C (2 * D + 1) i y = B.Φ C (2 * D) i y + nameLine (localOf B.φ.lo C.dom.r₁ C.dom.r₂ (named B.φ.n₀ B.φ.n₁ G)) i y) :
    B.ItemIs true π a (2 * D + 1) C (setItemT x π D o T C i).val ∧
      (setItemT x π D o T C i).cost ≤ t + (B.κ₀ + (B.K + 1) * (P₅.unit B.W.n B.κ' + P₆.unit B.W.n B.κ' + 3 * P₂.unit B.W.n 0 + 3 * Log.price.1.unit B.N 0 + 4) + 2) * (unitsOf G + 1) := by
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hB.price
  have sp := hB.span
  have sl := hB.slope
  obtain ⟨l1, l2, l3, l4⟩ := localT_spec (r₁ := C.dom.r₁) (r₂ := C.dom.r₂) (n₀ := B.φ.n₀) (n₁ := B.φ.n₁) (lo := B.φ.lo) hL.right.low G
  set V := localOf B.φ.lo C.dom.r₁ C.dom.r₂ (named B.φ.n₀ B.φ.n₁ G) with eV
  have lG := length_units G
  have c1 : (B.κ₀ + 1) * G.length ≤ (B.κ₀ + 1) * unitsOf G := Nat.mul_le_mul_left _ lG
  have nn := hL.right.names
  by_cases v0 : V = []
  · have e1 : (setItemT x π D o T C i).val = i := by simp only [setItemT, val_bind, hT.1, nn.1, nn.2, l1, v0, val_pure]
    have e2 : (setItemT x π D o T C i).cost = (T.get ((C.name - o : ℕ) : ℤ)).cost + (localT x.q.low C.dom.r₁ C.dom.r₂ B.φ.n₀ B.φ.n₁ G).cost := by simp only [setItemT, cost_bind, val_bind, hT.1, nn.1, nn.2, l1, v0, cost_pure, Nat.add_zero]
    rw [e1, e2]
    refine ⟨h.wait hB hC ha (by omega) fun _ => ⟨⟨fun _ γ _ j hj => by omega, fun v v1 v2 => by omega⟩, fun k q1 q2 i' y f => ?_⟩, ?_⟩
    · rw [show k = 2 * D + 1 by omega, hG i' y f, v0]
      show _ + 0 = _
      rw [add_zero]
    · have := hT.2
      have a1 := Nat.mul_le_mul_right (unitsOf G + 1) (show B.κ₀ + 2 ≤ B.κ₀ + (B.K + 1) * (P₅.unit B.W.n B.κ' + P₆.unit B.W.n B.κ' + 3 * P₂.unit B.W.n 0 + 3 * Log.price.1.unit B.N 0 + 4) + 2 by omega)
      have a2 : (B.κ₀ + 2) * (unitsOf G + 1) = (B.κ₀ + 1) * unitsOf G + 1 + (unitsOf G + B.κ₀ + 1) := by ring
      omega
  · obtain ⟨v, V', eVV⟩ := List.exists_cons_of_ne_nil v0
    have e1 : (setItemT x π D o T C i).val = (feedItemT x π D C V i).val := by simp only [setItemT, val_bind, hT.1, nn.1, nn.2, l1, eVV]
    have e2 : (setItemT x π D o T C i).cost = (T.get ((C.name - o : ℕ) : ℤ)).cost + ((localT x.q.low C.dom.r₁ C.dom.r₂ B.φ.n₀ B.φ.n₁ G).cost + (feedItemT x π D C V i).cost) := by simp only [setItemT, cost_bind, val_bind, hT.1, nn.1, nn.2, l1, eVV]
    rw [e1, e2]
    have tot : ∀ c, c ≤ (B.K + 1) * ((P₅.unit B.W.n B.κ' + P₆.unit B.W.n B.κ' + 3 * P₂.unit B.W.n 0 + 3 * Log.price.1.unit B.N 0 + 4) * (unitsOf G + 1)) →
        (T.get ((C.name - o : ℕ) : ℤ)).cost + ((localT x.q.low C.dom.r₁ C.dom.r₂ B.φ.n₀ B.φ.n₁ G).cost + c) ≤ t + (B.κ₀ + (B.K + 1) * (P₅.unit B.W.n B.κ' + P₆.unit B.W.n B.κ' + 3 * P₂.unit B.W.n 0 + 3 * Log.price.1.unit B.N 0 + 4) + 2) * (unitsOf G + 1) := fun c hc => by
      have := hT.2
      rw [← Nat.mul_assoc] at hc
      generalize (B.K + 1) * (P₅.unit B.W.n B.κ' + P₆.unit B.W.n B.κ' + 3 * P₂.unit B.W.n 0 + 3 * Log.price.1.unit B.N 0 + 4) = q at *
      have : (B.κ₀ + q + 2) * (unitsOf G + 1) = (B.κ₀ + 1) * unitsOf G + 1 + q * (unitsOf G + 1) + (unitsOf G + B.κ₀ + 1) := by ring
      omega
    have hw' : SameOn C.dom B.φ (B.Φ C (2 * D + 1)) (wts B.φ B.Λ C.dom.r₁ D) := fun i y _ => by unfold Φ; rw [hper]
    unfold ItemIs at h ⊢
    cases hh : B.hi C <;> simp only [hh, if_true, if_false, Bool.false_eq_true] at h ⊢
    · obtain ⟨f1, f2, f3⟩ := hB.flat C hC hh
      obtain ⟨c, d, rfl, hd, h⟩ := h
      obtain ⟨c', e3, e4, e5⟩ := feed_flat (V := V) h₆ f1 (hD.flat C hC hh) hL' (by omega) (k2.trans k3) h (by omega) hL (by rw [f2]; exact hw) (by rw [f2]; exact hw') l4 (by rw [f2]; exact hG)
      refine ⟨⟨c', d, e3, hd, e4⟩, tot _ (e5.trans ?_)⟩
      have a1 := Nat.mul_le_mul_left (P₆.unit B.W.n B.κ') (show V.length + 1 ≤ unitsOf G + 1 from Nat.succ_le_succ ((length_units V).trans l3))
      have q1 : 1 ≤ unitsOf G + 1 := by omega
      generalize unitsOf G + 1 = q at *
      have a2 := Nat.mul_le_mul_left (3 * Log.price.1.unit B.N 0) q1
      have a3 : P₆.unit B.W.n B.κ' * q + 3 * Log.price.1.unit B.N 0 * q ≤ (P₅.unit B.W.n B.κ' + P₆.unit B.W.n B.κ' + 3 * P₂.unit B.W.n 0 + 3 * Log.price.1.unit B.N 0 + 4) * q := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have a4 := Nat.le_mul_of_pos_left ((P₅.unit B.W.n B.κ' + P₆.unit B.W.n B.κ' + 3 * P₂.unit B.W.n 0 + 3 * Log.price.1.unit B.N 0 + 4) * q) (show 0 < B.K + 1 by omega)
      omega
    · obtain ⟨f1, f2, f4, f3, f5⟩ := hB.high C hC hh
      obtain ⟨cs, rfl, h⟩ := h
      obtain ⟨cs', e3, e4, e5⟩ := feed_high (V := V) h₅ h₂ f1 (hD.high C hC hh) hL hL' (by omega) ⟨k1.trans k3, k2.trans k3⟩ h (by rw [f3]; exact hDE.1) (by omega) (by rw [f2]; exact hw) (by rw [f2]; exact hw') l4 (by rw [f2]; exact hG)
      refine ⟨⟨cs', e3, e4⟩, tot _ (e5.trans ?_)⟩
      have a1 := Nat.mul_le_mul_left (P₅.unit B.W.n B.κ' + 3 * P₂.unit B.W.n 0 + 2) (show unitsOf V + 1 ≤ unitsOf G + 1 from Nat.succ_le_succ l3)
      have q1 : 1 ≤ unitsOf G + 1 := by omega
      generalize unitsOf G + 1 = q at *
      have a2 := Nat.mul_le_mul_left (3 * Log.price.1.unit B.N 0 + 2) q1
      have a3 : (P₅.unit B.W.n B.κ' + 3 * P₂.unit B.W.n 0 + 2) * (unitsOf V + 1) + 3 * Log.price.1.unit B.N 0 + 2 ≤ (P₅.unit B.W.n B.κ' + P₆.unit B.W.n B.κ' + 3 * P₂.unit B.W.n 0 + 3 * Log.price.1.unit B.N 0 + 4) * q := by
        have : (P₅.unit B.W.n B.κ' + 3 * P₂.unit B.W.n 0 + 2) * q + (3 * Log.price.1.unit B.N 0 + 2) * q ≤ (P₅.unit B.W.n B.κ' + P₆.unit B.W.n B.κ' + 3 * P₂.unit B.W.n 0 + 3 * Log.price.1.unit B.N 0 + 4) * q := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      have a4 := Nat.mul_le_mul f5 a3
      have a5 : (B.K + 1) * ((P₅.unit B.W.n B.κ' + P₆.unit B.W.n B.κ' + 3 * P₂.unit B.W.n 0 + 3 * Log.price.1.unit B.N 0 + 4) * q) = B.K * ((P₅.unit B.W.n B.κ' + P₆.unit B.W.n B.κ' + 3 * P₂.unit B.W.n 0 + 3 * Log.price.1.unit B.N 0 + 4) * q) + (P₅.unit B.W.n B.κ' + P₆.unit B.W.n B.κ' + 3 * P₂.unit B.W.n 0 + 3 * Log.price.1.unit B.N 0 + 4) * q := by ring
      have a6 : 1 ≤ (P₅.unit B.W.n B.κ' + P₆.unit B.W.n B.κ' + 3 * P₂.unit B.W.n 0 + 3 * Log.price.1.unit B.N 0 + 4) * q := Nat.mul_pos (by omega) q1
      omega

end Lab

end RangeLIS.Curve.Quest
