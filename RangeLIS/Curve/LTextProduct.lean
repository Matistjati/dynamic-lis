import RangeLIS.Curve.LTextLists

/-!
# The text word for word, §9: **`lem_product_patch`** (lem:product-patch, Products)

**Paper:** `lem:product-patch`.

`ω_i(s)` is an ordered family, with first rows `λ_i`; `σ(s,z)` are ordered scores, with first columns `ζ(s)`; `g_i(z) = max_s (ω_i(s) + σ(s,z))`.  "Row `s` can be used for `(i,z)` if `λ_i ≤ s` and `ζ(s) ≤ z`": `Prod.Uses`.  The library has this lemma for `ζ(s) = s` (`Path.prod`); here `ζ` is any function that does not decrease.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open RangeLIS.BelowHalf.Meet (Mat Boxed)

/-- The rows `r₀ … r₁`, the inputs `i₀ … i₁` with their first rows, and the first columns of the rows. -/
structure Prod where
  (r₀ r₁ i₀ i₁ : ℤ)
  first : ℤ → ℤ
  zeta : ℤ → ℤ

namespace Prod

variable (P : Prod)

/-- `s` is a row of the input `i`. -/
def Has (i s : ℤ) : Prop := (P.i₀ ≤ i ∧ i ≤ P.i₁) ∧ (P.r₀ ≤ s ∧ s ≤ P.r₁) ∧ P.first i ≤ s

/-- The row `s` can be used for `(i, z)`. -/
def Uses (i z s : ℤ) : Prop := P.Has i s ∧ P.zeta s ≤ z

/-- The pair `(i, z)` is feasible. -/
def Feas (i z : ℤ) : Prop := ∃ s, P.Uses i z s

/-- `λ_i` and `ζ` do not decrease. -/
structure Mono : Prop where
  first : ∀ i i', i ≤ i' → P.first i ≤ P.first i'
  zeta : ∀ s s', s ≤ s' → P.zeta s ≤ P.zeta s'

/-- (eq:inputs): an ordered family. -/
def Family (ω : Mat) : Prop := ∀ i i' s s', i ≤ i' → s ≤ s' → P.Has i s → P.Has i' s → P.Has i s' → P.Has i' s' → ω i s' + ω i' s ≤ ω i s + ω i' s'

/-- (eq:crossing): ordered scores. -/
def Scores (σ : Mat) : Prop := ∀ s s' z z', s ≤ s' → z ≤ z' → (P.r₀ ≤ s ∧ s' ≤ P.r₁) → P.zeta s' ≤ z → σ s z' + σ s' z ≤ σ s z + σ s' z'

/-- `s` is a best row of `(i, z)`. -/
def Best (ω σ : Mat) (i z s : ℤ) : Prop := P.Uses i z s ∧ ∀ s', P.Uses i z s' → ω i s' + σ s' z ≤ ω i s + σ s z

/-- `g_i(z)`. -/
def Max (ω σ g : Mat) : Prop := ∀ i z, P.Feas i z → IsGreatest {v | ∃ s, P.Uses i z s ∧ ω i s + σ s z = v} (g i z)

variable {P} {ω σ g : Mat}

theorem Max.best (h : P.Max ω σ g) {i z : ℤ} (f : P.Feas i z) : ∃ s, P.Best ω σ i z s := by
  obtain ⟨⟨s, u, e⟩, m⟩ := h i z f
  exact ⟨s, u, fun s' u' => by have := m ⟨s', u', rfl⟩; omega⟩

theorem Max.eq (h : P.Max ω σ g) {i z s : ℤ} (b : P.Best ω σ i z s) : g i z = ω i s + σ s z := by
  obtain ⟨⟨s', u, e⟩, m⟩ := h i z ⟨s, b.1⟩
  have h1 := m ⟨s, b.1, rfl⟩
  have h2 := b.2 s' u
  omega

theorem Max.le (h : P.Max ω σ g) {i z s : ℤ} (u : P.Uses i z s) : ω i s + σ s z ≤ g i z := (h i z ⟨s, u⟩).2 ⟨s, u, rfl⟩

/-- (eq:exchange): "If `z ≤ z'`, then `s'` can be used for `(i,z)` and `s` for `(i',z')`"; "the two sums do not become smaller together if `s` and `s'` are exchanged". -/
theorem exchange (m : P.Mono) (hω : P.Family ω) (hσ : P.Scores σ) {i i' z z' s s' : ℤ} (hi : i ≤ i') (hz : z ≤ z') (hs : s' < s) (u : P.Uses i z s) (u' : P.Uses i' z' s') :
    P.Uses i z s' ∧ P.Uses i' z' s ∧ (ω i s + σ s z) + (ω i' s' + σ s' z') ≤ (ω i s' + σ s' z) + (ω i' s + σ s z') := by
  obtain ⟨⟨a1, a2, a3⟩, a4⟩ := u
  obtain ⟨⟨b1, b2, b3⟩, b4⟩ := u'
  have f := m.first i i' hi
  have ze := m.zeta s' s hs.le
  have h1 : P.Has i s' := ⟨a1, b2, by omega⟩
  have h2 : P.Has i' s := ⟨b1, a2, by omega⟩
  have e1 := hω i i' s' s hi hs.le h1 ⟨b1, b2, b3⟩ ⟨a1, a2, a3⟩ h2
  have e2 := hσ s' s z z' hs.le hz ⟨b2.1, a2.2⟩ a4
  exact ⟨⟨h1, by omega⟩, ⟨h2, by omega⟩, by omega⟩

/-- The best rows of a pair are between the least one of an earlier pair and the greatest one of a later pair. -/
theorem least_mono (m : P.Mono) (hω : P.Family ω) (hσ : P.Scores σ) {i i' z z' s s' : ℤ} (hi : i ≤ i') (hz : z ≤ z') (b : IsLeast {s | P.Best ω σ i z s} s) (b' : P.Best ω σ i' z' s') : s ≤ s' := by
  by_contra c
  obtain ⟨u1, u2, e⟩ := exchange m hω hσ hi hz (not_le.1 c) b.1.1 b'.1
  have h2 := b'.2 s u2
  have : P.Best ω σ i z s' := ⟨u1, fun t ht => by have := b.1.2 t ht; omega⟩
  exact c (b.2 this)

theorem greatest_mono (m : P.Mono) (hω : P.Family ω) (hσ : P.Scores σ) {i i' z z' s s' : ℤ} (hi : i ≤ i') (hz : z ≤ z') (b : P.Best ω σ i z s) (b' : IsGreatest {s | P.Best ω σ i' z' s} s') : s ≤ s' := by
  by_contra c
  obtain ⟨u1, u2, e⟩ := exchange m hω hσ hi hz (not_le.1 c) b.1 b'.1.1
  have h1 := b.2 s' u1
  have : P.Best ω σ i' z' s := ⟨u2, fun t ht => by have := b'.1.2 t ht; omega⟩
  exact c (b'.2 this)

theorem exists_ends (h : P.Max ω σ g) {i z : ℤ} (f : P.Feas i z) : (∃ s, IsLeast {s | P.Best ω σ i z s} s) ∧ ∃ s, IsGreatest {s | P.Best ω σ i z s} s := by
  have ne := h.best f
  obtain ⟨a, a1, a2⟩ := Int.exists_least_of_bdd ⟨P.r₀, fun s hs => hs.1.1.2.1.1⟩ ne
  obtain ⟨b, b1, b2⟩ := Int.exists_greatest_of_bdd ⟨P.r₁, fun s hs => hs.1.1.2.1.2⟩ ne
  exact ⟨⟨a, a1, fun s hs => a2 s hs⟩, ⟨b, b1, fun s hs => b2 s hs⟩⟩

end Prod

open Prod

variable {P : Prod}

/-- **One patch of one factor.**  `U i z s`: the sum at the row `s` uses the patch. -/
theorem patch_core (m : P.Mono) {ω σ ω' σ' g g' : Mat} (hg : P.Max ω σ g) (hg' : P.Max ω' σ' g') (hω : P.Family ω') (hσ : P.Scores σ') {U : ℤ → ℤ → ℤ → Prop}
    (gain : ∀ i z s, P.Uses i z s → (U i z s → ω' i s + σ' s z = ω i s + σ s z + 1) ∧ (¬U i z s → ω' i s + σ' s z = ω i s + σ s z))
    (conv : ∀ i z s i' z' s', P.Uses i z s → P.Uses i' z' s' → U i z s → U i' z' s' → i ≤ i' → z ≤ z' → s ≤ s' → ∀ i'' z'', i ≤ i'' → i'' ≤ i' → z ≤ z'' → z'' ≤ z' →
      P.Feas i'' z'' ∧ ∀ t, s ≤ t → t ≤ s' → P.Uses i'' z'' t → U i'' z'' t) :
    ∃ B, Boxed B ∧ (∀ i z, B i z → P.Feas i z) ∧ ∀ i z, P.Feas i z → (B i z → g' i z = g i z + 1) ∧ (¬B i z → g' i z = g i z) := by
  classical
  -- `g` changes exactly if all best rows of the higher state use the patch
  have two : ∀ i z, P.Feas i z → g' i z = g i z ∨ g' i z = g i z + 1 := fun i z f => by
    obtain ⟨s, b⟩ := hg.best f
    obtain ⟨t, c⟩ := hg'.best f
    have e1 := hg.eq b; have e2 := hg'.eq c; have l1 := hg'.le b.1; have l2 := hg.le c.1
    have p1 := gain i z s b.1; have p2 := gain i z t c.1
    by_cases x : U i z s <;> by_cases y : U i z t <;> simp only [x, y, true_implies, not_true_eq_false, false_implies, not_false_eq_true, and_true, true_and] at p1 p2 <;> omega
  have all : ∀ i z, P.Feas i z → (g' i z = g i z + 1 ↔ ∀ s, P.Best ω' σ' i z s → U i z s) := fun i z f => by
    constructor
    · intro e s b
      by_contra n
      have := (gain i z s b.1).2 n; have := hg'.eq b; have := hg.le b.1; omega
    · intro a
      rcases two i z f with e | e
      · exfalso
        obtain ⟨s, b⟩ := hg.best f
        have e1 := hg.eq b; have l1 := hg'.le b.1
        have b' : P.Best ω' σ' i z s := by
          refine ⟨b.1, fun t ht => ?_⟩
          have := hg'.le ht
          by_cases x : U i z s
          · have := (gain i z s b.1).1 x; omega
          · have := (gain i z s b.1).2 x; omega
        have := (gain i z s b.1).1 (a s b'); have := hg'.eq b'; omega
      · exact e
  refine ⟨fun i z => P.Feas i z ∧ g' i z = g i z + 1, ?_, fun i z h => h.1, fun i z f => ⟨fun h => h.2, fun h => (two i z f).resolve_right fun e => h ⟨f, e⟩⟩⟩
  intro i i' z z' i'' z'' ⟨f, h⟩ ⟨f', h'⟩ i1 i2 z1 z2
  obtain ⟨s, b⟩ := (exists_ends hg' f).1
  obtain ⟨s', b'⟩ := (exists_ends hg' f').2
  obtain ⟨f'', u⟩ := conv i z s i' z' s' b.1.1 b'.1.1 ((all i z f).1 h s b.1) ((all i' z' f').1 h' s' b'.1) (i1.trans i2) (z1.trans z2) (least_mono m hω hσ (i1.trans i2) (z1.trans z2) b b'.1) i'' z'' i1 i2 z1 z2
  exact ⟨f'', (all i'' z'' f'').2 fun t ht => u t (least_mono m hω hσ i1 z1 b ht) (greatest_mono m hω hσ i2 z2 ht b') ht.1⟩

/-- **lem:product-patch (Products).**  "Let `ω_i(s)` be an ordered family and `σ(s,z)` ordered scores, and let `g_i(z) = max_s (ω_i(s) + σ(s,z))`.  Then `g` is ordered in `(i,z)`, and the least and the greatest best row do not decrease along an ordered list of pairs `(i,z)`.  If one of the two factors changes by a patch and both states are ordered, then `g` changes by a patch of the same sign."

"Here a patch of the family is a set of pairs `(i,s)` with `s ≥ λ_i` that satisfies (eq:mask), and `λ_i` and `ζ` stay fixed."  The higher state is `ω'`, `σ'`, `g'`; a negative patch is the same read backwards.  Only the higher state must be ordered. -/
theorem lem_product_patch (m : P.Mono) {ω σ g : Mat} (hω : P.Family ω) (hσ : P.Scores σ) (hg : P.Max ω σ g) :
    (∀ i i' z z', i ≤ i' → z ≤ z' → P.Feas i z → P.Feas i' z → P.Feas i z' ∧ P.Feas i' z' ∧ g i z' + g i' z ≤ g i z + g i' z') ∧
    (∀ i i' z z' s s', i ≤ i' → z ≤ z' → (IsLeast {s | P.Best ω σ i z s} s → IsLeast {s | P.Best ω σ i' z' s} s' → s ≤ s') ∧ (IsGreatest {s | P.Best ω σ i z s} s → IsGreatest {s | P.Best ω σ i' z' s} s' → s ≤ s')) ∧
    (∀ ω₀ g₀ A, P.Max ω₀ σ g₀ → Boxed A → (∀ i s, A i s → P.Has i s) → (∀ i s, P.Has i s → (A i s → ω i s = ω₀ i s + 1) ∧ (¬A i s → ω i s = ω₀ i s)) →
      ∃ B, Boxed B ∧ (∀ i z, B i z → P.Feas i z) ∧ ∀ i z, P.Feas i z → (B i z → g i z = g₀ i z + 1) ∧ (¬B i z → g i z = g₀ i z)) ∧
    (∀ σ₀ g₀ A, P.Max ω σ₀ g₀ → Boxed A → (∀ s z, A s z → (P.r₀ ≤ s ∧ s ≤ P.r₁) ∧ P.zeta s ≤ z) → (∀ s z, P.zeta s ≤ z → (A s z → σ s z = σ₀ s z + 1) ∧ (¬A s z → σ s z = σ₀ s z)) →
      ∃ B, Boxed B ∧ (∀ i z, B i z → P.Feas i z) ∧ ∀ i z, P.Feas i z → (B i z → g i z = g₀ i z + 1) ∧ (¬B i z → g i z = g₀ i z)) := by
  refine ⟨fun i i' z z' hi hz f f' => ?_, fun i i' z z' s s' hi hz => ⟨fun b b' => least_mono m hω hσ hi hz b b'.1, fun b b' => greatest_mono m hω hσ hi hz b.1 b'⟩, fun ω₀ g₀ A h0 hA sub h => ?_, fun σ₀ g₀ A h0 hA sub h => ?_⟩
  · have f1 : P.Feas i z' := by obtain ⟨s, a, b⟩ := f; exact ⟨s, a, b.trans hz⟩
    have f2 : P.Feas i' z' := by obtain ⟨s, a, b⟩ := f'; exact ⟨s, a, b.trans hz⟩
    refine ⟨f1, f2, ?_⟩
    obtain ⟨s, b⟩ := hg.best f1
    obtain ⟨s', b'⟩ := hg.best f'
    rw [hg.eq b, hg.eq b']
    obtain ⟨⟨a1, a2, a3⟩, a4⟩ := b.1
    obtain ⟨⟨b1, b2, b3⟩, b4⟩ := b'.1
    have := m.first i i' hi
    rcases le_or_gt s s' with c | c
    · have ze := m.zeta s s' c
      have l1 := hg.le (i := i) (z := z) (s := s) ⟨⟨a1, a2, a3⟩, by omega⟩
      have l2 := hg.le (i := i') (z := z') (s := s') ⟨⟨b1, b2, b3⟩, by omega⟩
      have := hσ s s' z z' c hz ⟨a2.1, b2.2⟩ b4
      omega
    · have h1 : P.Has i s' := ⟨a1, b2, by omega⟩
      have h2 : P.Has i' s := ⟨b1, a2, by omega⟩
      have l1 := hg.le (i := i) (z := z) (s := s') ⟨h1, b4⟩
      have l2 := hg.le (i := i') (z := z') (s := s) ⟨h2, a4⟩
      have := hω i i' s' s hi c.le h1 ⟨b1, b2, b3⟩ ⟨a1, a2, a3⟩ h2
      omega
  · refine patch_core m h0 hg hω hσ (U := fun i _ s => A i s) (fun i z s u => ⟨fun a => by have := (h i s u.1).1 a; omega, fun a => by have := (h i s u.1).2 a; omega⟩) ?_
    intro i z s i' z' s' u u' a a' _ _ hs i'' z'' i1 i2 z1 z2
    have k := sub _ _ (hA _ _ _ _ i' s a a' (i1.trans i2) le_rfl le_rfl hs)
    have := m.first i'' i' i2
    exact ⟨⟨s, ⟨⟨by have := u.1.1.1; omega, by have := u'.1.1.2; omega⟩, u.1.2.1, by have := k.2.2; omega⟩, u.2.trans z1⟩, fun t t1 t2 _ => hA _ _ _ _ i'' t a a' i1 i2 t1 t2⟩
  · refine patch_core m h0 hg hω hσ (U := fun _ z s => A s z) (fun i z s u => ⟨fun a => by have := (h s z u.2).1 a; omega, fun a => by have := (h s z u.2).2 a; omega⟩) ?_
    intro i z s i' z' s' u u' a a' _ _ hs i'' z'' i1 i2 z1 z2
    have k := sub _ _ (hA _ _ _ _ s' z a a' hs le_rfl le_rfl (z1.trans z2))
    have := m.first i'' i' i2
    exact ⟨⟨s', ⟨⟨by have := u.1.1.1; omega, by have := u'.1.1.2; omega⟩, u'.1.2.1, by have := u'.1.2.2; omega⟩, k.2.trans z1⟩, fun t t1 t2 _ => hA _ _ _ _ t z'' a a' t1 t2 z1 z2⟩

end RangeLIS.Curve.Text
