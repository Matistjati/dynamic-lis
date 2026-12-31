import RangeLIS.Short.SteepProduct

/-!
# The short proof, §11.2 "When a change is constant on a box": **lem:hull** and **lem:refusal**

"Let `F°_i` and `F_i` be ordered families of weights, `σ°` and `σ` ordered scores with the same rows, and `g°_i(z)` and `g_i(z)` the maxima of `F°_i + σ°(·,z)` and `F_i + σ(·,z)`. … For a box `[i₁,i₂] × [z₁,z₂]` the *hull* `W` is the interval from the least best row at its first corner to that at its last corner, at the present date. The *old hull* `W°` is the same at the old date."

| text | here |
|---|---|
| the two dates | `Product X F° σ° g°`, `Product X F σ g` |
| the box | `b : Box` with `b.In X.both`; names `b.r₁ … b.r₂`, columns `b.c₁ … b.c₂` |
| `W = [w₁,w₂]` | `Hull X F σ g b w₁ w₂` |
| "the maximum over the rows of `𝒳` alone has changed by a constant `ξ'`" | `Within … 𝒳 = [l,h]`: the maxima `m°`, `m` over the rows `l … h` alone |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed Edit Top Wins)

variable {X : Axis} {F F' σ σ' g g' : Mat} {i i' z z' s s' : ℤ} {b : Box}

/-- The *hull* of a box is `w₁ … w₂`: the least best rows at its first and at its last corner. -/
structure Hull (X : Axis) (F σ g : Mat) (b : Box) (w₁ w₂ : ℤ) : Prop where
  fst : First X F σ g b.r₁ b.c₁ w₁
  lst : First X F σ g b.r₂ b.c₂ w₂

theorem has_of (hb : b.In X.both) (h : b.Has i z) : X.Has i z := feas_full.1 (hb.2 i z h)

theorem fst_has (hb : b.In X.both) : b.Has b.r₁ b.c₁ := ⟨⟨le_rfl, hb.1.1⟩, le_rfl, hb.1.2⟩

theorem lst_has (hb : b.In X.both) : b.Has b.r₂ b.c₂ := ⟨⟨hb.1.1, le_rfl⟩, hb.1.2, le_rfl⟩

variable {w₁ w₂ o₁ o₂ l h ξ ξ' : ℤ}

/-- **"For every pair of the box the least best row of a date lies in the hull of this date."** -/
theorem Hull.mem (H : Hull X F σ g b w₁ w₂) (P : Product X F σ g) (hb : b.In X.both) (p : b.Has i z) (f : First X F σ g i z s) : w₁ ≤ s ∧ s ≤ w₂ :=
  ⟨H.fst.le P (has_of hb (fst_has hb)) (has_of hb p) p.1.1 p.2.1 f.1, f.le P (has_of hb p) (has_of hb (lst_has hb)) p.1.2 p.2.2 H.lst.1⟩

theorem Hull.le (H : Hull X F σ g b w₁ w₂) (P : Product X F σ g) (hb : b.In X.both) : w₁ ≤ w₂ := (H.mem P hb (fst_has hb) H.fst).2

theorem Hull.rows (H : Hull X F σ g b w₁ w₂) : X.r₀ ≤ w₁ ∧ w₂ ≤ X.r₁ := ⟨(best_iff.1 H.fst.1).1.1.1, (best_iff.1 H.lst.1).1.1.2⟩

theorem exists_hull (P : Product X F σ g) (hb : b.In X.both) : ∃ w₁ w₂, Hull X F σ g b w₁ w₂ := by
  obtain ⟨w₁, h₁⟩ := P.first (has_of hb (fst_has hb))
  obtain ⟨w₂, h₂⟩ := P.first (has_of hb (lst_has hb))
  exact ⟨w₁, w₂, h₁, h₂⟩

/-- `m i z` is the maximum over the rows `l … h` alone, on the box. -/
def Within (F σ : Mat) (b : Box) (l h : ℤ) (m : Mat) : Prop := ∀ i z, b.Has i z → IsGreatest {v | ∃ s, (l ≤ s ∧ s ≤ h) ∧ F i s + σ s z = v} (m i z)

/-- **lem:hull (Hull test).**  "Let `𝒳` be an interval of rows that contains the hull `W` of a box. Suppose that on the box the maximum over the rows of `𝒳` alone has changed by a constant `ξ'`, and that `Δg` has the same value `ξ` at the first and at the last corner. If (a) `ξ = ξ'`, or (b) `𝒳 ∩ W° = ∅`, then `Δg = ξ` on the whole box."

The primed letters are the present date. -/
theorem lem_hull (P : Product X F σ g) (P' : Product X F' σ' g') (hb : b.In X.both) (O : Hull X F σ g b o₁ o₂) (W : Hull X F' σ' g' b w₁ w₂)
    (hX : X.r₀ ≤ l ∧ h ≤ X.r₁) (sub : l ≤ w₁ ∧ w₂ ≤ h) {m m' : Mat} (M : Within F σ b l h m) (M' : Within F' σ' b l h m') (cst : ∀ i z, b.Has i z → m' i z - m i z = ξ')
    (e₁ : g' b.r₁ b.c₁ - g b.r₁ b.c₁ = ξ) (e₂ : g' b.r₂ b.c₂ - g b.r₂ b.c₂ = ξ) (or : ξ = ξ' ∨ ∀ s, l ≤ s → s ≤ h → ¬(o₁ ≤ s ∧ s ≤ o₂)) :
    ∀ i z, b.Has i z → g' i z - g i z = ξ := by
  -- the present maximum is attained in `𝒳`; (eq:hull): `Δg = ξ' + u` with `u = m - g ≤ 0`
  have here : ∀ i z, b.Has i z → m' i z = g' i z := fun i z p => by
    obtain ⟨s, f⟩ := P'.first (has_of hb p)
    have q := W.mem P' hb p f
    have f := best_iff.1 f.1
    have a := (M' i z p).2 ⟨s, ⟨by omega, by omega⟩, rfl⟩
    obtain ⟨⟨t, t1, t2⟩, -⟩ := M' i z p
    have := P'.le (has_of hb p) (s := t) ⟨by omega, by omega⟩
    omega
  have eq : ∀ i z, b.Has i z → g' i z - g i z = ξ' + (m i z - g i z) := fun i z p => by have := cst i z p; have := here i z p; omega
  have low : ∀ i z, b.Has i z → m i z ≤ g i z := fun i z p => by
    obtain ⟨⟨t, t1, t2⟩, -⟩ := M i z p
    have := P.le (has_of hb p) (s := t) ⟨by omega, by omega⟩
    omega
  -- a row `t` against a later row `s`: the advantage of the later one does not fall along the box
  have gain : ∀ i z i' z' t s, b.Has i z → b.Has i' z' → i ≤ i' → z ≤ z' → t ≤ s → X.r₀ ≤ t → s ≤ X.r₁ → F i s + σ s z + (F i' t + σ t z') ≤ F i t + σ t z + (F i' s + σ s z') := fun i z i' z' t s p p' hi hz ts t0 s1 => by
    have a := has_of hb p
    have a' := has_of hb p'
    have := rising_full.1 P.family i i' t s a.1.1 hi a'.1.2 t0 ts s1
    have := rising_full.1 P.scores t s z z' t0 ts s1 a.2.1 hz a'.2.2
    omega
  have c₁ := fst_has hb
  have c₂ := lst_has hb
  intro i z p
  have E := eq i z p
  have E₁ := eq _ _ c₁
  have E₂ := eq _ _ c₂
  rcases or with or | or
  · -- (a): `u = 0` at both corners
    obtain ⟨⟨s₁, a1, a2⟩, -⟩ := M _ _ c₁
    obtain ⟨⟨s₂, b1, b2⟩, -⟩ := M _ _ c₂
    obtain ⟨s, f⟩ := P.hit (has_of hb p)
    have f := best_iff.1 f
    have L := low i z p
    suffices g i z ≤ m i z by omega
    rcases lt_or_ge s l with q | q
    · -- `s` is smaller than all rows of `𝒳`: the first corner
      have := gain _ _ i z s s₁ c₁ p p.1.1 p.2.1 (by omega) f.1.1.1 (by omega)
      have := P.le (has_of hb c₁) f.1.1
      have := (M i z p).2 ⟨s₁, a1, rfl⟩
      omega
    rcases lt_or_ge h s with q' | q'
    · have := gain i z _ _ s₂ s p c₂ p.1.2 p.2.2 (by omega) (by omega) f.1.1.2
      have := P.le (has_of hb c₂) f.1.1
      have := (M i z p).2 ⟨s₂, b1, rfl⟩
      omega
    · have := (M i z p).2 ⟨s, ⟨q, q'⟩, rfl⟩
      omega
  · -- (b): `u` is monotone
    have w := W.le P' hb
    have o := O.le P hb
    have side : h < o₁ ∨ o₂ < l := by
      by_contra c
      push Not at c
      exact or (max l o₁) (le_max_left _ _) (by omega) ⟨le_max_right _ _, by omega⟩
    have mono : ∀ i z i' z', b.Has i z → b.Has i' z' → i ≤ i' → z ≤ z' → (h < o₁ → m i' z' - g i' z' ≤ m i z - g i z) ∧ (o₂ < l → m i z - g i z ≤ m i' z' - g i' z') := fun i z i' z' p p' hi hz => by
      constructor
      · intro lt
        obtain ⟨s, f⟩ := P.first (has_of hb p)
        have q := O.mem P hb p f
        have f := best_iff.1 f.1
        obtain ⟨⟨t, t1, t2⟩, -⟩ := M i' z' p'
        have := gain i z i' z' t s p p' hi hz (by omega) (by omega) f.1.1.2
        have := P.le (has_of hb p') f.1.1
        have := (M i z p).2 ⟨t, t1, rfl⟩
        omega
      · intro lt
        obtain ⟨s, f⟩ := P.first (has_of hb p')
        have q := O.mem P hb p' f
        have f := best_iff.1 f.1
        obtain ⟨⟨t, t1, t2⟩, -⟩ := M i z p
        have := gain i z i' z' s t p p' hi hz (by omega) f.1.1.1 (by omega)
        have := P.le (has_of hb p) f.1.1
        have := (M i' z' p').2 ⟨t, t1, rfl⟩
        omega
    have m1 := mono _ _ i z c₁ p p.1.1 p.2.1
    have m2 := mono i z _ _ p c₂ p.1.2 p.2.2
    rcases side with lt | lt
    · have := m1.1 lt; have := m2.1 lt; omega
    · have := m1.2 lt; have := m2.2 lt; omega

/-- The box of the names of `b` and the rows `l … h`. -/
def onRows (b : Box) (l h : ℤ) : Box := ⟨b.r₁, b.r₂, l, h⟩
/-- The box of the rows `l … h` and the columns of `b`. -/
def rowsOn (b : Box) (l h : ℤ) : Box := ⟨l, h, b.c₁, b.c₂⟩

theorem exists_within (F σ : Mat) (b : Box) (lh : l ≤ h) : ∃ m, Within F σ b l h m := by
  refine ⟨fun i z => High.mx l h fun s => F i s + σ s z, fun i z _ => ⟨?_, ?_⟩⟩
  · obtain ⟨s, h1, h2, e⟩ := High.mx_mem (f := fun s => F i s + σ s z) lh
    exact ⟨s, ⟨h1, h2⟩, e.symm⟩
  · rintro v ⟨s, h1, rfl⟩
    exact High.le_mx (f := fun s => F i s + σ s z) h1.1 h1.2

/-- "The lemma is used as follows. … If `ΔF = ξ₁` on `[i₁,i₂] × 𝒳` and `Δσ = ξ₂` on `𝒳 × [z₁,z₂]`, the first condition holds with `ξ' = ξ₁ + ξ₂`." -/
theorem within_change {ξ₁ ξ₂ : ℤ} (hF : ∀ i s, (onRows b l h).Has i s → F' i s - F i s = ξ₁) (hσ : ∀ s z, (rowsOn b l h).Has s z → σ' s z - σ s z = ξ₂) {m m' : Mat} (M : Within F σ b l h m) (M' : Within F' σ' b l h m') :
    ∀ i z, b.Has i z → m' i z - m i z = ξ₁ + ξ₂ := fun i z p => by
  have e : ∀ s, l ≤ s ∧ s ≤ h → F' i s + σ' s z = F i s + σ s z + (ξ₁ + ξ₂) := fun s hs => by
    have := hF i s ⟨p.1, hs⟩
    have := hσ s z ⟨hs, p.2⟩
    omega
  obtain ⟨⟨s, s1, s2⟩, u⟩ := M i z p
  obtain ⟨⟨t, t1, t2⟩, u'⟩ := M' i z p
  have := u ⟨t, t1, rfl⟩
  have := u' ⟨s, s1, rfl⟩
  have := e s s1
  have := e t t1
  omega

/-- **The hull test as it is used**, with `𝒳 = W`.  `ξ₁`, `ξ₂` are what the helpers return. -/
theorem hull_test (P : Product X F σ g) (P' : Product X F' σ' g') (hb : b.In X.both) (O : Hull X F σ g b o₁ o₂) (W : Hull X F' σ' g' b w₁ w₂) {ξ₁ ξ₂ : ℤ}
    (hF : ∀ i s, (onRows b w₁ w₂).Has i s → F' i s - F i s = ξ₁) (hσ : ∀ s z, (rowsOn b w₁ w₂).Has s z → σ' s z - σ s z = ξ₂)
    (e₁ : g' b.r₁ b.c₁ - g b.r₁ b.c₁ = ξ) (e₂ : g' b.r₂ b.c₂ - g b.r₂ b.c₂ = ξ) (or : ξ = ξ₁ + ξ₂ ∨ w₂ < o₁ ∨ o₂ < w₁) : ∀ i z, b.Has i z → g' i z - g i z = ξ := by
  have lh := W.le P' hb
  obtain ⟨m, M⟩ := exists_within F σ b lh
  obtain ⟨m', M'⟩ := exists_within F' σ' b lh
  exact lem_hull P P' hb O W W.rows ⟨le_rfl, le_rfl⟩ M M' (within_change hF hσ M M') e₁ e₂ (or.imp_right fun q s s1 s2 => by omega)

/-- **lem:refusal (Refusals).**  "Suppose that `ΔF` is constant on `[i₁,i₂] × W` and on `[i₁,i₂] × W°`, that `Δσ` is constant on `W × [z₁,z₂]` and on `W° × [z₁,z₂]`, and that `Δg` is equal at both corners. Then (a) or (b) of lem:hull holds with `𝒳 = W`."

Only the first corner is used; that `Δg` is equal at both corners is not needed for this conclusion. -/
theorem lem_refusal (P : Product X F σ g) (P' : Product X F' σ' g') (hb : b.In X.both) (O : Hull X F σ g b o₁ o₂) (W : Hull X F' σ' g' b w₁ w₂) {ξ₁ ξ₂ η₁ η₂ : ℤ}
    (hF : ∀ i s, (onRows b w₁ w₂).Has i s → F' i s - F i s = ξ₁) (hF' : ∀ i s, (onRows b o₁ o₂).Has i s → F' i s - F i s = η₁)
    (hσ : ∀ s z, (rowsOn b w₁ w₂).Has s z → σ' s z - σ s z = ξ₂) (hσ' : ∀ s z, (rowsOn b o₁ o₂).Has s z → σ' s z - σ s z = η₂) :
    g' b.r₁ b.c₁ - g b.r₁ b.c₁ = ξ₁ + ξ₂ ∨ w₂ < o₁ ∨ o₂ < w₁ := by
  by_contra c
  push Not at c
  obtain ⟨c0, c1, c2⟩ := c
  have w := W.le P' hb
  have o := O.le P hb
  have p := fst_has hb
  -- a common row of the hulls
  have c3 : max w₁ o₁ ≤ w₂ := max_le w c1
  have c4 : max w₁ o₁ ≤ o₂ := max_le c2 o
  have a1 := hF b.r₁ (max w₁ o₁) ⟨p.1, le_max_left _ _, c3⟩
  have a2 := hF' b.r₁ (max w₁ o₁) ⟨p.1, le_max_right _ _, c4⟩
  have a3 := hσ (max w₁ o₁) b.c₁ ⟨⟨le_max_left _ _, c3⟩, p.2⟩
  have a4 := hσ' (max w₁ o₁) b.c₁ ⟨⟨le_max_right _ _, c4⟩, p.2⟩
  -- each best row at the other date
  have f := best_iff.1 W.fst.1
  have f' := best_iff.1 O.fst.1
  have := hF b.r₁ w₁ ⟨p.1, le_rfl, w⟩
  have := hσ w₁ b.c₁ ⟨⟨le_rfl, w⟩, p.2⟩
  have := hF' b.r₁ o₁ ⟨p.1, le_rfl, o⟩
  have := hσ' o₁ b.c₁ ⟨⟨le_rfl, o⟩, p.2⟩
  have := P.le (has_of hb p) f.1.1
  have := P'.le (has_of hb p) f'.1.1
  omega

end RangeLIS.Short
