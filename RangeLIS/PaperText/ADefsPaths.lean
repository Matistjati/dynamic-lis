import RangeLIS.PaperText.ADefs

set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Words side by side: paths, gains, edits, boxes (Section 12 of paper 1, Section 13 of paper 1)

* `concatW W k`        the word `w_1 w_2 ⋯ w_k`, where `W t` is `w_t`
* `IsPath k p x z`     `p = (p_0, …, p_k)` is a path from `x` to `z`: `x = p_0 ≤ p_1 ≤ ⋯ ≤ p_k = z`
* `pathVal W k p`      `val(p) = ∑_t T_t(p_{t-1}, p_t)`
* `IsOptPath W k x z p` "a path with the value `T_w(x, z)` is called *optimal*"
* `PathLE k p q`       `p ≤ q`: `p_t ≤ q_t` at every cut `t`
* `gain w z₀ z₁ ω x`   `g_T(x) = max (T(x, z) + ω(z))` over the `z ∈ [z₀, z₁]` with `z ≥ x` (eq:gain)
* `Edits d w w'`       `w'` arises from `w` by `d` edits: each inserts or deletes one height
* `Box`, `Box.Mem`     Definition "box": `X × Z` with `x₀ ≤ z₀`, `x₁ ≤ z₁`; its feasible pairs
* `OrderedBoxes`       an ordered list of boxes
* `breaks f a b`       the number of breaks of `f` on the interval `[a, b]`
-/

namespace RangeLIS.PaperText

/-- The concatenation `w_1 ⋯ w_k` of the words `W 1, …, W k`. -/
def concatW (W : ℕ → List ℕ) (k : ℕ) : List ℕ := (List.range k).flatMap fun t => W (t + 1)

/-- "A *path* from `x` to `z` is a sequence `p = (p_0, …, p_k)` of heights with
`x = p_0 ≤ p_1 ≤ ⋯ ≤ p_k = z`." We write `p t` for `p_t`; only `t ≤ k` counts. -/
structure IsPath (k : ℕ) (p : ℕ → ℕ) (x z : ℕ) : Prop where
  /-- the path starts at `x` -/
  start : p 0 = x
  /-- and ends at `z` -/
  stop : p k = z
  /-- it does not decrease; the step in the word `w_{t+1}` goes from cut `t` to cut `t + 1` -/
  mono : ∀ t < k, p t ≤ p (t + 1)

/-- `val(p) = ∑_{t=1}^k T_t(p_{t-1}, p_t)`; the summand `t` below is the one of the word `w_{t+1}`. -/
noncomputable def pathVal (W : ℕ → List ℕ) (k : ℕ) (p : ℕ → ℕ) : ℤ :=
  ∑ t ∈ Finset.range k, (transfer (W (t + 1)) (p t) (p (t + 1)) : ℤ)

/-- "`T_w(x, z)` is the largest value of a path from `x` to `z`, and a path with this value is called
*optimal*." -/
def IsOptPath (W : ℕ → List ℕ) (k x z : ℕ) (p : ℕ → ℕ) : Prop :=
  IsPath k p x z ∧ pathVal W k p = transfer (concatW W k) x z

/-- "For two paths we write `p ≤ q` if `p_t ≤ q_t` at every cut `t`." -/
def PathLE (k : ℕ) (p q : ℕ → ℕ) : Prop := ∀ t ≤ k, p t ≤ q t

/-- The maximum (eq:gain): `g_T(x) = max_{z ∈ Z, z ≥ x} (T(x, z) + ω(z))` with `Z = [z₀, z₁]`, for the
transfer `T` of the word `w`. For `x ≤ z₁` it is a maximum (`gain_isGreatest`). -/
noncomputable def gain (w : List ℕ) (z₀ z₁ : ℕ) (ω : ℕ → ℤ) (x : ℕ) : ℤ :=
  sSup {v | ∃ z, (z₀ ≤ z ∧ z ≤ z₁) ∧ x ≤ z ∧ (transfer w x z : ℤ) + ω z = v}

theorem gain_isGreatest {w : List ℕ} {z₀ z₁ : ℕ} {ω : ℕ → ℤ} {x : ℕ} (hz : z₀ ≤ z₁) (hx : x ≤ z₁) :
    IsGreatest {v | ∃ z, (z₀ ≤ z ∧ z ≤ z₁) ∧ x ≤ z ∧ (transfer w x z : ℤ) + ω z = v}
      (gain w z₀ z₁ ω x) := by
  obtain ⟨z, hz', hm⟩ := Finset.exists_max_image ((Finset.Icc z₀ z₁).filter (x ≤ ·))
    (fun z => (transfer w x z : ℤ) + ω z) ⟨z₁, by simp [hz, hx]⟩
  simp only [Finset.mem_filter, Finset.mem_Icc] at hz' hm
  have h : IsGreatest {v | ∃ z, (z₀ ≤ z ∧ z ≤ z₁) ∧ x ≤ z ∧ (transfer w x z : ℤ) + ω z = v}
      ((transfer w x z : ℤ) + ω z) :=
    ⟨⟨z, hz'.1, hz'.2, rfl⟩, by rintro v ⟨y, hy, hxy, rfl⟩; exact hm y ⟨hy, hxy⟩⟩
  rw [gain, h.csSup_eq]; exact h

/-- `Edits d w w'`: "The edits lead from the word of the snapshot to the present word in `d` steps, and
each step inserts or deletes one height"; "every intermediate state is a word again". -/
inductive Edits : ℕ → List ℕ → List ℕ → Prop
  /-- no edit -/
  | refl (w : List ℕ) : IsWord w → Edits 0 w w
  /-- the height `h` is inserted between `w₁` and `w₂` -/
  | insert {d : ℕ} {w w₁ w₂ : List ℕ} {h : ℕ} :
      Edits d w (w₁ ++ w₂) → IsWord (w₁ ++ h :: w₂) → Edits (d + 1) w (w₁ ++ h :: w₂)
  /-- the height `h` between `w₁` and `w₂` is deleted -/
  | delete {d : ℕ} {w w₁ w₂ : List ℕ} {h : ℕ} :
      Edits d w (w₁ ++ h :: w₂) → Edits (d + 1) w (w₁ ++ w₂)

/-- Definition "box": "A *box* is a set `X × Z` of two intervals `X = [x₀, x₁]` and `Z = [z₀, z₁]` with
`x₀ ≤ z₀` and `x₁ ≤ z₁`." (An interval is not empty.) -/
structure Box where
  /-- first start -/
  x₀ : ℕ
  /-- last start -/
  x₁ : ℕ
  /-- first end -/
  z₀ : ℕ
  /-- last end -/
  z₁ : ℕ
  hx : x₀ ≤ x₁
  hz : z₀ ≤ z₁
  h₀ : x₀ ≤ z₀
  h₁ : x₁ ≤ z₁

/-- `(x, z)` is a feasible pair of the box. "Only its feasible pairs count." -/
def Box.Mem (B : Box) (x z : ℕ) : Prop := (B.x₀ ≤ x ∧ x ≤ B.x₁) ∧ (B.z₀ ≤ z ∧ z ≤ B.z₁) ∧ x ≤ z

/-- "a function is *constant* on the box if it has the same value on all feasible pairs" -/
def Box.Const (B : Box) (f : ℕ → ℕ → ℤ) : Prop :=
  ∀ x z x' z', B.Mem x z → B.Mem x' z' → f x z = f x' z'

/-- "A list of boxes `X_i × Z_i` is *ordered* if `max X_i ≤ min X_{i+1}` and `max Z_i ≤ min Z_{i+1}` for
all `i`." -/
def OrderedBoxes (l : List Box) : Prop := l.IsChain fun B B' => B.x₁ ≤ B'.x₀ ∧ B.z₁ ≤ B'.z₀

/-- The number of *breaks* of `f` on `[a, b]`: "a *break* is an `x` such that `x` and `x + 1` are in the
interval and `f(x) ≠ f(x + 1)`". -/
def breaks (f : ℕ → ℤ) (a b : ℕ) : ℕ := ((Finset.Ico a b).filter fun x => f x ≠ f (x + 1)).card

end RangeLIS.PaperText
