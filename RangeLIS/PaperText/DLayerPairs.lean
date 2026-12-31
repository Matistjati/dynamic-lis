import RangeLIS.PaperText.DLayer

/-!
# The number of the pairs `(i,ν)` of a layer (Section "Strips", the build in `lem:layer`)

"There are `rg = O(r(1+D/S))` pairs `(i,ν)`", which is what an event can afford.  The build of a layer may only take
`Õ(m_W+1)` time.  `pairs_linear`: for a layer of a window, where `rD ≤ m_W` by (eq:pivots), the pairs are few enough for
this too.  `many_pairs`: from `r ≤ m_W` and `g ≤ 1+m_W/S` alone this does not follow.  (the statements were checked again here.)
-/

namespace RangeLIS.PaperText

open Legs

/-- "a layer of a window `W` of scale `D` has at most `m_W/D` pivots" (eq:pivots); so with `Λ ≤ 800D` and `S ≤ D` it has
`rg ≤ 801·m_W` pairs `(i,ν)`. -/
theorem pairs_linear {M Y r : ℕ} {p : Fin r → Pair} {P₀ : Finset Pair} {S g D m : ℕ} {Γ : ℕ → Staircase M Y}
    (hΓ : LayerStairs p P₀ S g Γ) (hS : 1 ≤ S) (hSD : S ≤ D) (hL : len (rel p P₀) ≤ 800 * D) (hr : r * D ≤ m) :
    r * g ≤ 801 * m := by
  have hS' : (1 : ℚ) ≤ S := by exact_mod_cast hS
  have hD : (1 : ℚ) ≤ D := by exact_mod_cast hS.trans hSD
  have h1 : (len (rel p P₀) : ℚ) / S ≤ 800 * D :=
    (div_le_self (by positivity) hS').trans (by exact_mod_cast hL)
  have h2 : g ≤ 801 * D := by
    have h3 := (layer_strips hΓ hS).1
    have : (g : ℚ) ≤ 801 * D := by linarith
    exact_mod_cast this
  calc r * g ≤ r * (801 * D) := Nat.mul_le_mul_left _ h2
    _ = 801 * (r * D) := by ring
    _ ≤ 801 * m := Nat.mul_le_mul_left _ hr

namespace Legs

/-- `n` pivots `(n,1), (n-1,2), …, (1,n)`. -/
def manyPiv (n : ℕ) (i : Fin n) : Pair := ((n : ℤ) - (i : ℕ), ((i : ℕ) : ℤ) + 1)
/-- A chain of `n` points above all of them: `(n+1,n+1), …, (2n,2n)`. -/
def manyChain (n : ℕ) : Finset Pair := Finset.univ.image fun j : Fin n => ((n : ℤ) + 1 + (j : ℕ), (n : ℤ) + 1 + (j : ℕ))
/-- The pivots and the chain. -/
def manyPts (n : ℕ) : Finset Pair := Finset.univ.image (manyPiv n) ∪ manyChain n

theorem mem_manyPts {n : ℕ} {x : Pair} (hx : x ∈ manyPts n) :
    ∃ k : ℕ, k < n ∧ (x = ((n : ℤ) - k, (k : ℤ) + 1) ∨ x = ((n : ℤ) + 1 + k, (n : ℤ) + 1 + k)) := by
  rcases Finset.mem_union.mp hx with h | h <;> obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
  · exact ⟨j, j.2, Or.inl rfl⟩
  · exact ⟨j, j.2, Or.inr rfl⟩

theorem manyPts_ok (n : ℕ) : PointSet (2 * n) (2 * n) (manyPts n) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy e => ?_, fun x hx y hy e => ?_⟩
  · obtain ⟨k, hk, rfl | rfl⟩ := mem_manyPts hx <;> simp only <;> push_cast <;> omega
  · obtain ⟨k, hk, rfl | rfl⟩ := mem_manyPts hx <;> simp only <;> push_cast <;> omega
  all_goals
    obtain ⟨k, hk, rfl | rfl⟩ := mem_manyPts hx <;> obtain ⟨l, hl, rfl | rfl⟩ := mem_manyPts hy <;> simp only at e <;>
      exact Prod.ext (by simp only; omega) (by simp only; omega)

theorem manyPiv_ok (n : ℕ) : Pivots (2 * n) (2 * n) (manyPiv n) := by
  refine ⟨fun i => ?_, fun i j h => ?_⟩
  · have := i.2
    exact ⟨by simp only [manyPiv]; omega, by simp only [manyPiv]; push_cast; omega, by simp only [manyPiv]; omega,
      by simp only [manyPiv]; push_cast; omega⟩
  · have : (i : ℕ) < j := h
    exact ⟨by simp only [manyPiv]; omega, by simp only [manyPiv]; omega⟩

/-- The chain has `n` points and all of them are relevant. -/
theorem manyChain_len {n : ℕ} (hn : 1 ≤ n) : n ≤ len (rel (manyPiv n) (manyPts n)) := by
  have hinj : Function.Injective fun j : Fin n => (((n : ℤ) + 1 + (j : ℕ), (n : ℤ) + 1 + (j : ℕ)) : Pair) := fun a b e => by
    have := congrArg Prod.fst e; simp only at this; exact Fin.ext (by omega)
  have hcard : (manyChain n).card = n := by
    unfold manyChain; rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine hcard.symm.le.trans (card_le_len (fun x hx => ?_) fun x hx y hy hne => ?_)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hx, ⟨0, hn⟩, ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨by simp only [manyPiv]; push_cast; omega, by simp only [manyPiv]; push_cast; omega⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact Or.inl ⟨by simp only; omega, by simp only; omega⟩
    · exact absurd (by rw [Fin.ext h]) hne
    · exact Or.inr ⟨by simp only; omega, by simp only; omega⟩

end Legs

/-- For every `n ≥ 1` there are `n` pivots that are points at the build, at most `2n` points in all, and for `S = 1` at
least `n²` pairs `(i,ν)`.  So `r ≤ m_W` and `g ≤ 1+m_W/S` do not give `rg = Õ(m_W)`.  For large `n` this is not a layer of
the text, because `rD ≤ m_W` fails; that is what (eq:pivots) is needed for if each pair has its own search tree. -/
theorem many_pairs (n : ℕ) (hn : 1 ≤ n) : Pivots (2 * n) (2 * n) (manyPiv n) ∧ PointSet (2 * n) (2 * n) (manyPts n) ∧
    (∀ i, manyPiv n i ∈ manyPts n) ∧ (manyPts n).card ≤ 2 * n ∧
    (∃ (g : ℕ) (Γ : ℕ → Staircase (2 * n) (2 * n)), LayerStairs (manyPiv n) (manyPts n) 1 g Γ) ∧
    ∀ (g : ℕ) (Γ : ℕ → Staircase (2 * n) (2 * n)), LayerStairs (manyPiv n) (manyPts n) 1 g Γ → n * n ≤ n * g := by
  refine ⟨manyPiv_ok n, manyPts_ok n, fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), ?_,
    exists_layerStairs (manyPiv_ok n) (manyPts_ok n) 1, fun g Γ hΓ => Nat.mul_le_mul_left _ ?_⟩
  · have a : (Finset.univ.image (manyPiv n)).card ≤ n := Finset.card_image_le.trans (by simp)
    have b : (manyChain n).card ≤ n := Finset.card_image_le.trans (by simp)
    have := Finset.card_union_le (Finset.univ.image (manyPiv n)) (manyChain n)
    unfold manyPts; omega
  · have h := hΓ.len_le le_rfl
    have := manyChain_len hn
    omega

end RangeLIS.PaperText
