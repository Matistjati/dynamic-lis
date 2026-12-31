import RangeLIS.Curve.KSizeHighDefs

/-!
# The size of the stored numbers, high cells 2: the edge trees

**Paper:** `sec:formal`, "The size of the numbers".

**`edge_in`**: the tree that `edgeTreeT` stores has its sites in `r₀ … r₁ + 1`, its names in `c₀ - 1 … c₁ + 1`, its arguments are `0`; nothing is asked of the readers.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size.High

open Steps
open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Tall
open RangeLIS.BelowHalf.Sel (Src Frame)
open DynLIS.CubeBlock.K3 (first last)
open RangeLIS.BelowHalf.Store (runs)

variable {B : ℤ}

theorem first_in {p : ℤ → Steps Bool} {lo hi : ℤ} (h1 : |lo| ≤ B) (h2 : |hi| + 1 ≤ B) : |(first lo hi p).val| ≤ B := by
  have := RangeLIS.BelowHalf.Dual.first_near p lo hi
  rw [abs_le] at *
  have := abs_le.1 (show |hi| ≤ B - 1 by omega)
  omega

theorem last_in {p : ℤ → Steps Bool} {lo hi : ℤ} (h1 : |lo| + 1 ≤ B) (h2 : |hi| + 1 ≤ B) : |(last lo hi p).val| ≤ B := by
  have k1 := abs_le.1 (show |lo| ≤ B - 1 by omega)
  have k2 := abs_le.1 (show |hi| ≤ B - 1 by omega)
  simp only [last, val_bind, val_pure]
  have := RangeLIS.BelowHalf.Dual.first_near (fun i => do let b ← p i; return !b) lo hi
  rw [abs_le]
  omega

theorem runs_in {g : ℤ → Steps ℤ} {hi : ℤ} : ∀ (k : ℕ) (lo : ℤ), (hi + 1 - lo).toNat ≤ k → ∀ r ∈ (runs g hi lo).val, lo ≤ r.1 ∧ r.1 ≤ hi
  | k, lo, hk, r, hr => by
    rw [runs] at hr
    by_cases h : lo ≤ hi
    · simp only [val_bind, dif_pos h, val_pure] at hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact ⟨le_rfl, h⟩
      · cases k with
        | zero => omega
        | succ k => have := runs_in k _ (by omega) r hr; omega
    · simp only [val_bind, dif_neg h, val_pure] at hr
      exact absurd hr List.not_mem_nil

/-- The sites, names and arguments of the frame, with one more on each side. -/
def frameIn (B : ℤ) (R : Frame) : Prop := |R.n0| + 2 ≤ B ∧ |R.n1| + 2 ≤ B ∧ |R.x1| ≤ B

theorem treeIn.ends {T : BelowHalf.Sel.Tree} (h : treeIn B T) : |T.lo| ≤ B ∧ |T.hi| ≤ B := by
  cases T <;> [exact h; exact h.1]

theorem join_in {S : Src} {R : Frame} (hR : frameIn B R) (hS : ∀ z, |(S.adm z).val| ≤ B) {p q : BelowHalf.Sel.Tree} (hp : treeIn B p) (hq : treeIn B q) : treeIn B (BelowHalf.Sel.Tree.join S R p q).val := by
  obtain ⟨a, b, c⟩ := hR
  simp only [BelowHalf.Sel.Tree.join, val_bind, val_pure, val_toArrayL, val_traverseL]
  refine ⟨⟨hp.ends.1, hq.ends.2⟩, fun x hx => ?_, hp, hq⟩
  simp only [List.mem_map] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  have k := runs_in _ _ le_rfl r hr
  have s := abs_le.1 (hS q.hi)
  have c := abs_le.1 c
  exact ⟨by rw [abs_le]; omega, first_in (by omega) (by
    have := last_in (B := B - 1) (p := fun i => do let t ← S.low i; return decide (t ≤ p.lo)) (lo := R.n0) (hi := R.n1) (by omega) (by omega)
    omega)⟩

theorem make_in {S : Src} {R : Frame} (hR : frameIn B R) (hS : ∀ z, |(S.adm z).val| ≤ B) {E : Array ℤ} (hE : ∀ k, |E.getD k 0| + 1 ≤ B) : ∀ (k a b : ℕ), b - a ≤ k → treeIn B (BelowHalf.Sel.Tree.make S R E a b).val
  | k, a, b, hk => by
    rw [BelowHalf.Sel.Tree.make]
    by_cases h : a < b
    · cases k with
      | zero => omega
      | succ k =>
        simp only [val_bind, if_pos h]
        exact join_in hR hS (make_in hR hS hE k _ _ (by omega)) (make_in hR hS hE k _ _ (by omega))
    · simp only [val_bind, if_neg h, val_pure]
      have a1 := hE a
      have a2 := hE (b + 1)
      refine ⟨by omega, ?_⟩
      have := abs_le.1 (show |E.getD (b + 1) 0| ≤ B - 1 by omega)
      rw [abs_le]; omega

/-- **The edge tree.** -/
theorem edge_in {r₀ r₁ c₀ c₁ : ℤ} {w : ℤ → Steps ℤ} {m : Entry} (h1 : |r₀| + 2 ≤ B) (h2 : |r₁| + 2 ≤ B) (h3 : |c₀| + 2 ≤ B) (h4 : |c₁| + 2 ≤ B) : treeIn B (edgeTreeT r₀ r₁ c₀ c₁ w m).val := by
  have B0 : 0 ≤ B := by have := abs_nonneg r₀; omega
  simp only [edgeTreeT, BelowHalf.Sel.Tree.build, val_bind, val_appendL, val_toArrayL]
  refine make_in ⟨h3, h4, by simpa using B0⟩ (fun z => by simpa [edgeSrc] using B0) (fun k => ?_) _ _ _ le_rfl
  have a := abs_le.1 (show |r₀| ≤ B - 2 by omega)
  have b := abs_le.1 (show |r₁| ≤ B - 2 by omega)
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  rcases e : (r₀ :: ((countT (r₁ - r₀).toNat (r₀ + 1)).val ++ [r₁ + 1]))[k]? with _ | x
  · simp only [Option.getD_none, abs_zero]; have := abs_nonneg r₀; omega
  · have hx := List.mem_of_getElem? e
    have : |x| ≤ B - 1 := by
      rw [abs_le]
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · rcases List.mem_append.1 hx with hx | hx
        · have := ((countT_spec _ _).2.1 x).1 hx; omega
        · rw [List.mem_singleton.1 hx]; omega
    simp only [Option.getD_some]; omega

/-- **All four trees of a layer.** -/
theorem trees_in {z : Box} {l : Little.Lay} {ra rc : Entry} (h : |z.r₁| + 2 ≤ B ∧ |z.r₂| + 2 ≤ B ∧ |z.c₁| + 2 ≤ B ∧ |z.c₂| + 2 ≤ B) (hl : ∀ a s, |l.end_ a s| + 2 ≤ B) (hl' : |l.last| + 2 ≤ B) : treesIn B (treesT z l ra rc).val := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have one : ∀ s, treeIn B (edgeOf z l ra rc false s).val := fun s => edge_in (hl _ _) hl' h3 h4
  have two : ∀ s, treeIn B (edgeOf z l ra rc true s).val := fun s => edge_in (by rw [abs_neg]; exact hl _ _) (by simp; have := abs_nonneg z.r₁; omega) (by rw [abs_neg]; exact h2) (by rw [abs_neg]; exact h1)
  exact ⟨⟨one _, one _⟩, two _, two _⟩

end RangeLIS.Curve.Size.High
