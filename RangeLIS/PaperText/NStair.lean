import RangeLIS.PaperText.NProduct
import RangeLIS.PaperText.DNodeKey

/-! # app-strip, "Build": the staircases `Γ^d` and the recursion

"For `0 ≤ d ≤ M` let `Γ^d` be the staircase that follows `Γ` up to the position `d`, then goes north on the line `u₁ = d` up to `Γ'`, and then follows `Γ'`. The position of `Γ^d(s)` is
`max(Γ(s)₁, min(Γ'(s)₁, d))`." The program is `K6.clampE` (one vertex of `Γ^d` from one of `Γ` and one of `Γ'`), and `K6.stat` is the recursion (`stat_spec`). -/

set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Strip

open RangeLIS.PaperText Legs

variable {M Y : ℕ} {A : Finset Pair} {Γ Γ' : Staircase M Y} {π π' π'' : ℕ → ℕ}

/-- The staircase `Γ^d`. -/
def mid (Γ Γ' : Staircase M Y) (h : StLe Γ Γ') (d : ℕ) (hd : d ≤ M) : Staircase M Y where
  at_ s := (max (Γ s).1 (min (Γ' s).1 d), max (Γ s).1 (min (Γ' s).1 d) + s - M)
  start := by rw [Γ.start, Γ'.start]; ext <;> simp <;> omega
  stop := by rw [Γ.stop, Γ'.stop]; ext <;> simp <;> omega
  step s hs := by
    have h1 := (h s (by omega)).1; have h2 := (h (s + 1) (by omega)).1
    have e1 : (Γ (s + 1)).1 = (Γ s).1 - 1 ∨ (Γ (s + 1)).1 = (Γ s).1 := by rcases Γ.step s hs with e | e <;> rw [e] <;> simp
    have e2 : (Γ' (s + 1)).1 = (Γ' s).1 - 1 ∨ (Γ' (s + 1)).1 = (Γ' s).1 := by rcases Γ'.step s hs with e | e <;> rw [e] <;> simp
    have : max (Γ (s + 1)).1 (min (Γ' (s + 1)).1 d) = max (Γ s).1 (min (Γ' s).1 d) - 1 ∨
        max (Γ (s + 1)).1 (min (Γ' (s + 1)).1 d) = max (Γ s).1 (min (Γ' s).1 d) := by omega
    push_cast
    rcases this with e | e <;> rw [e]
    · left; ext <;> simp only; omega
    · right; ext <;> simp only; omega

theorem mid_pos {h : StLe Γ Γ'} {d : ℕ} {hd : d ≤ M} (s : ℕ) : (mid Γ Γ' h d hd s).1 = max (Γ s).1 (min (Γ' s).1 d) := rfl

theorem stLe_of_pos {G G' : Staircase M Y} (h : ∀ s ≤ M + Y, (G s).1 ≤ (G' s).1) : StLe G G' := fun s hs =>
  ⟨h s hs, by have := G.diag hs; have := G'.diag hs; have := h s hs; omega⟩

/-- "`Γ = Γ⁰ ≤ Γ¹ ≤ … ≤ Γ^M = Γ'`": the order. -/
theorem mid_mono {h : StLe Γ Γ'} {d e : ℕ} {hd : d ≤ M} {he : e ≤ M} (hde : d ≤ e) : StLe (mid Γ Γ' h d hd) (mid Γ Γ' h e he) :=
  stLe_of_pos fun s _ => by rw [mid_pos, mid_pos]; omega

/-- "`Γ = Γ⁰`" -/
theorem mid_zero {h : StLe Γ Γ'} {s : ℕ} (hs : s ≤ M + Y) : mid Γ Γ' h 0 (Nat.zero_le M) s = Γ s := by
  have d := Γ.diag hs; have v := (Γ.vert hs).1; have v' := (Γ'.vert hs).1
  have e : (mid Γ Γ' h 0 (Nat.zero_le M) s).1 = (Γ s).1 := by rw [mid_pos]; push_cast; omega
  have := (mid Γ Γ' h 0 (Nat.zero_le M)).diag hs
  exact Prod.ext e (by omega)

/-- "`Γ^M = Γ'`" -/
theorem mid_top {h : StLe Γ Γ'} {s : ℕ} (hs : s ≤ M + Y) : mid Γ Γ' h M le_rfl s = Γ' s := by
  have d := Γ'.diag hs; have v := (Γ'.vert hs).2.1; have l := (h s hs).1
  have e : (mid Γ Γ' h M le_rfl s).1 = (Γ' s).1 := by rw [mid_pos]; omega
  have := (mid Γ Γ' h M le_rfl).diag hs
  exact Prod.ext e (by omega)

/-- "A point `c` past `Γ` and under `Γ'` is under `Γ^d` if and only if `c₁ ≤ d`". -/
theorem under_mid {h : StLe Γ Γ'} {d : ℕ} {hd : d ≤ M} {c : Pair} (hc : IsVertex M Y c) (h1 : ¬ Under Γ c) (h2 : Under Γ' c) :
    Under (mid Γ Γ' h d hd) c ↔ c.1 ≤ d := by
  have l := dg_le hc; have e := dg_eq hc
  have a := (slt_of_past l e h1).1
  have b := ((under_iff_diag l e).1 h2).1
  rw [under_iff_diag l e]
  constructor
  · intro g; have := g.1; rw [mid_pos] at this; omega
  · intro g
    have g1 : c.1 ≤ (mid Γ Γ' h d hd (dg M c)).1 := by rw [mid_pos]; omega
    have := (mid Γ Γ' h d hd).diag l
    exact ⟨g1, by omega⟩

/-- The points with positions in `(l,r]`. -/
def slab (A : Finset Pair) (l r : ℕ) : Finset Pair := A.filter fun c => (l : ℤ) < c.1 ∧ c.1 ≤ r

/-- "They are the ones between `Γ^l` and `Γ^r`." -/
theorem slab_strip (hA : IsStrip Γ Γ' A) {h : StLe Γ Γ'} {l r : ℕ} (hr : r ≤ M) (hlr : l ≤ r) :
    IsStrip (mid Γ Γ' h l (hlr.trans hr)) (mid Γ Γ' h r hr) (slab A l r) := by
  have sub : slab A l r ⊆ A := Finset.filter_subset _ _
  refine ⟨hA.pts.mono sub, fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨m, h1, h2⟩ := Finset.mem_filter.1 hc
    rw [under_mid (hA.pts.isVertex m) (hA.past c m) (hA.under c m)]; omega
  · obtain ⟨m, h1, h2⟩ := Finset.mem_filter.1 hc
    rw [under_mid (hA.pts.isVertex m) (hA.past c m) (hA.under c m)]; exact h2

/-- **One step of the recursion**: "We compute the pairs for `(l,d]` and for `(d,r]` first. By lem:product the permutation for `(l,r]` is the product of these two." -/
theorem build_step (hA : IsStrip Γ Γ' A) {h : StLe Γ Γ'} {l d r : ℕ} (hr : r ≤ M) (h1 : l ≤ d) (h2 : d ≤ r)
    (k' : IsKernel (slab A l d) (mid Γ Γ' h l (h1.trans (h2.trans hr))) (mid Γ Γ' h d (h2.trans hr)) π')
    (k'' : IsKernel (slab A d r) (mid Γ Γ' h d (h2.trans hr)) (mid Γ Γ' h r hr) π'')
    (k : IsKernel (slab A l r) (mid Γ Γ' h l (h1.trans (h2.trans hr))) (mid Γ Γ' h r hr) π) : IsProduct (M + Y) π' π'' π := by
  have um : ∀ c ∈ A, (Under (mid Γ Γ' h d (h2.trans hr)) c ↔ c.1 ≤ d) := fun c m => under_mid (hA.pts.isVertex m) (hA.past c m) (hA.under c m)
  refine lem_product (slab_strip hA hr (h1.trans h2)) (mid_mono h1) (mid_mono h2) (fun c => ?_) (fun c => ?_) k' k'' k
  · unfold slab; rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨m, a, b⟩; exact ⟨⟨m, a, by omega⟩, (um c m).2 b⟩
    · rintro ⟨⟨m, a, b⟩, u⟩; exact ⟨m, a, (um c m).1 u⟩
  · unfold slab; rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨m, a, b⟩; exact ⟨⟨m, by omega, b⟩, fun u => by have := (um c m).1 u; omega⟩
    · rintro ⟨⟨m, a, b⟩, u⟩; exact ⟨m, by have := mt (um c m).2 u; omega, b⟩

/-- "The pairs of the first factor for the positions and keys of points in `(d,r]` are missing so far. They consist of the two steps of `Γ^l` and `Γ^d` through this position or key." -/
theorem build_missing {h : StLe Γ Γ'} {l d : ℕ} (hd : d ≤ M) (hl : l ≤ M) (hA : IsStrip Γ Γ' A) (k : IsKernel (slab A l d) (mid Γ Γ' h l hl) (mid Γ Γ' h d hd) π)
    {c : Pair} (hc : c ∈ A) (hn : c ∉ slab A l d) {ξ : ℕ} :
    (WestAt (mid Γ Γ' h l hl) ξ c.1 → WestAt (mid Γ Γ' h d hd) (π ξ) c.1) ∧ (NorthAt (mid Γ Γ' h l hl) ξ c.2 → NorthAt (mid Γ Γ' h d hd) (π ξ) c.2) := by
  have sub : slab A l d ⊆ A := Finset.filter_subset _ _
  exact ⟨fun w => kernel_west k w fun a ha e => hn (hA.pts.injPos a (sub ha) c hc e ▸ ha), fun w => kernel_north k w fun a ha e => hn (hA.pts.injKey a (sub ha) c hc e ▸ ha)⟩

end RangeLIS.PaperText.Cube.Strip
