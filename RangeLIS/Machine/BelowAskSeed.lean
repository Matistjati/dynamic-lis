import RangeLIS.Machine.BelowAskSel

/-!
# A query of the n^(4/9) structure fits into words (5): the four initial functions of a maximum

The conditions of `SelSeedDefs.lean`: the weights, the maximum with its first and last site (`top_safe`), the least gap of an interval of sites (`least_safe`) and the witnesses (`wit_safe`), all from the selector (`SelOk`).
`cold_ok` puts them together as `ColdSafe`; `seed_ok`: a new name.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Below.Ask

open RangeLIS RangeLIS.BelowHalf RangeLIS.Steps
open RangeLIS.BelowHalf.Dual (first_near last_near)
open C.RangeLIS.BelowHalf

variable {σ : Setting} {Y V W M₀ c₀ : ℤ} {S : Sel.Src} {B : Sel.Frame} {T : Sel.Tree} {s : Sel.Seed} {d0 : ℤ → ℤ → Prop} {d1 : ℤ → Prop} {d2 : ℤ → ℤ → Prop} {d3 : ℤ → Prop}

variable (R : Space σ Y V) (h : SelOk Y W M₀ S B T d0 d1 d2 d3) (hV : Sel.Seed.bound W M₀ Y c₀ ≤ V) (hi : |s.i| ≤ Y) (hc : |s.c| ≤ c₀)

omit R in
include h hV hc in
/-- The bounds are numbers, and small. -/
theorem seed_room : 0 ≤ W ∧ 0 ≤ M₀ ∧ 0 ≤ c₀ ∧ 0 ≤ Y ∧ 2 * (W + M₀) + c₀ + Y + 2 ≤ V := by
  have w0 := (abs_nonneg _).trans (h.small.F 0 0)
  have m0 := (abs_nonneg _).trans (h.small.M 0 0)
  have c0 := (abs_nonneg _).trans hc
  have y0 := (abs_nonneg _).trans h.frame.x1
  unfold Sel.Seed.bound at hV
  exact ⟨w0, m0, c0, y0, hV⟩

include R h hV hi hc

omit R hV hi in
theorem weight_near (z : ℤ) : |(Sel.Seed.weight S s z).val| ≤ W + c₀ := by
  have := h.small.F s.i z
  simp only [Sel.Seed.weight, val_bind, val_pure]; rw [abs_le] at *; omega

theorem weight_safe {z : ℤ} (hz : |z| ≤ Y + 2) : Sel.Seed.weight.Safe σ S s z d0 d1 d2 d3 := by
  obtain ⟨w, m, c, y, b⟩ := seed_room h hV hc
  refine ⟨h.safe.F _ _ hi hz, ?_⟩
  rintro _ rfl
  have := h.small.F s.i z
  exact R.fits (by rw [abs_le] at *; omega)

theorem ext_safe (x : ℤ) : Sel.Seed.ext.Safe σ S B T s x d0 d1 d2 d3 := by
  obtain ⟨w, m, c, y, b⟩ := seed_room h hV hc
  refine ⟨read_safe R h (by omega) hi x _ _, ?_⟩
  rintro _ rfl _ rfl
  have := Sel.Tree.read_size (B := B) h.small T s.i x B.s0 B.s1
  exact R.fits (by rw [abs_le] at *; omega)

omit R hV hi in
theorem top_near (x : ℤ) : |(Sel.Seed.top S B T s x).val| ≤ W + M₀ + c₀ := by
  have := Sel.Tree.read_size (B := B) h.small T s.i x B.s0 B.s1
  simp only [Sel.Seed.top, Sel.Seed.ext, val_bind, val_pure]; rw [abs_le] at *; omega

theorem bracket_safe (l r x : ℤ) : Sel.Seed.bracket.Safe σ S B T s l r x d0 d1 d2 d3 := by
  obtain ⟨w, m, c, y, b⟩ := seed_room h hV hc
  refine ⟨best_ok R h (by omega) hi x _ _, best_ok R h (by omega) hi x _ _, ?_⟩
  rintro _ rfl _ rfl
  have h1 := Sel.Tree.best_size (B := B) h.small T s.i x B.s0 B.s1; have h2 := Sel.Tree.best_size (B := B) h.small T s.i x l r
  exact R.fits (by rw [abs_le] at *; omega)

/-- **The least gap** over the sites `l … r`. -/
theorem least_safe {l : ℤ} (hl : |l| ≤ Y + 2) (r : ℤ) : Sel.Seed.least.Safe σ S B T s l r d0 d1 d2 d3 := by
  obtain ⟨w, m, c, y, b⟩ := seed_room h hV hc
  have y1 := R.one; have y2 := R.le
  have a := h.frame.adm l hl
  have x1 := h.frame.x1
  have near : ∀ p : ℤ → Steps Bool, σ.fits ((DynLIS.CubeBlock.K3.first (S.adm l).val B.x1 p).val - 1) = true := fun p => by
    have := first_near p (S.adm l).val B.x1
    exact R.fits (by rw [abs_le] at *; omega)
  refine ⟨h.safe.adm l hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro _ rfl
  · exact R.first (by omega) (by omega) fun x _ _ => ext_safe R h hV hi hc x
  all_goals rintro _ rfl
  · exact fun _ => bracket_safe R h hV hi hc _ _ _
  · exact fun _ _ => near _
  · exact fun _ _ => bracket_safe R h hV hi hc _ _ _
  · exact fun _ _ _ _ _ _ _ => near _
  · exact fun _ _ _ _ _ _ _ => near _
  · exact fun _ _ => near _
  · exact fun _ _ => bracket_safe R h hV hi hc _ _ _
  · exact fun _ _ _ _ _ _ _ => near _
  · exact fun _ _ _ _ _ _ _ => near _

theorem top_safe (x : ℤ) : Sel.Seed.top.Safe σ S B T s x d0 d1 d2 d3 := ext_safe R h hV hi hc x

/-- **A witness.** -/
theorem wit_safe {z : ℤ} (hz : |z| ≤ Y + 2) : Sel.Seed.wit.Safe σ S B T s z d0 d1 d2 d3 := by
  obtain ⟨w, m, c, y, b⟩ := seed_room h hV hc
  have y1 := R.one; have y2 := R.le
  have a := h.frame.adm z hz
  obtain ⟨l1, l2, l3⟩ := Sel.Seed.least_size (B := B) (T := T) (s := s) h.small h.frame.x1 z z
  refine ⟨least_safe R h hV hi hc hz z, weight_safe R h hV hi hc hz, h.safe.adm z hz, ?_⟩
  rintro _ rfl _ rfl _ rfl
  refine R.first (by omega) (by rw [abs_le]; omega) fun x _ _ => ⟨top_safe R h hV hi hc x, h.safe.M z x hz, ?_, ?_⟩
  · rintro _ rfl _ rfl
    have t := top_near h hc x; have u := h.small.M z x
    exact R.fits (by rw [abs_le] at *; omega)
  · have t := weight_near h hc z
    exact R.fits (by rw [abs_le] at *; omega)

/-- **The four initial functions of a maximum.** -/
theorem cold_ok : ColdSafe Y d3 (fun a => Sel.Seed.weight.Safe σ S s a d0 d1 d2 d3) (fun _ _ => True) (fun a => Sel.Seed.top.Safe σ S B T s a d0 d1 d2 d3) (fun _ _ => True)
    (fun a => Sel.Seed.wit.Safe σ S B T s a d0 d1 d2 d3) (fun _ _ => True) (fun a => Sel.Seed.least.Safe σ S B T s a a d0 d1 d2 d3) (fun a b => True → Sel.Seed.least.Safe σ S B T s a b d0 d1 d2 d3) where
  adm := h.safe.adm
  b _ hz := weight_safe R h hV hi hc hz
  b' _ _ := trivial
  G := top_safe R h hV hi hc
  G' _ _ := trivial
  u _ hz := wit_safe R h hV hi hc hz
  u' _ _ := trivial
  z z hz := least_safe R h hV hi hc hz z
  z' _ r hl _ _ := least_safe R h hV hi hc hl r

omit h hV hi hc in
/-- **A new name.** -/
theorem seed_ok (h : SelOk Y W M₀ S B T d0 d1 d2 d3) {i : ℤ} (hi : |i| ≤ Y) (c : ℤ) : Sel.Seed.make.Safe σ S B i c d0 d1 d2 d3 := by
  have := R.one; have := R.le
  have s0 := h.frame.s0; have s1 := h.frame.s1
  exact ⟨h.safe.low i hi, R.last (by omega) (by omega) fun z h1 h2 => h.safe.adm z (by rw [abs_le] at *; omega)⟩

omit R h hV hi hc in
/-- The numbers of a new name. -/
theorem seed_in {i c : ℤ} (hf : B.In Y S) {s : Sel.Seed} (e : (Sel.Seed.make S B i c).val = some s) : s.i = i ∧ s.c = c ∧ |s.lo| ≤ Y ∧ |s.hi| ≤ Y := by
  have s0 := abs_le.1 hf.s0; have s1 := abs_le.1 hf.s1
  have k := last_near (fun z => do let t ← S.adm z; return decide (t ≤ B.x1)) B.s0 B.s1
  simp only [Sel.Seed.make, val_bind, val_pure] at e
  split_ifs at e with g
  obtain rfl : _ = s := by simpa using e
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> dsimp only <;> rw [abs_le] <;> omega

end RangeLIS.Machine.Below.Ask
