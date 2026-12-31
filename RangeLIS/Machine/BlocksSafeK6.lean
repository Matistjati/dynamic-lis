import RangeLIS.Machine.BlocksRoom
import RangeLIS.CubeBlock.SizeStrip

/-!
# The numbers of an operation fit: the kernels of a strip, cuts and reading

* `eye_near`: each of the three programs that read a cut stays near its argument, for all arguments.
* `Cut σ E p P`: `p` is such a program, with the distance `E`; the domain `P`, where it is safe, has all arguments up to `Far σ`.
* `Scale σ B A E`: the bounds inside one operation. `E` is the distance of the cuts and `A` the bound of the sums in the stores.
* `kread_safe`, `kread_near`: one entry of a kernel. `strip_read`, `strip_read_near`: the same for the strip, whose numbers are up to `B` and sums up to `A` (`K6.Held`).

The change of a point is in `BlocksSafeK6b.lean` to `BlocksSafeK6e.lean` (`strip_toggle`), the build in `BlocksSafeK6f.lean` and `BlocksSafeK6g.lean` (`strip_build`), the lengths of the returned lists in `BlocksSafeK6h.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS.CubeBlock DynLIS.CubeOuter RangeLIS RangeLIS.Steps
open C.DynLIS.CubeBlock

variable {σ : Setting} {A B E : ℤ}

/-! ### Cuts -/

theorem eye_near (hB : 0 ≤ B) {p : ℤ → Run ℤ} (h : Nums.eye B p) (s : ℤ) : |(p s).val| ≤ |s| + 8 * (B + 1) ^ 2 := by
  have b1 : B ≤ 8 * (B + 1) ^ 2 := by nlinarith
  have s1 := abs_le.1 (le_refl |s|)
  have s0 := abs_nonneg s
  rcases h with rfl | ⟨⟨m, u, l⟩, ⟨hm, hu, -⟩, rfl⟩ | ⟨X, Y, a, hX, -, -, rfl⟩
  · simp only [DynLIS.CubeBlock.K9.lowS, val_bind, val_pure]
    rw [abs_le]; omega
  · have k1 : |2 * m + 1| ≤ 2 * B + 1 := by rw [abs_le] at *; omega
    have k2 : |2 * u + 1| ≤ 2 * B + 1 := by rw [abs_le] at *; omega
    have k3 := mul_le_mul k1 k2 (abs_nonneg _) (by omega)
    rw [← abs_mul] at k3
    have k4 := abs_le.1 k3
    have k5 : 2 * (2 * m + 1) * (2 * u + 1) = 2 * ((2 * m + 1) * (2 * u + 1)) := by ring
    have k6 : 2 * ((2 * B + 1) * (2 * B + 1)) ≤ 8 * (B + 1) ^ 2 := by nlinarith
    have k7 : 2 * B ≤ 8 * (B + 1) ^ 2 := by nlinarith
    rw [abs_le] at hm
    simp only [DynLIS.CubeBlock.K9.highS, DynLIS.CubeBlock.K9.Frame.X, DynLIS.CubeBlock.K9.Frame.Y, val_bind, val_pure, k5]
    rw [abs_le]; omega
  · rw [abs_le] at hX
    simp only [DynLIS.CubeBlock.K8.cutS, val_bind, val_pure]
    generalize (DynLIS.CubeBlock.K3.first _ _ _).val = i
    rw [abs_le]
    constructor
    · exact le_trans (by omega) ((le_max_left _ _).trans (le_max_left _ _))
    · refine max_le (by omega) ?_
      split_ifs <;> omega

/-- A program for a cut: near its argument, and safe up to `Far σ`. -/
structure Cut (σ : Setting) (E : ℤ) (p : ℤ → Run ℤ) (P : ℤ → Prop) : Prop where
  near : ∀ s, |(p s).val| ≤ |s| + E
  ok : ∀ s, |s| ≤ Far σ → P s

/-- The bounds inside one operation. -/
structure Scale (σ : Setting) (B A E : ℤ) : Prop where
  one : 1 ≤ B
  sums : 0 ≤ A
  far1 : 2 ^ 10 * (B + 1) ^ 2 ≤ Far σ
  far2 : 2 ^ 10 * E ≤ Far σ
  far3 : 2 ^ 10 * ((B + 1) ^ 2 * A) ≤ Far σ
  far4 : 2 ^ 10 * A ≤ Far σ
  wide : 2 * B + 3 ≤ E

theorem Scale.lin (S : Scale σ B A E) : 2 ^ 10 * (B + 1) ≤ Far σ ∧ 2 ^ 100 * Far σ ≤ Top σ :=
  ⟨by have := S.far1; have := S.one; nlinarith, far_top σ⟩

/-- With the sums raised by one change. -/
theorem Room.scale (R : Room σ B A) : Scale σ B (A + (4 * B + 4)) (8 * (B + 1) ^ 2) := by
  have h1 := R.one; have h2 := R.sums; have l := R.lin
  have b2 : 1 ≤ (B + 1) ^ 2 := one_le_pow₀ (by omega)
  have b3 : B + 1 ≤ (B + 1) ^ 2 := by nlinarith
  have b4 : (B + 1) ^ 2 * (B + 1) ≤ (B + 1) ^ 4 := by
    have : (B + 1) ^ 4 = (B + 1) ^ 2 * (B + 1) ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left b3 (by omega)
  have b5 : (B + 1) ^ 2 * (A + (4 * B + 4)) = (B + 1) ^ 2 * (A + 1) - (B + 1) ^ 2 + 4 * ((B + 1) ^ 2 * (B + 1)) := by ring
  refine ⟨h1, by omega, by omega, by omega, ?_, by omega, by nlinarith⟩
  rw [b5]; omega

theorem Scale.half (R : Room σ B A) {p : ℤ → Run ℤ} (h : Nums.eye B p) : Cut σ (8 * (B + 1) ^ 2) p fun s => σ.Half s :=
  ⟨eye_near (by have := R.one; omega) h, fun _ hs => R.half.2 hs⟩

theorem Scale.bot (S : Scale σ B A E) : Cut σ E DynLIS.CubeBlock.K6.botE fun _ => True :=
  ⟨fun s => by
    have := S.wide; have := S.one; have s1 := abs_le.1 (le_refl |s|); have s0 := abs_nonneg s
    simp only [DynLIS.CubeBlock.K6.botE, val_pure]; rw [abs_le]; omega, fun _ _ => trivial⟩

theorem Scale.top (S : Scale σ B A E) {X Y : ℤ} (hX : |X| ≤ B) (hY : |Y| ≤ B) : Cut σ E (DynLIS.CubeBlock.K6.topE X Y) fun s => K6.topE.Safe σ X Y s :=
  ⟨fun s => by
    have := S.wide; have := S.one; have s1 := abs_le.1 (le_refl |s|); have s0 := abs_nonneg s
    rw [abs_le] at hX hY
    simp only [DynLIS.CubeBlock.K6.topE, val_pure]; rw [abs_le]; omega, fun s hs => by
    have := S.lin; have := S.one
    rw [abs_le] at hX hY hs
    exact (by fits : σ.fits (Y - s) = true)⟩

/-! ### An entry of a kernel -/

variable {p q : ℤ → Run ℤ} {P Q : ℤ → Prop} {w : Option CellSum}

theorem kread_near (hA : 0 ≤ A) (hp : ∀ s, |(p s).val| ≤ |s| + E) (hq : ∀ s, |(q s).val| ≤ |s| + E) (hw : ∀ x, w = some x → Nums.cellSum B A x) (s t : ℤ) :
    |(DynLIS.CubeBlock.K6.kread domOps p q w s t).val| ≤ 3 * (|s| + |t|) + 4 * E + (B + 1) ^ 2 * A := by
  have a := abs_le.1 (hp s)
  have b := abs_le.1 (hq t)
  have s1 := abs_le.1 (le_refl |s|)
  have t1 := abs_le.1 (le_refl |t|)
  have z : 0 ≤ (B + 1) ^ 2 * A := mul_nonneg (sq_nonneg _) hA
  simp only [DynLIS.CubeBlock.K6.kread, val_bind]
  cases w with
  | none => simp only [val_pure]; rw [abs_le]; omega
  | some x =>
    have := abs_le.1 (sum_near hA (hw x rfl) s t)
    simp only [val_bind, val_pure]
    change |_ + (x.sum s t).val| ≤ _
    rw [abs_le]; omega

theorem kread_safe (S : Scale σ B A E) (hp : Cut σ E p P) (hq : Cut σ E q Q) (hw : ∀ x, w = some x → Nums.cellSum B A x) {s t : ℤ} (hs : |s| ≤ Far σ) (ht : |t| ≤ Far σ) : Own.K6.kread σ p q w s t P Q := by
  have l := S.lin
  have hB := S.one
  have e := S.far2
  have a := abs_le.1 (hp.near s)
  have b := abs_le.1 (hq.near t)
  have s1 := abs_le.1 (le_refl |s|)
  have t1 := abs_le.1 (le_refl |t|)
  have m := S.far3
  refine ⟨hp.ok s hs, hq.ok t ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros
  all_goals subst_vars
  all_goals first
    | fits
    | (rename_i h; have := abs_le.1 (sum_near S.sums (hw _ rfl) s t); change σ.fits (_ + (CellSum.sum _ s t).val) = true; fits)
    | exact fun _ _ => sum_safe S.sums (B := B) (by omega) (by omega) (hw _ rfl) _ _

/-! ### Reading the strip -/

theorem tree_pq {T : DynLIS.CubeBlock.K6.Tree CellSum} (h : Nums.kerTree B A T) :
    (∀ x, T.pq = some x → Nums.cellSum B A x) ∧ (∀ x, T.pt = some x → Nums.cellSum B A x) ∧ (∀ x, T.bq = some x → Nums.cellSum B A x) ∧ ∀ x, T.bt = some x → Nums.cellSum B A x := by
  cases T with
  | nil => exact ⟨nofun, nofun, nofun, nofun⟩
  | node k a b =>
    obtain ⟨pq, pt, bq, bt⟩ := k
    obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := h
    exact ⟨fun x e => Option.some.inj e ▸ h1, fun x e => Option.some.inj e ▸ h2, fun x e => Option.some.inj e ▸ h3, fun x e => Option.some.inj e ▸ h4⟩

theorem strip_read (R : Room σ B A) {S : DynLIS.CubeBlock.K6.Strip CellSum} (h : DynLIS.CubeBlock.K6.Held B A S) {s t : ℤ} (hs : |s| ≤ Far σ) (ht : |t| ≤ Far σ) : Own.stripRead σ S s t := by
  obtain ⟨n, X, Y, p, q, T⟩ := S
  obtain ⟨⟨-, -, -, h1, h2, h3⟩, -⟩ := h
  have up := (tree_pq h3).1
  have hB := R.one
  exact ⟨fun _ _ _ _ => trivial, fun _ _ => kread_safe R.scale (Scale.half R h1) (Scale.half R h2) (fun x e => Nums.cellSum_mono le_rfl (by omega) (up x e)) hs ht⟩

/-- **The answer**, for all arguments. -/
theorem strip_read_near (hB : 0 ≤ B) (hA : 0 ≤ A) {S : DynLIS.CubeBlock.K6.Strip CellSum} (h : DynLIS.CubeBlock.K6.Held B A S) (s t : ℤ) :
    |((stripOps domOps).read S s t).val| ≤ 3 * (|s| + |t|) + 32 * (B + 1) ^ 2 + (B + 1) ^ 2 * A := by
  obtain ⟨n, X, Y, p, q, T⟩ := S
  obtain ⟨⟨-, -, -, h1, h2, h3⟩, -⟩ := h
  have := kread_near hA (eye_near hB h1) (eye_near hB h2) (tree_pq h3).1 s t
  refine this.trans (le_of_eq (by ring))

end RangeLIS.Machine.BlocksSafe
