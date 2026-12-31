import RangeLIS.Machine.Blocks
import RangeLIS.CubeBlock.SizeStores

/-!
# The numbers of an operation fit (1): binary search and the stores

`Top σ = 2 ^ (L - 1)`: numbers up to it fit in every setting. Each theorem says: if the stored numbers are bounded as the size theorems say (`Nums.cellSum B A`, `Nums.segMap B`), and a polynomial in these bounds is at
most `Top σ`, then the condition `Safe` of the operation holds. For a machine and for all arguments, no test and no cost.

* `first_safe`, `last_safe`: a search in `lo … hi`, for any test. `wide_safe`, `const_safe`, `empty_safe`: new stores.
* `get_safe`, `set_safe`: functions on intervals. `add_safe`, `sum_safe`: weighted cells. A sum adds one number per step of its path, in two levels, so it needs `(B + 1) ^ 2 A ≤ Top σ`; here the depth in `Nums.cellSum` is used.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS.CubeBlock DynLIS.CubeOuter RangeLIS RangeLIS.Steps
open C.DynLIS.CubeBlock

/-- Numbers between `-Top σ` and `Top σ` fit. -/
def Top (σ : Setting) : ℤ := 2 ^ (σ.L - 1)

variable {σ : Setting} {α : Type} {A B : ℤ}

theorem fit {z : ℤ} (h1 : -Top σ ≤ z) (h2 : z ≤ Top σ) : σ.fits z = true := σ.small z (by
  have : ((z.natAbs : ℕ) : ℤ) ≤ ((2 ^ (σ.L - 1) : ℕ) : ℤ) := by rw [Int.natCast_natAbs]; push_cast; exact abs_le.2 ⟨h1, h2⟩
  exact_mod_cast this)

theorem fit_abs {z : ℤ} (h : |z| ≤ Top σ) : σ.fits z = true := fit (abs_le.1 h).1 (abs_le.1 h).2

theorem top_big (σ : Setting) : 2 ^ 1000 ≤ Top σ := pow_le_pow_right₀ (by norm_num) (by have := σ.pos; omega)

/-- `fits` from linear bounds. -/
macro "fits" : tactic => `(tactic| (refine fit ?_ ?_ <;> omega))

/-! ### Binary search -/

theorem first_safe {lo hi : ℤ} {p : ℤ → Steps Bool} {D : ℤ → Prop} (hB : 2 * B + 1 ≤ Top σ) (h1 : |lo| ≤ B) (h2 : |hi| ≤ B) (hD : ∀ i, lo ≤ i → i ≤ hi → D i) : K3.first.Safe σ lo hi p D := by
  rw [abs_le] at h1 h2
  refine ⟨fun l h => lo ≤ l ∧ h ≤ hi ∧ (l ≤ h + 1 ∨ l = lo ∧ h = hi), ⟨le_rfl, le_rfl, .inr ⟨rfl, rfl⟩⟩, ?_⟩
  rintro l h ⟨p1, p2, p3⟩
  refine ⟨fun _ => ?_, fun _ => hD _ (by omega) (by omega), fun _ => ⟨p1, by omega, by omega⟩, fun _ => ?_, fun _ => ?_, fun _ _ _ _ => ⟨by omega, p2, by omega⟩, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ => ?_⟩ <;> fits

theorem last_safe {lo hi : ℤ} {p : ℤ → Steps Bool} {D : ℤ → Prop} (hB : 2 * B + 1 ≤ Top σ) (h1 : |lo| ≤ B) (h2 : |hi| ≤ B) (hD : ∀ i, lo ≤ i → i ≤ hi → D i) : K3.last.Safe σ lo hi p D := by
  refine ⟨first_safe hB h1 h2 hD, ?_⟩
  rintro _ rfl
  have := K3.first_near (fun i => do let b ← p i; pure !b) lo hi
  rw [abs_le] at h1 h2
  fits

/-! ### New stores -/

theorem wide_safe {n : ℕ} (h : 2 * (n : ℤ) + 3 ≤ Top σ) : K3.wide.Safe σ n := by
  refine ⟨fun n => 2 * (n : ℤ) + 3 ≤ Top σ, h, fun n h => ?_⟩
  obtain ⟨h1, h2⟩ := Nums.wide_of (B := Top σ) h
  rw [K3.wide] at h1 h2
  refine ⟨fun _ => by omega, ?_, ?_⟩
  · rintro h0 _ rfl
    simp only [h0, ↓reduceDIte, val_bind, val_pure] at h1
    refine fit ?_ h1; have := top_big σ; omega
  · rintro h0 _ rfl
    simp only [h0, ↓reduceDIte, val_bind, val_pure] at h2
    exact fit_abs h2

theorem const_safe {n : ℕ} {v : ℤ} (h : 2 * (n : ℤ) + 3 ≤ Top σ) : SegMap.const.Safe σ n v := wide_safe h

theorem empty_safe {n : ℕ} (h : 2 * (n : ℤ) + 3 ≤ Top σ) : CellSum.empty.Safe σ n := wide_safe h

/-! ### The middle of a range -/

theorem mid_safe {a b : ℤ} (hB : 2 * B + 1 ≤ Top σ) (ha : |a| ≤ B) (hb : |b| ≤ B) : K3.mid.Safe σ a b := by
  rw [abs_le] at ha hb
  exact ⟨by fits, by fits⟩

theorem mid_near {a b : ℤ} (ha : |a| ≤ B) (hb : |b| ≤ B) : |DynLIS.CubeBlock.K3.mid a b| ≤ B := by
  rw [abs_le] at *
  unfold DynLIS.CubeBlock.K3.mid; omega

/-! ### Functions on intervals -/

theorem look_safe (hB : 2 * B + 1 ≤ Top σ) (i : ℤ) (t : DynLIS.CubeBlock.K3.Seg) {a b : ℤ} (ha : |a| ≤ B) (hb : |b| ≤ B) : K3.look.Safe σ i t a b := by
  refine ⟨fun _ _ a b => |a| ≤ B ∧ |b| ≤ B, ⟨ha, hb⟩, ?_⟩
  rintro i t a b ⟨ha, hb⟩
  have m := mid_safe hB ha hb
  have n := mid_near ha hb
  exact ⟨fun _ _ _ => m, fun _ _ _ _ => ⟨ha, n⟩, fun _ _ _ _ => m, fun _ _ _ _ => ⟨n, hb⟩, fun _ _ _ _ => m⟩

theorem paint_safe (hB : 2 * B + 1 ≤ Top σ) (lo v : ℤ) {hi : ℤ} (hh : |hi| ≤ B) (k : ℕ) (t : DynLIS.CubeBlock.K3.Seg) {a b : ℤ} (ha : |a| ≤ B) (hb : |b| ≤ B) : K3.paint.Safe σ lo hi v k a b t := by
  refine ⟨fun _ hi _ _ a b _ => |hi| ≤ B ∧ |a| ≤ B ∧ |b| ≤ B, ⟨hh, ha, hb⟩, ?_⟩
  rintro lo hi v k a b t ⟨hh, ha, hb⟩
  have m := mid_safe hB ha hb
  have n := mid_near ha hb
  refine ⟨fun _ _ _ => ?_, fun _ _ _ _ => ⟨hh, ha, n⟩, fun _ _ _ _ => m, fun _ _ _ _ => ⟨hh, n, hb⟩, fun _ _ _ _ => m⟩
  rw [abs_le] at hh ha; fits

theorem get_safe (hB : 2 * B + 1 ≤ Top σ) {m : DynLIS.CubeBlock.SegMap} (h : Nums.segMap B m) (i : ℤ) : SegMap.get.Safe σ m i := by
  obtain ⟨k, w, t⟩ := m
  exact look_safe hB i t (by rw [abs_neg]; exact h.2.1) h.2.1

theorem set_safe (hB : 2 * B + 1 ≤ Top σ) {m : DynLIS.CubeBlock.SegMap} (h : Nums.segMap B m) (lo v : ℤ) {hi : ℤ} (hh : |hi| ≤ B) : SegMap.set.Safe σ m lo hi v := by
  obtain ⟨k, w, t⟩ := m
  exact paint_safe hB lo v hh k t (by rw [abs_neg]; exact h.2.1) h.2.1

/-! ### Weighted cells -/

theorem put_safe {z : α} {f : α → Steps α} {D P : α → Prop} (hB : 2 * B + 1 ≤ Top σ) (hz : P z) (hD : ∀ x, P x → D x) (c : ℤ) (k : ℕ) {a b : ℤ} (ha : |a| ≤ B) (hb : |b| ≤ B) {t : K3.Tr α} (ht : t.All P) :
    K3.put.Safe σ α z f c k a b t D := by
  refine ⟨fun z _ _ a b t => P z ∧ |a| ≤ B ∧ |b| ≤ B ∧ t.All P, ⟨hz, ha, hb, ht⟩, ?_⟩
  rintro z c k a b t ⟨hz, ha, hb, ht⟩
  have m := mid_safe hB ha hb
  have n := mid_near ha hb
  have top : P (t.top z) := by cases t with | nil => exact hz | node x l r => exact ht.1
  have l : t.left.All P := by cases t with | nil => trivial | node x l r => exact ht.2.1
  have r : t.right.All P := by cases t with | nil => trivial | node x l r => exact ht.2.2
  exact ⟨fun _ => hD _ top, fun _ _ => m, fun _ _ _ => hD _ top, fun _ _ _ => ⟨hz, ha, n, l⟩, fun _ _ _ => m, fun _ _ _ => ⟨hz, n, hb, r⟩, fun _ _ _ => m⟩

theorem ask_safe {g : α → Steps ℤ} {D P : α → Prop} {V : ℤ} {d : ℕ} (hB : 2 * B + 1 ≤ Top σ) (hV : 0 ≤ V) (hS : d * V ≤ Top σ) (hD : ∀ x, P x → D x) (hg : ∀ x, P x → |(g x).val| ≤ V) (s : ℤ)
    {t : K3.Tr α} {a b : ℤ} (ha : |a| ≤ B) (hb : |b| ≤ B) (ht : t.All P) (hd : t.dep ≤ d) : K3.ask.Safe σ α g s t a b D := by
  refine ⟨fun _ t a b => |a| ≤ B ∧ |b| ≤ B ∧ t.All P ∧ t.dep ≤ d, ⟨ha, hb, ht, hd⟩, ?_⟩
  rintro s t a b ⟨ha, hb, ht, hd⟩
  have m := mid_safe hB ha hb
  have n := mid_near ha hb
  have parts : ∀ {x l r}, t = .node x l r → P x ∧ (l.All P ∧ l.dep ≤ d) ∧ r.All P ∧ r.dep + 1 ≤ d := by
    rintro x l r rfl
    simp only [DynLIS.CubeBlock.K3.Tr.dep] at hd
    exact ⟨ht.1, ⟨ht.2.1, by omega⟩, ht.2.2, by omega⟩
  refine ⟨fun _ _ _ _ => m, fun _ _ _ e _ => ⟨ha, n, (parts e).2.1⟩, fun _ _ _ _ _ => m, fun _ _ _ e _ => hD _ (parts e).1, fun _ _ _ e _ => ⟨n, hb, (parts e).2.2.1, by have := (parts e).2.2.2; omega⟩, fun _ _ _ _ _ => m, ?_⟩
  rintro x l r e _ _ rfl _ rfl
  obtain ⟨px, -, pr, dr⟩ := parts e
  have h1 := hg x px
  have h2 := DynLIS.CubeBlock.K3.ask_all hV hg s r (DynLIS.CubeBlock.K3.mid a b) b pr
  have h3 : ((r.dep : ℤ) + 1) * V ≤ d * V := mul_le_mul_of_nonneg_right (by exact_mod_cast dr) hV
  rw [add_mul, one_mul] at h3
  exact fit_abs ((abs_add_le _ _).trans (by omega))

/-- **One addition**, at any cell. -/
theorem add_safe (hA : 0 ≤ A) (hB : 2 * B + 1 ≤ Top σ) {d : DynLIS.CubeBlock.CellSum} (h : Nums.cellSum B A d) (e c : ℤ) {v : ℤ} (hv : A + |v| ≤ Top σ) : CellSum.add.Safe σ d e c v := by
  obtain ⟨-, h2, h3⟩ := Nums.cells_iff.1 h
  have h2' : |-d.w| ≤ B := by rwa [abs_neg]
  refine put_safe (z := DynLIS.CubeBlock.K3.Tr.nil) (P := fun u : K3.Tr ℤ => u.All fun x => |x| ≤ A) hB (by trivial) (fun u hu => ?_) e d.k h2' h2 h3.1
  exact put_safe (P := fun x => |x| ≤ A) hB (by simpa using hA) (fun x hx => fit_abs ((abs_add_le x v).trans (by omega))) c d.k h2' h2 hu

/-- **A sum**, up to any row and column. -/
theorem sum_safe (hA : 0 ≤ A) (hB : 2 * B + 1 ≤ Top σ) (hS : (B + 1) ^ 2 * A ≤ Top σ) {d : DynLIS.CubeBlock.CellSum} (h : Nums.cellSum B A d) (s t : ℤ) : CellSum.sum.Safe σ d s t := by
  obtain ⟨h1, h2, f1, f2, f3⟩ := Nums.cells_iff.1 h
  have h2' : |-d.w| ≤ B := by rwa [abs_neg]
  have k0 : (0 : ℤ) ≤ d.k := Nat.cast_nonneg _
  have b1 : ((d.k + 1 : ℕ) : ℤ) * A ≤ (B + 1) * A := mul_le_mul_of_nonneg_right (by push_cast; omega) hA
  have V0 : 0 ≤ (B + 1) * A := mul_nonneg (by omega) hA
  have b2 : ((d.k + 1 : ℕ) : ℤ) * ((B + 1) * A) ≤ Top σ := (mul_le_mul_of_nonneg_right (show ((d.k + 1 : ℕ) : ℤ) ≤ B + 1 by push_cast; omega) V0).trans (by rw [← mul_assoc, ← pow_two]; exact hS)
  have b3 : ((d.k + 1 : ℕ) : ℤ) * A ≤ Top σ := by
    refine le_trans ?_ b2
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hA (by omega)) (by positivity)
  have both : d.t.All fun u => (u.All fun x => |x| ≤ A) ∧ u.dep ≤ d.k + 1 := by
    clear h h1 h2 h2' f3 b1 b2 b3 k0
    revert f1 f2
    generalize d.t = t
    induction t with
    | nil => intros; trivial
    | node x l r ihl ihr => rintro ⟨a, b, c⟩ ⟨a', b', c'⟩; exact ⟨⟨a, a'⟩, ihl b b', ihr c c'⟩
  refine ask_safe (V := (B + 1) * A) hB V0 b2 (fun u hu => ?_) (fun u hu => ?_) s h2' h2 both f3
  · exact ask_safe (P := fun x => |x| ≤ A) (V := A) hB hA b3 (fun _ _ => trivial) (fun x hx => hx) t h2' h2 hu.1 hu.2
  · refine (DynLIS.CubeBlock.K3.ask_all (P := fun x => |x| ≤ A) (g := fun x => (return x : Steps ℤ)) hA (fun x hx => hx) t u _ _ hu.1).trans (le_trans ?_ b1)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu.2) hA

/-- What a sum returns. -/
theorem sum_near (hA : 0 ≤ A) {d : DynLIS.CubeBlock.CellSum} (h : Nums.cellSum B A d) (s t : ℤ) : |(d.sum s t).val| ≤ (B + 1) ^ 2 * A := by
  obtain ⟨h1, -, f⟩ := Nums.cells_iff.1 h
  exact (DynLIS.CubeBlock.CellSum.sum_size hA f s t).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by omega) 2) hA)

end RangeLIS.Machine.BlocksSafe
