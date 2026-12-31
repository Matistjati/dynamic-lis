import RangeLIS.Machine.BelowSafeLowOwn
import RangeLIS.Machine.BelowStartStores
import RangeLIS.BelowHalf.SizeClosed

/-!
# One event in a small piece: the masks of the ticket

The conditions of `Mask.build` (`mask_safe`), and of the reports that are cut to a term: `rectOf`, `rectOne`, `rectTwo`, `rects`, `legEdit` (`leg_edit_safe`), `short_rects`.

`Y` bounds the coordinates of the term, `V` the corners of the rectangles; `Y`, `V` and the ends of the reports are at most `2 ^ 40 Far σ`. Nothing is asked of the order of the numbers.

NOT said here: how many reports there are. That is a hypothesis.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowSafe

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Store Steps WaveLIS BlocksSafe
open Piece (rects rectOf rectOne rectTwo)
open BelowStart (Wd wd_top wd_fit)
open DynLIS.CubeOuter (Band Jump)
open DynLIS.CubeBlock (SegMap)

variable {σ : Setting} {n : ℕ} {V Y A : ℤ}

/-! ### Masks -/

/-- A map with bounded values, as `BlocksSafeStore.lean` wants it. -/
theorem map_nums (hV : V ≤ 2 ^ 50 * Far σ) (hn : 2 * (n : ℤ) + 3 ≤ 2 ^ 50 * Far σ) {m : SegMap} (h : Map.In n V m) : DynLIS.CubeBlock.Nums.segMap (2 ^ 50 * Far σ) m := by
  obtain ⟨a, b, c⟩ := h
  obtain ⟨w1, w2⟩ := DynLIS.CubeBlock.Nums.wide_of hn
  exact ⟨by rw [b]; exact w1, by rw [c]; exact w2, Words.seg_of hV _ a⟩

theorem cut_safe (hV : V ≤ 2 ^ 50 * Far σ) (hn : 2 * (n : ℤ) + 3 ≤ 2 ^ 50 * Far σ) {m : SegMap} (h : Map.In n V m) {p : ℤ} (hp : |p| ≤ 2 ^ 49 * Far σ) (w : ℤ) : C.RangeLIS.BelowHalf.Store.cut.Safe σ n m p w := by
  have far := far_pos (σ := σ)
  have M := map_nums hV hn h
  refine ⟨last_safe wd_top (by omega) (by rw [abs_le]; omega) fun i _ _ => get_safe wd_top M i, ?_⟩
  rintro _ rfl _
  refine set_safe wd_top M _ _ ?_
  have := DynLIS.CubeBlock.K3.last_near (fun i => do let x ← m.get i; return decide (w < x)) p n
  rw [abs_le] at hp ⊢
  omega

theorem putAll_safe (hV : V + 1 ≤ 2 ^ 49 * Far σ) (hn : 2 * (n : ℤ) + 3 ≤ 2 ^ 50 * Far σ) {rs : List Rect} (hr : ∀ r ∈ rs, r.Small V) {D : Dir} (hD : D.In n V) : C.RangeLIS.BelowHalf.Store.Dir.putAll.Safe σ n D rs := by
  have far := far_pos (σ := σ)
  refine ⟨fun n' D rs => n' = n ∧ D.In n V ∧ ∀ r ∈ rs, r.Small V, ⟨rfl, hD, hr⟩, ?_⟩
  rintro n' D rs ⟨rfl, hD, hr⟩
  constructor
  · rintro r rs rfl
    obtain ⟨a, b, -, -⟩ := hr r List.mem_cons_self
    have b' : |1 - r.b| ≤ 2 ^ 49 * Far σ := by rw [abs_le] at b ⊢; omega
    have c := fun {m : SegMap} (h : Map.In n' V m) {p : ℤ} (hp : |p| ≤ 2 ^ 49 * Far σ) (w : ℤ) => cut_safe (σ := σ) (by omega) hn h hp w
    exact ⟨fun _ => c hD.1 (by omega) _, fun _ => wd_fit (by omega), fun _ => c hD.2.1 b' _, fun _ => c hD.2.2.1 (by omega) _, fun _ => wd_fit (by omega), fun _ => c hD.2.2.2 b' _⟩
  · rintro r rs rfl _ rfl
    exact ⟨rfl, putAll_in [r] D (fun x hx => hr x (by simp at hx; simp [hx])) hD, fun x hx => hr x (List.mem_cons_of_mem _ hx)⟩

/-- **Both directories.** -/
theorem mask_safe {R R' L L' : ℤ} (hV : V + 1 ≤ 2 ^ 49 * Far σ) (hn : (n : ℤ) + 1 ≤ V) (h1 : |R| ≤ V) (h2 : |R' + 1| ≤ V) (h3 : |L| ≤ V) (h4 : |L' + 1| ≤ V) {rs : List Rect} (hr : ∀ r ∈ rs, r.Small V) :
    C.RangeLIS.BelowHalf.Store.Mask.build.Safe σ n R R' L L' rs := by
  have far := far_pos (σ := σ)
  have top := far_top σ
  have hn' : 2 * (n : ℤ) + 3 ≤ 2 ^ 50 * Far σ := by omega
  have e : ∀ L U : ℤ, C.RangeLIS.BelowHalf.Store.Dir.empty.Safe σ n L U := fun L U =>
    ⟨const_safe (by omega), const_safe (by omega), const_safe (by omega), wd_fit (by rw [abs_le]; omega), const_safe (by omega)⟩
  refine ⟨wd_fit (by omega), e _ _, ?_, mapL_safe σ fun _ _ => trivial, wd_fit (by omega), e _ _, ?_⟩
  · rintro _ rfl; exact putAll_safe hV hn' hr (empty_in hn h3 h4)
  · rintro _ rfl _ rfl
    refine putAll_safe hV hn' (fun r h => ?_) (empty_in hn h1 h2)
    rw [val_mapL] at h
    obtain ⟨r', h', rfl⟩ := List.mem_map.1 h
    obtain ⟨a, b, u, v⟩ := hr r' h'
    exact ⟨u, v, a, b⟩

/-! ### Reports -/

theorem rects_safe {α : Type} {f : ℕ → α → Steps (Option Rect)} {D : ℕ → α → Prop} {xs : List α} {k : ℕ} (hk : ((k + xs.length : ℕ) : ℤ) ≤ 2 ^ 60 * Far σ) (hD : ∀ i x, i < k + xs.length → x ∈ xs → D i x) :
    C.RangeLIS.BelowHalf.Piece.rects.Safe σ α f k xs D := by
  refine ⟨fun i l => i + l.length = k + xs.length ∧ ∀ x ∈ l, x ∈ xs, ⟨rfl, fun _ h => h⟩, ?_⟩
  rintro i l ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩ <;> rintro x l rfl <;> rw [List.length_cons] at h1
  · exact ⟨by omega, fun y hy => h2 y (List.mem_cons_of_mem _ hy)⟩
  · exact wd_fit (by rw [abs_le]; omega)
  · exact hD i x (by omega) (h2 x List.mem_cons_self)

variable {t : Term} {ps : Array Point}

theorem getD_near {o : Option ℤ} {d : ℤ} (hd : |d| ≤ A) (h : ∀ c, o = some c → |c| ≤ A) : |o.getD d| ≤ A := by
  cases o with
  | none => exact hd
  | some c => exact h c rfl

/-- The rectangles of a short index. `A` bounds the bands and the height of the point. -/
theorem short_rects (ht : t.In A) (hC : A ≤ 2 ^ 40 * Far σ) {y : ℤ} (hy : |y| ≤ A) {bs : List Band} (hl : (bs.length : ℤ) ≤ 2 ^ 40 * Far σ) (hb : ∀ b ∈ bs, BandIn A b) :
    C.RangeLIS.BelowHalf.Piece.rects.Safe σ Band (fun k b => pure (rectOf t y k b)) 0 bs fun k b => True → C.RangeLIS.BelowHalf.Piece.rectOf.Safe σ t y k b := by
  have far := far_pos (σ := σ)
  refine rects_safe (by push_cast; omega) fun i b _ m _ => ?_
  obtain ⟨-, b2, -, b4⟩ := hb b m
  obtain ⟨t1, t2, t3, t4⟩ := ht
  have := getD_near t4 b2
  refine ⟨wd_fit ?_, wd_fit ?_, wd_fit ?_⟩ <;> (rw [abs_le] at *; omega)

/-- **Which leg has changed, and where**, for a layer with the marks `ps`. -/
theorem leg_edit_safe (ht : t.In Y) (hY : 1 ≤ Y) (hV : Y + n + 1 ≤ V) (hC : A ≤ 2 ^ 40 * Far σ) (hV' : V ≤ 2 ^ 40 * Far σ) (hs : (ps.size : ℤ) ≤ Y) {os : List (Option Band × Option Jump)}
    (hl : (os.length : ℤ) ≤ V) (hp : ∀ i, |(ps.getD i (0, 0)).2| ≤ A) (ho : ∀ o ∈ os, ∀ b, o.1 = some b → BandIn A b) : C.RangeLIS.BelowHalf.Piece.legEdit.Safe σ n t ps os := by
  have far := far_pos (σ := σ)
  have r1 := Piece.rectOne_in ht (by omega : Y + 1 ≤ V) ps os hl
  have r2 := Piece.rectTwo_in ht (by omega : Y + 1 ≤ V) ps os hl
  have t0 := ht
  obtain ⟨t1, t2, t3, t4⟩ := ht
  have s0 : σ.fits ((ps.size : ℤ) - 1) = true := wd_fit (by rw [abs_le]; omega)
  refine ⟨?_, ?_, s0, ?_, fun _ _ _ _ _ => s0, ?_⟩
  · refine rects_safe (by push_cast; omega) fun i o hi m _ b e => ?_
    obtain ⟨-, -, -, b4⟩ := ho o m b e
    have := hp i
    exact ⟨wd_fit (by rw [abs_le] at *; omega), wd_fit (by rw [abs_le]; omega)⟩
  · refine rects_safe (by push_cast; omega) fun i o hi m _ J e => ?_
    exact ⟨wd_fit (by rw [abs_le]; omega), wd_fit (by rw [abs_le] at *; omega), wd_fit (by rw [abs_le] at *; omega)⟩
  · rintro _ rfl
    exact mask_safe (V := V) (by omega) (by omega) (by rw [abs_zero]; omega) (by rw [abs_le]; omega) (by omega) (by rw [abs_le] at *; omega) r2
  · rintro _ rfl R Rs e
    exact mask_safe (V := V) (by omega) (by omega) (by omega) (by rw [abs_le] at *; omega) (by rw [abs_zero]; omega) (by rw [abs_le]; omega) (e ▸ r1)

end RangeLIS.Machine.BelowSafe
