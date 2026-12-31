module

public import RangeLIS.BelowHalf.RouteDefs

/-!
# Part 8: the invariant of a route family, and one edit

`World`: what is known at one date, for the present points and the frames `𝓕` of the pieces: sizes, and the certificates for the points of every earlier date after which at most `T`
phases had their point in the frame (`Past`). `Passes`: one phase. `RouteRun.lean` has both for every run that is fixed in advance.
`Family.Is`: the pieces are neighbours and right for the present points `Z`; every line enters at the first cut that is not before its source `p` (`entry`), with the scores from `p` to
there. So its vector at each later cut `x` is `H(p, ·)` between the columns `p.1` and `x`. `World.sub`: the same facts for some of the columns.

**`edit_spec`**: one edit, if no piece is `T` edits old. One piece changes; every line that began before it is right for the new points; the last vectors change as reported.
**`edit_cost`**: `4 κ (T + (r + 1) (g + 1))` steps for `r` sources and `g` pieces.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS
open Piece (Turns)
open DynLIS.CubeOuter (lg)

variable {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Point → List Point → Prop} {n T κ : ℕ}

/-! ### Boxes and edits -/

theorem Turns.erased {up : Bool} {z : Point} {Z Z' : List Point} (h : Turns up z Z Z') : ∃ W, z ∈ W ∧ ((up = true ∧ Z' = W ∧ Z = W.erase z) ∨ (up = false ∧ Z = W ∧ Z' = W.erase z)) := by
  cases up
  · exact ⟨Z, h.1, Or.inr ⟨rfl, rfl, h.2⟩⟩
  · exact ⟨Z', h.1, Or.inl ⟨rfl, rfl, h.2⟩⟩

theorem turns_box {up : Bool} {z : Point} {Z Z' : List Point} (F : Frame) (h : Turns up z Z Z') (hx : F.x₀ < z.1 ∧ z.1 ≤ F.x₁) (hy : F.a < z.2 ∧ z.2 ≤ F.b) :
    Turns up z (F.box Z) (F.box Z') := by
  have hm : ∀ W : List Point, z ∈ W → z ∈ F.box W := fun W hW => List.mem_filter.2 ⟨hW, by
    simp only [WaveLIS.interior, decide_eq_true_eq]; exact ⟨hx.1, hy.1, hx.2, hy.2⟩⟩
  obtain ⟨W, hW, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := Turns.erased h
  · exact ⟨hm _ hW, boxOf_erase _ _ _ _⟩
  · exact ⟨hm _ hW, boxOf_erase _ _ _ _⟩

theorem turns_box_off {up : Bool} {z : Point} {Z Z' : List Point} (F : Frame) (h : Turns up z Z Z') (hx : z.1 ≤ F.x₀ ∨ F.x₁ < z.1) : F.box Z' = F.box Z := by
  have hm : ∀ W : List Point, F.box (W.erase z) = F.box W := fun W => boxOf_erase_off (by
    simp only [WaveLIS.interior, decide_eq_false_iff_not]; omega) _
  obtain ⟨W, -, ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩ := Turns.erased h
  · exact (hm _).symm
  · exact hm _

theorem box_good {F G : Frame} {Z : List Point} (h : F.Good n Z) (hx : G.x₀ ≤ G.x₁ ∧ F.x₀ ≤ G.x₀ ∧ G.x₁ ≤ F.x₁) (hy : G.a = F.a ∧ G.b = F.b) : G.Good n (G.box Z) where
  cols := ⟨hx.1, by have := h.cols; omega⟩
  heights := by rw [hy.1, hy.2]; exact h.heights
  sorted := sorted_box _ _ h.sorted
  apart := h.apart.sublist (List.filter_sublist.map _)
  inside z hz := by
    have := (List.mem_filter.1 hz).2
    simp only [WaveLIS.interior, decide_eq_true_eq] at this
    exact ⟨⟨this.1, this.2.2.1⟩, this.2.1, this.2.2.2⟩

/-! ### The invariant -/

/-- What is known of the past at one date: `N F k B` says that `B` were the points in `F` at some earlier date, and that `k` phases since then had their point in `F`. -/
abbrev Past := Frame → ℕ → List Point → Prop

/-- What holds at the date with the points `Z` and the past `N`, for all frames of the family. The certificates are asked only for the last `T` phases in a frame. -/
structure World (cov : Frame → List Point → List Point → Prop) (n T : ℕ) (x₀ X lo hi : ℤ) (N : Past) (𝓕 : Set Frame) (Z : List Point) : Prop where
  good : (Frame.mk x₀ X lo hi).Good n Z
  small : ∀ F ∈ 𝓕, (F.box Z).length ≤ 2 * T ^ 2
  now : ∀ F ∈ 𝓕, N F 0 (F.box Z)
  sure : ∀ F ∈ 𝓕, ∀ k B, k ≤ T → N F k B → cov F B (F.box Z)

/-- The point `z` is in the frame. -/
def Frame.Has (F : Frame) (z : Point) : Prop := (F.x₀ < z.1 ∧ z.1 ≤ F.x₁) ∧ F.a < z.2 ∧ z.2 ≤ F.b

/-- One phase with the point `z`, from the past `N` to `N'`. -/
structure Passes (𝓕 : Set Frame) (z : Point) (N N' : Past) : Prop where
  here : ∀ F ∈ 𝓕, F.Has z → ∀ k B, N F k B → N' F (k + 1) B
  off : ∀ F ∈ 𝓕, ¬ F.Has z → ∀ k B, N F k B → N' F k B

/-- The frames that lie in the columns `a … b`. -/
def within (a b : ℤ) (𝓕 : Set Frame) : Set Frame := {F | F ∈ 𝓕 ∧ a ≤ F.x₀ ∧ F.x₁ ≤ b}

/-- A smaller box has the same points in both. -/
theorem box_within {F : Frame} {a b lo hi : ℤ} {Z : List Point} (hZ : ∀ z ∈ Z, lo < z.2 ∧ z.2 ≤ hi) (h : a ≤ F.x₀ ∧ F.x₁ ≤ b) : F.box ((Frame.mk a b lo hi).box Z) = F.box Z := by
  unfold Frame.box boxOf
  rw [List.filter_filter]
  refine List.filter_congr fun z hz => ?_
  have := hZ z hz
  rw [Bool.eq_iff_iff]
  simp only [WaveLIS.interior, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- **What is known of a grid is known of its columns `(a, b]`.** -/
theorem World.sub {x₀ X lo hi a b : ℤ} {N : Past} {𝓕 : Set Frame} {Z : List Point} (W : World cov n T x₀ X lo hi N 𝓕 Z) (h : x₀ ≤ a ∧ a ≤ b ∧ b ≤ X) :
    World cov n T a b lo hi N (within a b 𝓕) ((Frame.mk a b lo hi).box Z) := by
  have e : ∀ F ∈ within a b 𝓕, F.box ((Frame.mk a b lo hi).box Z) = F.box Z := fun F hF => box_within (fun z hz => (W.good.inside z hz).2) hF.2
  exact ⟨box_good W.good ⟨h.2.1, h.1, h.2.2⟩ ⟨rfl, rfl⟩, fun F hF => by rw [e F hF]; exact W.small F hF.1, fun F hF => by rw [e F hF]; exact W.now F hF.1,
    fun F hF k B hk hB => by rw [e F hF]; exact W.sure F hF.1 k B hk hB⟩

theorem Passes.sub {a b : ℤ} {N N' : Past} {𝓕 : Set Frame} {z : Point} (h : Passes 𝓕 z N N') : Passes (within a b 𝓕) z N N' :=
  ⟨fun F hF => h.here F hF.1, fun F hF => h.off F hF.1⟩

def Slab.frame (lo hi : ℤ) (s : Slab γ) : Frame := ⟨s.a, s.b, lo, hi⟩

/-- The piece for the points `Z` of the whole grid. -/
def Slab.seg (lo hi : ℤ) (Z : List Point) (s : Slab γ) : Seg γ := ⟨s.a, s.b, s.ver, (s.frame lo hi).box Z⟩

structure Slab.Is (V : KitInv ρ γ τ ν) (n T : ℕ) (lo hi : ℤ) (N : Past) (𝓕 : Set Frame) (Z : List Point) (s : Slab γ) : Prop where
  frame : s.frame lo hi ∈ 𝓕
  geo : V.geo s.ver (s.frame lo hi) ((s.frame lo hi).box Z) s.age
  base : N (s.frame lo hi) s.age (V.base s.ver)
  pts : ∃ k, s.pts.Is n s.a s.b ((s.frame lo hi).box Z) k ∧ k ≤ 2 * T ^ 2 + s.age

/-- The pieces are neighbours, from `x` to `X`. -/
def Path : ℤ → List (Slab γ) → ℤ → Prop
  | x, [], X => x = X
  | x, s :: ss, X => (s.a = x ∧ s.a < s.b) ∧ Path s.b ss X

/-- The segments after the column `x`. -/
def after (lo hi : ℤ) (Z : List Point) (ss : List (Slab γ)) (x : ℤ) : List (Seg γ) := (ss.filter fun s => decide (x ≤ s.a)).map (Slab.seg lo hi Z)

/-- The first column at `x` or later where a piece begins, or `X`: there the line of a source in the column `x` enters. -/
def entry : List (Slab γ) → ℤ → ℤ → ℤ
  | [], X, _ => X
  | s :: ss, X, x => if x ≤ s.a then s.a else entry ss X x

/-- The line enters with the scores from its source to its entry; they are `0` if the source is at a cut. -/
def Line.Is (V : KitInv ρ γ τ ν) (X lo hi : ℤ) (Z : List Point) (ss : List (Slab γ)) (L : Line ρ γ ν) : Prop :=
  Carries V L.src.2 hi (after lo hi Z ss L.src.1) (strip Z L.src.1 (entry ss X L.src.1) L.src.2) L.run.cells L.run.out

/-- Sources go northwest, inside the heights and the columns. -/
structure Sources (lo hi x₀ X : ℤ) (ps : List Point) : Prop where
  chain : ps.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2
  heights : ∀ p ∈ ps, lo ≤ p.2 ∧ p.2 ≤ hi
  range : ∀ p ∈ ps, x₀ ≤ p.1 ∧ p.1 ≤ X

/-- The sources strictly inside `(a, b]`. -/
def inside (a b : ℤ) (ps : List Point) : List Point := ps.filter fun p => decide (a < p.1 ∧ p.1 < b)

/-- The waves `es` are the changes of the vectors at the column `b`, for the sources `ps`. -/
def Changes (hi b : ℤ) (Z Z' : List Point) (ps : List Point) (es : List Wave) : Prop :=
  Match (fun (p : Point) (e : Wave) => ∀ j, p.2 ≤ j → j ≤ hi → strip Z' p.1 b p.2 j = strip Z p.1 b p.2 j + e.at j) ps es

structure Family.Is (V : KitInv ρ γ τ ν) (n T : ℕ) (x₀ X lo hi : ℤ) (N : Past) (𝓕 : Set Frame) (ps Z : List Point) (R : Family ρ γ ν) : Prop where
  axes : R.lo = lo ∧ R.hi = hi
  path : Path x₀ R.slabs X
  slabs : ∀ s ∈ R.slabs, s.Is V n T lo hi N 𝓕 Z
  sources : Sources lo hi x₀ X ps
  srcs : R.lines.map Line.src = ps
  lines : ∀ L ∈ R.lines, L.Is V X lo hi Z R.slabs

/-- No waves are needed if no source lies inside a piece, for example if all are at the left border. -/
theorem Changes.nil {hi a b : ℤ} {Z Z' ps : List Point} (h : ∀ p ∈ ps, p.1 ≤ a ∨ b ≤ p.1) : Changes hi b Z Z' (inside a b ps) [] := by
  rw [inside, List.filter_eq_nil_iff.2 fun p hp => by have := h p hp; simp; omega]; exact List.Forall₂.nil

/-- Waves for the columns `(a, b]` alone are waves for the whole grid. -/
theorem Changes.of_box {lo hi a b : ℤ} {Z Z' ps : List Point} {es : List Wave} (hZ : ∀ z ∈ Z, lo < z.2 ∧ z.2 ≤ hi) (hZ' : ∀ z ∈ Z', lo < z.2 ∧ z.2 ≤ hi) (hp : ∀ p ∈ ps, a ≤ p.1)
    (h : Changes hi b ((Frame.mk a b lo hi).box Z) ((Frame.mk a b lo hi).box Z') ps es) : Changes hi b Z Z' ps es := by
  have e : ∀ (W : List Point), (∀ z ∈ W, lo < z.2 ∧ z.2 ≤ hi) → ∀ p ∈ ps, ∀ j, strip ((Frame.mk a b lo hi).box W) p.1 b p.2 j = strip W p.1 b p.2 j := fun W hW p hp' j => by
    rw [← strip_box ⟨p.1, b, p.2, j⟩ W le_rfl le_rfl, ← box_within (F := ⟨p.1, b, p.2, j⟩) hW ⟨hp p hp', le_rfl⟩]
    exact (strip_box ⟨p.1, b, p.2, j⟩ ((Frame.mk a b lo hi).box W) le_rfl le_rfl).symm
  unfold Changes at h ⊢
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (fun j j1 j2 => by rw [← e Z hZ _ (by simp), ← e Z' hZ' _ (by simp)]; exact h1 j j1 j2) (ih (fun p hp' => hp p (by simp [hp'])) fun W hW p hp' => e W hW p (by simp [hp']))

/-! ### Neighbours -/

theorem Path.le {X : ℤ} : ∀ {ss : List (Slab γ)} {x : ℤ}, Path x ss X → x ≤ X
  | [], _, h => le_of_eq h
  | _ :: _, _, h => (h.1.1 ▸ h.1.2.le).trans h.2.le

theorem Path.between {X : ℤ} : ∀ {ss : List (Slab γ)} {x : ℤ}, Path x ss X → ∀ s ∈ ss, x ≤ s.a ∧ s.a < s.b ∧ s.b ≤ X
  | s :: ss, x, h, t, ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨h.1.1.ge, h.1.2, h.2.le⟩
    · have := h.2.between t ht; have := h.1; omega

theorem Path.split {X : ℤ} : ∀ {A : List (Slab γ)} {B : List (Slab γ)} {s : Slab γ} {x : ℤ}, Path x (A ++ s :: B) X → Path x A s.a ∧ s.a < s.b ∧ Path s.b B X
  | [], _, _, _, h => ⟨h.1.1.symm, h.1.2, h.2⟩
  | _ :: _, _, _, _, h => by obtain ⟨a, b, c⟩ := Path.split h.2; exact ⟨⟨h.1, a⟩, b, c⟩

theorem Path.swap {X : ℤ} : ∀ {A : List (Slab γ)} {B : List (Slab γ)} {s s' : Slab γ} {x : ℤ}, s'.a = s.a → s'.b = s.b → Path x (A ++ s :: B) X → Path x (A ++ s' :: B) X
  | [], _, _, _, _, h1, h2, h => ⟨⟨h1.trans h.1.1, by rw [h1, h2]; exact h.1.2⟩, by rw [h2]; exact h.2⟩
  | _ :: _, _, _, _, _, h1, h2, h => ⟨h.1, h.2.swap h1 h2⟩

theorem Path.row {X lo hi : ℤ} (Z : List Point) : ∀ {ss : List (Slab γ)} {x : ℤ}, Path x ss X → Row Z lo hi x (ss.map (Slab.seg lo hi Z)) X
  | [], _, h => h
  | _ :: _, _, h => ⟨⟨h.1.1, h.1.2.le, rfl⟩, h.2.row Z⟩

theorem entry_first {X x x₀ : ℤ} : ∀ {ss : List (Slab γ)}, Path x₀ ss X → x ≤ x₀ → entry ss X x = x₀
  | [], h, _ => h.symm
  | s :: ss, h, hx => by rw [entry, if_pos (by rw [h.1.1]; exact hx), h.1.1]

/-- From the entry on, the pieces are a path. -/
theorem Path.after {X x : ℤ} : ∀ {ss : List (Slab γ)} {x₀ : ℤ}, Path x₀ ss X → x ≤ X → x ≤ entry ss X x ∧ Path (entry ss X x) (ss.filter fun s => decide (x ≤ s.a)) X
  | [], _, _, hx => ⟨hx, rfl⟩
  | s :: ss, x₀, h, hx => by
    by_cases c : x ≤ s.a
    · have e : (s :: ss).filter (fun s => decide (x ≤ s.a)) = s :: ss := List.filter_eq_self.2 fun t ht => by
        have := (h.between t ht).1; have := h.1.1; simp; omega
      rw [e, entry, if_pos c]
      exact ⟨c, ⟨rfl, h.1.2⟩, h.2⟩
    · rw [List.filter_cons_of_neg (by simpa using c), entry, if_neg c]
      exact h.2.after hx

/-- The entry of a source in the last column of the pieces `A`, or before, does not see what follows. -/
theorem entry_append {X x x₀ y : ℤ} {B : List (Slab γ)} (hB : Path y B X) : ∀ {A : List (Slab γ)}, Path x₀ A y → x ≤ y → entry (A ++ B) X x = entry A y x
  | [], h, hx => by cases h; exact entry_first hB hx
  | s :: A, h, hx => by
    by_cases c : x ≤ s.a
    · rw [List.cons_append, entry, entry, if_pos c, if_pos c]
    · rw [List.cons_append, entry, entry, if_neg c, if_neg c]; exact entry_append hB h.2 hx

theorem entry_skip {X x : ℤ} {B : List (Slab γ)} : ∀ {A : List (Slab γ)}, (∀ s ∈ A, s.a < x) → entry (A ++ B) X x = entry B X x
  | [], _ => rfl
  | s :: A, h => by rw [List.cons_append, entry, if_neg (not_le.2 (h s (by simp)))]; exact entry_skip fun t ht => h t (by simp [ht])

theorem entry_le {X x : ℤ} : ∀ {ss : List (Slab γ)} {x₀ : ℤ}, Path x₀ ss X → ∀ s ∈ ss, x ≤ s.a → entry ss X x ≤ s.a
  | t :: ss, x₀, h, s, hs, hx => by
    rw [entry]
    split_ifs with c
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact le_rfl
      · have := h.2.between s hs; have := h.1; omega
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact absurd hx c
      · exact entry_le h.2 s hs hx

theorem entry_swap {X x : ℤ} {s s' : Slab γ} (h : s'.a = s.a) {B : List (Slab γ)} : ∀ A : List (Slab γ), entry (A ++ s' :: B) X x = entry (A ++ s :: B) X x
  | [] => by simp only [List.nil_append, entry, h]
  | t :: A => by simp only [List.cons_append, entry, entry_swap h A]

theorem after_mem {lo hi x : ℤ} {Z : List Point} {ss : List (Slab γ)} {s : Seg γ} (h : s ∈ after lo hi Z ss x) : ∃ t ∈ ss, s = t.seg lo hi Z := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
  exact ⟨t, (List.mem_filter.1 ht).1, rfl⟩

theorem after_append {lo hi x : ℤ} {Z : List Point} (A : List (Slab γ)) (s : Slab γ) (B : List (Slab γ)) :
    after lo hi Z (A ++ s :: B) x = if x ≤ s.a then after lo hi Z A x ++ s.seg lo hi Z :: after lo hi Z B x else after lo hi Z A x ++ after lo hi Z B x := by
  unfold after
  rw [List.filter_append, List.map_append, List.filter_cons]
  split_ifs with h1 h2 h2 <;> simp_all

theorem after_length {lo hi x : ℤ} {Z : List Point} (ss : List (Slab γ)) : (after lo hi Z ss x).length ≤ ss.length := by
  rw [after, List.length_map]; exact List.length_filter_le _ _

theorem Slab.Is.live {lo hi : ℤ} {N : Past} {𝓕 : Set Frame} {Z : List Point} {s : Slab γ} (h : s.Is V n T lo hi N 𝓕 Z) : Live V lo hi (s.seg lo hi Z) := ⟨s.age, h.geo⟩

theorem after_live {lo hi x : ℤ} {N : Past} {𝓕 : Set Frame} {Z : List Point} {ss : List (Slab γ)} (h : ∀ s ∈ ss, s.Is V n T lo hi N 𝓕 Z) :
    ∀ s ∈ after lo hi Z ss x, Live V lo hi s := fun s hs => by
  obtain ⟨t, ht, rfl⟩ := after_mem hs; exact (h t ht).live

/-- **A phase with no point in the family** leaves it right. -/
theorem Family.Is.idle {x₀ X lo hi : ℤ} {N N' : Past} {𝓕 : Set Frame} {ps Z : List Point} {R : Family ρ γ ν} (H : R.Is V n T x₀ X lo hi N 𝓕 ps Z) {z : Point}
    (hN : Passes 𝓕 z N N') (hz : ¬ ((x₀ < z.1 ∧ z.1 ≤ X) ∧ lo < z.2 ∧ z.2 ≤ hi)) : R.Is V n T x₀ X lo hi N' 𝓕 ps Z where
  axes := H.axes
  path := H.path
  slabs s hs := let h := H.slabs s hs; ⟨h.frame, h.geo, hN.off _ h.frame (fun e => hz ⟨by
    have h1 : s.a < z.1 ∧ z.1 ≤ s.b := e.1
    have := H.path.between s hs; omega, e.2⟩) _ _ h.base, h.pts⟩
  sources := H.sources
  srcs := H.srcs
  lines := H.lines

/-- **The last vector of a line** has the scores from its source to the right border. -/
theorem Family.Is.last {x₀ X lo hi : ℤ} {N : Past} {𝓕 : Set Frame} {ps Z : List Point} {R : Family ρ γ ν} (H : R.Is V n T x₀ X lo hi N 𝓕 ps Z) (hZ : Sorted Z)
    {p : Point} (hp : p ∈ ps) {j : ℤ} (h1 : p.2 ≤ j) (h2 : j ≤ hi) : last p.2 (after lo hi Z R.slabs p.1) (strip Z p.1 (entry R.slabs X p.1) p.2) j = strip Z p.1 X p.2 j :=
  have h := H.path.after (H.sources.range p hp).2
  last_source hZ (H.sources.heights p hp).1 _ _ X h.1 (h.2.row Z) j h1 h2

theorem carries_last {l hi : ℤ} : ∀ (ss : List (Seg γ)) {w : ℤ → ℤ} {cs : List (Cell ρ γ ν)} {o : ρ}, Carries V l hi ss w cs o → V.vec o l hi (Route.last l ss w)
  | [], _, _, _, h => h.2
  | _ :: ss, _, _, _, h => by obtain ⟨c, cs', -, -, -, -, h⟩ := h; exact carries_last ss h

/-- Reading a last vector. -/
theorem Family.Is.read (G : K.Good V cov n T κ) {x₀ X lo hi : ℤ} {N : Past} {𝓕 : Set Frame} {ps Z : List Point} {R : Family ρ γ ν}
    (H : R.Is V n T x₀ X lo hi N 𝓕 ps Z) (hZ : Sorted Z) {L : Line ρ γ ν} (hL : L ∈ R.lines) {j : ℤ} (h1 : L.src.2 ≤ j) (h2 : j ≤ hi) :
    (K.rd L.run.out j).val = strip Z L.src.1 X L.src.2 j ∧ (K.rd L.run.out j).cost ≤ κ := by
  obtain ⟨a, b⟩ := G.rd (carries_last _ (H.lines L hL)) h1 h2
  exact ⟨a.trans (H.last hZ (by rw [← H.srcs]; exact List.mem_map_of_mem hL) h1 h2), b⟩

end RangeLIS.BelowHalf.Route
