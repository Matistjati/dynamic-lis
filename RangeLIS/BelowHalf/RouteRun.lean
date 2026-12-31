module

public import RangeLIS.BelowHalf.FrameCover
public import RangeLIS.BelowHalf.RouteChunks
public import RangeLIS.BelowHalf.RouteGood

/-!
# Parts 8 and 9: every run that is fixed in advance satisfies the hypotheses of the routes

A run is a `Ctx` (`FrameSpec.lean`). `C.view o l w t`: its points at the date `t` with heights in `(l, w]`, as they are (`o = false`) or after half a turn (`o = true`).
`C.past o t F k B`: `B` are the points in `F` at some date `s ≤ t`, and at most `k` phases from `s` to `t` had their point in `F`.

* **`Ctx.world`**: `World` holds at every date, with the certificates of `Ctx.covered`, for all frames of width at most `d ≤ 2 T²`.
* **`Ctx.passes`**, `Ctx.turns`: one phase of the run.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open Steps WaveLIS
open Route (Past World Passes spotOf)
open Piece (Turns Covered)
open Odds (gridAt gridN between headAt)
open Scale (side)

variable {a c : ℕ}

/-- The certificates of pieces with scale `T = R ^ 4`, on a grid with coordinates below `gridN n`. -/
def Ctx.cov (C : Ctx a c) (F : Route.Frame) (Z₀ Z : List Point) : Prop := Covered (spotOf (gridN C.n) (side C.n ^ 4) C.ws F 0) Z₀ Z

def Ctx.view (C : Ctx a c) (o : Bool) (l w : ℤ) (t : ℕ) : List Point := (Route.Frame.mk 0 (wide C.f) l w).box (gridAt C.n C.f C.zs o t)

def Ctx.past (C : Ctx a c) (o : Bool) (t : ℕ) : Past := fun F k B =>
  ∃ s ≤ t, B = F.box (gridAt C.n C.f C.zs o s) ∧ (between C.n C.f C.zs o s t (F.x₀, F.a) (F.x₁, F.b)).length ≤ k

/-- The frames with the heights `l … w` that are at most `d` wide. -/
def Ctx.frames (C : Ctx a c) (l w d : ℤ) : Set Route.Frame := {F | (0 ≤ F.x₀ ∧ F.x₀ ≤ F.x₁ ∧ F.x₁ ≤ wide C.f) ∧ F.x₁ - F.x₀ ≤ d ∧ F.a = l ∧ F.b = w}

/-- Frames inside of a frame. -/
theorem box_box {F G : Route.Frame} (h : (F.x₀ ≤ G.x₀ ∧ G.x₁ ≤ F.x₁) ∧ F.a ≤ G.a ∧ G.b ≤ F.b) (Z : List Point) : G.box (F.box Z) = G.box Z := by
  unfold Route.Frame.box boxOf
  rw [List.filter_filter]
  refine List.filter_congr fun z _ => ?_
  rw [Bool.eq_iff_iff]
  simp only [WaveLIS.interior, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem Ctx.has {F : Route.Frame} {z : Point} : interior (F.x₀, F.a) (F.x₁, F.b) z = true ↔ F.Has z := by
  simp only [WaveLIS.interior, decide_eq_true_eq, Route.Frame.Has]; tauto

theorem Ctx.passes (C : Ctx a c) (o : Bool) (𝓕 : Set Route.Frame) {t : ℕ} (h : t < C.zs.length) : Passes 𝓕 (headAt C.n C.f o C.zs[t]) (C.past o t) (C.past o (t + 1)) := by
  have step : ∀ (F : Route.Frame) (s : ℕ), s ≤ t → between C.n C.f C.zs o s (t + 1) (F.x₀, F.a) (F.x₁, F.b) =
      between C.n C.f C.zs o s t (F.x₀, F.a) (F.x₁, F.b) ++ [C.zs[t]].filter fun z => interior (F.x₀, F.a) (F.x₁, F.b) (headAt C.n C.f o z) := fun F s hs => by
    unfold between
    rw [List.take_succ_eq_append_getElem h, List.drop_append_of_le_length (by rw [List.length_take]; omega), List.filter_append]
  refine ⟨fun F _ hz k B ⟨s, s1, s2, s3⟩ => ⟨s, by omega, s2, ?_⟩, fun F _ hz k B ⟨s, s1, s2, s3⟩ => ⟨s, by omega, s2, ?_⟩⟩
  · rw [step F s s1, List.length_append]
    have := List.length_filter_le (fun z => interior (F.x₀, F.a) (F.x₁, F.b) (headAt C.n C.f o z)) [C.zs[t]]
    simp only [List.length_singleton] at this; omega
  · have e : interior (F.x₀, F.a) (F.x₁, F.b) (headAt C.n C.f o C.zs[t]) = false := by
      by_contra e; exact hz (Ctx.has.1 (by simpa using e))
    rw [step F s s1]
    simpa [e] using s3

theorem Ctx.turns (C : Ctx a c) (o : Bool) {t : ℕ} (h : t < C.zs.length) : Turns C.zs[t].fill (headAt C.n C.f o C.zs[t]) (gridAt C.n C.f C.zs o t) (gridAt C.n C.f C.zs o (t + 1)) := by
  have hn := C.next h
  have s1 := C.sorted t
  have s2 := C.sorted (t + 1)
  cases o with
  | false => exact hn
  | true =>
    change Turns C.zs[t].fill (turnP (wide C.f) (2 * C.n) C.zs[t].head) (turn (wide C.f) (2 * C.n) (C.pts t)) (turn (wide C.f) (2 * C.n) (C.pts (t + 1)))
    unfold Turns
    split_ifs at hn ⊢ with hf
    · exact ⟨Odds.mem_turn.2 hn.1, by conv_lhs => rw [hn.2, turn_erase _ _ s2]⟩
    · exact ⟨Odds.mem_turn.2 hn.1, by conv_lhs => rw [hn.2, turn_erase _ _ s1]⟩

theorem pointsFrom_snd : ∀ (f : Slots) (k : ℕ), (pointsFrom k f).map Prod.snd = (owners f).map fun p : ℕ => 2 * (p : ℤ) + 2
  | [], _ => rfl
  | none :: f, k => pointsFrom_snd f (k + 1)
  | some p :: f, k => by
    have h := pointsFrom_snd f (k + 1)
    simp only [pointsFrom, List.map_cons, h]; rfl

/-- All heights are different. -/
theorem Ctx.heights (C : Ctx a c) (o : Bool) (t : ℕ) : ((gridAt C.n C.f C.zs o t).map Prod.snd).Nodup := by
  have h : ((C.pts t).map Prod.snd).Nodup := by
    rw [Ctx.pts, gridOf, pointsFrom_snd]
    exact List.Nodup.map (fun p q (e : 2 * (p : ℤ) + 2 = 2 * (q : ℤ) + 2) => by omega) (C.legal.proper C.proper t).1
  cases o with
  | false => exact h
  | true =>
    change ((turn (wide C.f) (2 * C.n) (C.pts t)).map Prod.snd).Nodup
    rw [turn, List.map_reverse, List.nodup_reverse, List.map_map,
      show Prod.snd ∘ turnP (wide C.f) (2 * C.n) = (fun y : ℤ => 2 * (C.n : ℤ) + 1 - y) ∘ Prod.snd from funext fun z => by simp [turnP], ← List.map_map]
    exact h.map fun x y (e : 2 * (C.n : ℤ) + 1 - x = 2 * (C.n : ℤ) + 1 - y) => by omega

/-- At most one point in each column. -/
theorem box_length {F : Route.Frame} {Z : List Point} (hZ : Sorted Z) (h : F.x₀ ≤ F.x₁) : ((F.box Z).length : ℤ) ≤ F.x₁ - F.x₀ := by
  have hs : Sorted (F.box Z) := sorted_box _ _ hZ
  have nd : ((F.box Z).map Prod.fst).Nodup := List.pairwise_map.2 (List.Pairwise.imp (fun h => ne_of_lt h) hs)
  have sub : ((F.box Z).map Prod.fst).toFinset ⊆ Finset.Ioc F.x₀ F.x₁ := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    have := of_decide_eq_true (List.mem_filter.1 hz).2
    exact Finset.mem_Ioc.2 ⟨this.1, this.2.2.1⟩
  have := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd, List.length_map, Int.card_Ioc] at this
  omega

theorem Ctx.world (C : Ctx a c) (o : Bool) {l w d : ℤ} (hy : 0 ≤ l ∧ l ≤ w ∧ w ≤ 2 * C.n) (hd : d ≤ 2 * (side C.n ^ 4) ^ 2) {t : ℕ} (ht : t ≤ C.zs.length) :
    World C.cov (gridN C.n) (side C.n ^ 4) 0 (wide C.f) l w (C.past o t) (C.frames l w d) (C.view o l w t) := by
  have sG := Odds.sorted_gridAt C.n C.f C.zs o t
  have wd : 0 ≤ wide C.f ∧ wide C.f < gridN C.n := ⟨by unfold wide; positivity, C.wide_lt⟩
  have inn : ∀ F ∈ C.frames l w d, ∀ Z : List Point, F.box ((Route.Frame.mk 0 (wide C.f) l w).box Z) = F.box Z := fun F hF Z =>
    box_box ⟨⟨hF.1.1, hF.1.2.2⟩, hF.2.2.1.ge, hF.2.2.2.le⟩ Z
  have hN : (2 * C.n : ℤ) ≤ gridN C.n := by unfold gridN; push_cast; omega
  refine ⟨⟨⟨wd.1, by simp only; omega⟩, ⟨hy.1, hy.2.1, hy.2.2.trans hN⟩, sorted_box _ _ sG, ?_, fun z hz => ?_⟩, fun F hF => ?_, fun F hF => ?_, fun F hF k B hk hB => ?_⟩
  · exact (C.heights o t).sublist (List.filter_sublist.map _)
  · have := of_decide_eq_true (List.mem_filter.1 hz).2
    exact ⟨⟨this.1, this.2.2.1⟩, this.2.1, this.2.2.2⟩
  · unfold Ctx.view
    rw [inn F hF]
    have := box_length (F := F) sG hF.1.2.1
    have := hF.2.1
    zify; omega
  · refine ⟨t, le_rfl, inn F hF _, ?_⟩
    unfold between
    rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]; simp
  · obtain ⟨s, s1, rfl, s3⟩ := hB
    unfold Ctx.view
    rw [inn F hF]
    have R2 := Scale.two_le_side C.n
    obtain ⟨⟨f1, f2, f3⟩, -, rfl, rfl⟩ := hF
    exact C.covered o (q := spotOf (gridN C.n) (side C.n ^ 4) C.ws F 0) s1 ht rfl (by change 0 < side C.n ^ 4; positivity) rfl ⟨f1, f2, f3⟩ hy (s3.trans hk)

/-- **The scale fits**: with `gridN n = 64 (n + 2)` as the bound of all sizes; with `n` it would be false for small arrays (`n = 1`, `R = 2`, `T = 16`). -/
theorem scale_le {n : ℕ} (hn : 1 ≤ n) : side n ^ 4 ≤ gridN n := by
  have h1 := Scale.pow_side_le hn
  have h2 : side n ^ 4 * side n ^ 4 ≤ side n ^ 9 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by have := Scale.two_le_side n; omega) (by norm_num)
  unfold gridN
  by_contra h
  nlinarith

end RangeLIS.BelowHalf.Frame
