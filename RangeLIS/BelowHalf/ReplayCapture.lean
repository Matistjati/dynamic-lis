module

public import RangeLIS.BelowHalf.ReplayGood

/-!
# Part 9: the capture

`Low.capture`: pieces of `fwd` of age `⌈T/2⌉` or more are installed anew; then one strand for each level of `q` is made from the actual line of `(0, l)`, whose weights are `0`, the level `q(l)`.

* `Low.Half.root`: the last vector of the reflected family, read as `q`.
* **`Low.capture_spec`**: all copies are right, the log is empty, all pieces are younger than `⌈T/2⌉`. With `C = fresh κ T 1 g` and `S = sweepCost`:
  `steps + C · ages after / ⌈T/2⌉ ≤ C · ages before / ⌈T/2⌉ + S + g + 2 κ + 2`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS
open Piece (Turns)
open DynLIS.CubeOuter (lg)

variable {ρ γ τ ν : Type} {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Point → List Point → Prop} {n T D Q κ g : ℕ}
  {X Y l c w : ℤ} {N N' M M' : Past} {𝓕 𝓕' : Set Frame} {Z Z' : List Point} {z : Point} {up : Bool}

/-- The steps for all copies at `g` pieces, for at most `Q + 1` levels. -/
def sweepCost (κ n g Q : ℕ) : ℕ := ((2 * κ + 1) * (g + 1) + lg n * (κ + 1) + 3) * (Q + 1)

/-- From an account with a factor to one with a quotient. -/
theorem account_div {x a b B m : ℕ} (hm : 1 ≤ m) (h : x * m + a ≤ B * m + b) : x + a / m ≤ B + b / m := by
  have e : ∀ u v : ℕ, (u * m + v) / m = u + v / m := fun u v => by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.add_comm]
  rw [← e, ← e]; exact Nat.div_le_div_right h

theorem lines_one {R : Family ρ γ ν} {p : Point} (h : R.lines.map Line.src = [p]) : ∃ L, R.lines = [L] ∧ L.src = p := by
  obtain ⟨L, Ls, e, h1, h2⟩ := List.map_eq_cons_iff.1 h
  exact ⟨L, by rw [e, List.map_eq_nil_iff.1 h2], h1⟩

/-- A line from the left border goes through all pieces. -/
theorem after_all {lo hi : ℤ} {ss : List (Slab γ)} {x : ℤ} (h : Path x ss X) : after lo hi Z ss x = ss.map (Slab.seg lo hi Z) := by
  unfold after
  rw [List.filter_eq_self.2 fun s hs => by simpa using (h.between s hs).1]

/-- **The last vector of the reflected family** is `q`. -/
theorem Low.Half.root (G : K.Good V cov n T κ) (F : Low.Fits n T D κ X Y l c w) (hZ : Sorted (lowTurn X Y l c Z)) {L : Low ρ γ τ ν} (H : L.Half V n T X Y l c w N M 𝓕 𝓕' Z) :
    ∃ B, L.rot.lines = [B] ∧ V.vec B.run.out (Y - c) (Y - l) (fun u => qOf X c Z (Y - u)) := by
  obtain ⟨B, b1, b2⟩ := lines_one H.rot.srcs
  refine ⟨B, b1, ?_⟩
  have h := carries_last _ (H.rot.lines B (by rw [b1]; simp))
  rw [b2] at h
  refine G.vec_congr h fun u u1 u2 => ?_
  have u3 : Y - c ≤ u := u1
  rw [H.rot.last hZ (p := (0, Y - c)) (by simp) u1 u2, ← qOf_turn Z X Y (l := l) (t := Y - u) (by omega) (by omega), sub_sub_cancel]

theorem Low.capture_spec (G : K.Good V cov n T κ) (F : Low.Fits n T D κ X Y l c w) (W : Low.Day cov n T Q X Y l c w N M 𝓕 𝓕' Z) {L : Low ρ γ τ ν}
    (H : L.Half V n T X Y l c w N M 𝓕 𝓕' Z) (hT : ∀ s ∈ L.fwd.slabs, s.age ≤ T) (hg : L.fwd.slabs.length = g) : let r := L.capture K T
    r.val.Is V n T D X Y l c w N M 𝓕 𝓕' Z ∧ (r.val.fwd = (L.fwd.refresh K ((T + 1) / 2)).val ∧ r.val.fwd.slabs.length = g ∧ r.val.rot = L.rot ∧ r.val.count = 0) ∧
      r.cost + fresh κ T 1 g * ages r.val.fwd.slabs / ((T + 1) / 2) ≤ fresh κ T 1 g * ages L.fwd.slabs / ((T + 1) / 2) + (sweepCost κ n g Q + g + κ + 2) := by
  obtain ⟨⟨hX, hXn⟩, ⟨hl, hlc⟩, hcw, hwY, hYn⟩ := F.axes
  have hZ := W.fwd.good.sorted
  have T1 := G.pos.2
  have m1 : 1 ≤ (T + 1) / 2 := by omega
  obtain ⟨a1, a2, a3, a4⟩ := Family.refresh_spec G W.fwd F.log m1 H.fwd hT (by simpa using T1)
  simp only [List.length_singleton, hg] at a4
  have a4' := account_div m1 a4
  obtain ⟨B, b1, b2⟩ := H.root G F W.rot.good.sorted
  generalize hf : L.fwd.refresh K ((T + 1) / 2) = f at *
  obtain ⟨A, c1, c2⟩ := lines_one a1.srcs
  obtain ⟨v1, v2⟩ := G.rd (t := Y - l) b2 (by omega) le_rfl
  rw [sub_sub_cancel] at v1
  have q0 : 0 ≤ qOf X c Z l := strip_nonneg _ _ _ _ _
  have qQ : qOf X c Z l ≤ Q := by rw [qOf, min_eq_left hlc]; exact W.low
  -- the actual line is the copy of the highest level
  have hF := qOf_falls hZ X c l w
  have hA := a1.lines A (by rw [c1]; simp)
  have hw : strip Z 0 (entry f.val.slabs X 0) l = fun _ => 0 := by
    rw [entry_first a1.path le_rfl]; exact funext fun j => strip_flat Z 0 0 (Or.inr le_rfl)
  have hlive := after_live (x := 0) a1.slabs
  rw [Line.Is, c2] at hA
  simp only [hw] at hA
  have hA' : Carries V l w (f.val.slabs.map (Slab.seg l w Z)) (level (qOf X c Z) ((qOf X c Z l).toNat : ℤ)) A.run.cells A.run.out := by
    rw [after_all a1.path] at hA hlive
    refine carries_congr G hlive (fun t t1 t2 => ?_) hA
    have := hF l t le_rfl t1 t2
    rw [level, min_eq_left (by omega)]
  rw [after_all a1.path] at hlive
  have h0 : ∀ t, c ≤ t → t ≤ w → qOf X c Z t = 0 := fun t t1 _ => qOf_zero _ _ t1
  obtain ⟨⟨s1, s2⟩, s3⟩ := sweep_spec G (qr := fun t => K.rd B.run.out (Y - t)) (κ' := κ) hlc hcw (by omega) hF h0 (fun t t1 t2 => by
    obtain ⟨x, y⟩ := G.rd (t := Y - t) b2 (by omega) (by omega)
    exact ⟨by rw [x, sub_sub_cancel], y⟩) hlive (qOf X c Z l).toNat A.run hA'
  generalize hS : sweep K (fun t => K.rd B.run.out (Y - t)) l c (qOf X c Z l).toNat A.run = S at *
  have hval : (L.capture K T).val = { L with fwd := f.val, saved := S.val.toArray, q₀ := B.run.out, log := [], count := 0 } := by
    simp only [Low.capture, val_bind, hf, c1, b1, H.axes.2.1, H.axes.2.2.1, H.axes.2.2.2, v1, hS, val_toArrayL, val_pure]
  have hcost : (L.capture K T).cost = f.cost + ((K.rd B.run.out (Y - l)).cost + (S.cost + (toArrayL S.val).cost)) := by
    simp only [Low.capture, val_bind, cost_bind, hf, c1, b1, H.axes.2.1, H.axes.2.2.1, H.axes.2.2.2, v1, hS, val_toArrayL, cost_pure, add_zero]
  simp only [hval, hcost]
  refine ⟨⟨⟨H.axes, a1, H.rot, H.young⟩, ⟨rfl, F.half.1⟩, fun s hs => by simpa using a2 s hs, Low.now X l c w Z f.val, rfl, b2, fun i i1 i2 => ?_⟩, ⟨trivial, a3.trans hg, trivial, trivial⟩, ?_⟩
  · obtain ⟨s', d1, d2⟩ := copy_of_sweep (i := i) (k := (qOf X c Z l).toNat) (by omega) hF (strip_nonneg _ _ _ _ _) i1 (i2.trans hcw) s2
    exact ⟨s', by simpa [Low.now] using d1, d2⟩
  · have hlen : (f.val.slabs.map (Slab.seg l w Z)).length = g := by rw [List.length_map]; exact a3.trans hg
    rw [hlen] at s3
    have hk : (qOf X c Z l).toNat + 1 ≤ Q + 1 := by omega
    have h1 := Nat.mul_le_mul_left ((2 * κ + 1) * (g + 1) + lg n * (κ + 1) + 2) hk
    have h2 : sweepCost κ n g Q = ((2 * κ + 1) * (g + 1) + lg n * (κ + 1) + 2) * (Q + 1) + (Q + 1) := by unfold sweepCost; ring
    rw [cost_toArrayL, s1, h2]
    generalize ((2 * κ + 1) * (g + 1) + lg n * (κ + 1) + 2) * (Q + 1) = y at *
    omega

end RangeLIS.BelowHalf.Route
