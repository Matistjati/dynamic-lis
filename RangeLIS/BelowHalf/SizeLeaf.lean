module

public import RangeLIS.BelowHalf.FinalDefs
public import RangeLIS.BelowHalf.SizeFrame
public import RangeLIS.BelowHalf.SizeInside

/-!
# The size of the numbers in the leaves of `rangeLisS`, on every tape

**`LeafSize env L k x`**: the state `x` of `leafTerms` after `k` phases, if it began with at most `L` points. A leaf is a small piece without names; the points since the last installation are kept in
three lists. So its numbers are

* the spot: columns `0 … env.X`, heights between `-H` and `H`, with `H = leafH n = 2 ^ 10 (n + 2)`,
* the points of the three lists: columns and heights between `-H` and `H`, and at most `L + k` of them,
* the age, below `T`,
* what the installation has made (`Small`, `Near`): readings of the new indices at most `base H n'`, coordinates of terms, dividers, marks and selectors at most `2 H + 4`, numbers of the terms at
  most `1 + 6 (2 H + 1) ^ 3`,
* the range of the table of the present indices (`Slim`),
* the insides of all indices, those of the installation and the present ones: at most `k` events (`Aged`, `SizeInside.lean`).

`leaf_new`: the birth. `leaf_push`: one phase, also one that installs again: `mergeS` gives points that were there before. For any random words, and any points of the grid, right or wrong.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open scoped Scale
open Steps WaveLIS
open Piece (innerK Small Inst Geo build_small build_near build_slim edit_slim base)

/-- All coordinates in the leaves. -/
def leafH (n : ℕ) : ℕ := 2 ^ 10 * (n + 2)

/-- Numbers of terms. -/
def termsN (H : ℕ) : ℕ := 1 + 6 * (2 * H + 1) * (2 * H + 1) ^ 2

/-- Points with coordinates between `-H` and `H`. -/
def Spread (H : ℕ) (Z : List Point) : Prop := ∀ z ∈ Z, |z.1| ≤ H ∧ |z.2| ≤ H

/-- **The state of a leaf after `k` phases.** -/
structure LeafSize (env : Env) (L k : ℕ) (x : leafTerms.State) : Prop where
  spot : ∃ t : Term, x.q = leafSpot env t ∧ |t.l| ≤ leafH env.n ∧ |t.w| ≤ leafH env.n
  base : Spread (leafH env.n) x.base
  ins : Spread (leafH env.n) x.ins
  outs : Spread (leafH env.n) x.outs
  few : x.base.length + x.ins.length ≤ L + k ∧ x.outs.length ≤ k
  age : x.age ≤ T⟮env.R⟯
  made : Small innerK x.q (noInk x.q) x.s 0 (Piece.base (leafH env.n) x.q.n) (2 * leafH env.n + 2)
  terms : ∀ e ∈ x.s.p.entries, e.In (leafH env.n + 2) x.base 0 (termsN (leafH env.n))
  near : Piece.Near (2 * leafH env.n + 2) x.s
  table : x.g.Slim (2 * leafH env.n + 2)
  inside : Piece.Aged (leafH env.n) x.q.n k x.s x.g

/-! ### `mergeS` -/

theorem less_sub : ∀ (A B : List Point), (lessS A B).val.Sublist A
  | [], _ => by simp [lessS]
  | z :: A, [] => by simp [lessS]
  | z :: A, b :: B => by
    simp only [lessS, val_bind, val_ite]
    split_ifs
    · exact (less_sub A B).trans (List.sublist_cons_self _ _)
    · exact (less_sub A (b :: B)).cons₂ z

/-- The points at an installation were there before. -/
theorem merge_sub (base ins outs : List Point) : (∀ z ∈ (mergeS base ins outs).val, z ∈ ins ∨ z ∈ base) ∧ (mergeS base ins outs).val.length ≤ ins.length + base.length := by
  simp only [mergeS, val_bind, val_appendL, val_lenL, val_ofPair]
  have s := less_sub (msort lexLe (ins ++ base).length (ins ++ base)).1 (msort lexLe outs.length outs).1
  refine ⟨fun z hz => ?_, ?_⟩
  · exact List.mem_append.1 ((msort_perm _ _ _).mem_iff.1 (s.subset hz))
  · have := s.length_le
    rw [msort_length] at this
    exact this.trans (List.length_append ..).le

/-! ### The life of a leaf -/

theorem install_size {env : Env} (hX : env.X ≤ 2 * leafH env.n) {L k : ℕ} (hL : L + k ≤ 2 * leafH env.n + 1) {t : Term} (h1 : |t.l| ≤ leafH env.n) (h2 : |t.w| ≤ leafH env.n) {Z : List Point}
    (hZ : Spread (leafH env.n) Z) (hl : Z.length ≤ L + k) : LeafSize env L k (Frame.install innerK (leafSpot env t) Z).val := by
  obtain ⟨b1, b2⟩ := build_small (H := leafH env.n) (leafSpot env t) (noInk (leafSpot env t)) (Z := Z) (by change |(env.X : ℤ) - 0| ≤ _; rw [abs_le]; push_cast; omega) h1 h2 (fun z hz => (hZ z hz).2)
    (hl.trans hL)
  have b3 := build_near innerK (leafSpot env t) (noInk (leafSpot env t)) (Z := Z) h1 h2 (fun z hz => ⟨(hZ z hz).1.trans (by omega), (hZ z hz).2⟩) (hl.trans hL)
    (by change |(0 : ℤ)| ≤ _; rw [abs_zero]; have : (0 : ℤ) ≤ leafH env.n := Int.natCast_nonneg _; linarith) (by change |(0 : ℤ)| ≤ _; rw [abs_zero]; have : (0 : ℤ) ≤ leafH env.n := Int.natCast_nonneg _; linarith)
  exact ⟨⟨t, rfl, h1, h2⟩, hZ, fun z hz => by simp [Frame.install] at hz, fun z hz => by simp [Frame.install] at hz, ⟨by simpa [Frame.install] using hl, by simp [Frame.install]⟩, Nat.zero_le _,
    ⟨fun i z => by simp [noInk], b1, fun e he => (b2 e he).1⟩, fun e he => (b2 e he).2, b3,
    build_slim innerK (leafSpot env t) (noInk (leafSpot env t)) h1 h2 (fun z hz => (hZ z hz).2) (hl.trans hL),
    (Piece.build_aged (leafSpot env t) (noInk (leafSpot env t)) (Z := Z) (by change |(0 : ℤ)| ≤ _; rw [abs_zero]; have : (0 : ℤ) ≤ leafH env.n := Int.natCast_nonneg _; linarith) (by change |(env.X : ℤ) - 0| ≤ _; rw [abs_le]; omega) h1 h2
      (fun z hz => ⟨(hZ z hz).1.trans (by omega), (hZ z hz).2⟩) (hl.trans hL)).mono (Nat.zero_le k)⟩

/-- **The birth.** -/
theorem leaf_new {env : Env} (hX : env.X ≤ 2 * leafH env.n) {L : ℕ} (hL : L ≤ 2 * leafH env.n + 1) {e : Entry} (h1 : |e.term.l| ≤ leafH env.n) (h2 : |e.term.w| ≤ leafH env.n)
    (hZ : Spread (leafH env.n) e.pts) (hl : e.pts.length ≤ L) : LeafSize env L 0 (leafTerms.build env e).val :=
  install_size hX (k := 0) hL h1 h2 hZ hl

/-- **One phase**, right or wrong. -/
theorem leaf_push {env : Env} (hX : env.X ≤ 2 * leafH env.n) {L k : ℕ} (hL : L + (k + 1) ≤ 2 * leafH env.n + 1) {x : leafTerms.State} (h : LeafSize env L k x) {z : Point}
    (hz : |z.1| ≤ leafH env.n ∧ |z.2| ≤ leafH env.n) (up : Bool) : LeafSize env L (k + 1) (leafTerms.edit env x z up).val := by
  obtain ⟨t, q, t1, t2⟩ := h.spot
  have one : ∀ {Z : List Point}, Spread (leafH env.n) Z → Spread (leafH env.n) (z :: Z) := fun hZ p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ hz) (hZ p)
  have i1 : Spread (leafH env.n) (if up then z :: x.ins else x.ins) := by split_ifs <;> first | exact one h.ins | exact h.ins
  have o1 : Spread (leafH env.n) (if up then x.outs else z :: x.outs) := by split_ifs <;> first | exact one h.outs | exact h.outs
  have i2 : (if up then z :: x.ins else x.ins).length ≤ x.ins.length + 1 := by split_ifs <;> simp
  have o2 : (if up then x.outs else z :: x.outs).length ≤ x.outs.length + 1 := by split_ifs <;> simp
  have f1 := h.few.1
  have f2 := h.few.2
  change LeafSize env L (k + 1) (LeafSt.push innerK x z up).val
  simp only [LeafSt.push, val_bind]
  by_cases a : x.age + 1 < x.q.T
  · rw [if_pos a]
    simp only [val_bind, val_pure]
    exact ⟨h.spot, h.base, i1, o1, ⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; rw [q, leafSpot_eq] at a; exact a.le, h.made, h.terms, h.near, edit_slim h.table z up, (Piece.edit_aged h.inside z up).1⟩
  · rw [if_neg a]
    obtain ⟨m1, m2⟩ := merge_sub x.base (if up then z :: x.ins else x.ins) (if up then x.outs else z :: x.outs)
    simp only [val_bind]
    rw [q]
    exact install_size hX hL t1 t2 (fun p hp => (m1 p hp).elim (i1 p) (h.base p)) (by omega)

end RangeLIS.BelowHalf.Frame
