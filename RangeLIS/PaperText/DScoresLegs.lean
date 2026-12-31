import RangeLIS.PaperText.DScoresShort
import RangeLIS.PaperText.DLayerSteps

/-!
# (F2) for the program: the structure of a layer

"For a layer …, the structure for the legs": the second legs `ch(p,(M,z))` with `lem:layer`, and the first legs `ch((0,x),p)` with the same
structure for the turned block (`x ↦ M+1-x`, `y ↦ Y+1-y` for points; `x ↦ M-x`, `y ↦ Y-y` for vertices), as the text says.  `legOps` of the
library does both on the doubled scale, so in the turned block no point lies on the line of a pivot; nothing is assumed about this.
A layer without pivots stores nothing.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps DynLIS WaveLIS DynLIS.CubeOuter DynLIS.CubeBlock

/-- The program of the library for both legs of a layer, from the program `legsProg` of `lem_layer_printed`. -/
def legProg (S M Y : ℕ) := legOps Legs.legsProg S (M + Y) 0 M

/-- The structure of a layer: nothing if it has no pivot; otherwise the pivots with the two sides, and the tree of the positions. -/
abbrev Legs2 := Option (K9.Face (K8.Leg K4.Snap (K6.Strip CellSum) (K5.Sel SegMap) CellSum) × SegMap)

/-- The first leg `ch((0,x),p)` of the pivot number `j`. -/
def readA (S M Y : ℕ) (s : Legs2) (j x : ℕ) : Steps ℤ := match s with
  | none => do tick; return 0
  | some f => (legProg S M Y).readF f.1 j x

/-- The second leg `ch(p,(M,z))` of the pivot number `i`. -/
def readB (S M Y : ℕ) (s : Legs2) (i z : ℕ) : Steps ℤ := match s with
  | none => do tick; return 0
  | some f => (legProg S M Y).readB f.1 i z

/-- The interval of the starts `x` that gain; the empty one is `(1,0)`. -/
def spanA : Option Band → ℕ × ℕ
  | none => (1, 0)
  | some b => if b.r1 < 0 then (1, 0) else ((b.r0.getD 0).toNat, b.r1.toNat)

/-- The interval of the columns `z` that gain. -/
def spanB (Y : ℕ) : Option Jump → ℕ × ℕ
  | none => (1, 0)
  | some ⟨a, none⟩ => (a.toNat, Y)
  | some ⟨a, some b⟩ => if b ≤ 0 then (1, 0) else (a.toNat, (b - 1).toNat)

/-- The build, from the points of the window by increasing position and the pivots by increasing key.
The scale is not used: `legOps` does not read the window that `build` gets, so `wz W 0` is as good as the window with its scale. -/
def build2 (S M Y : ℕ) (l : List (ℕ × ℕ)) (W : ℕ × ℕ) (_D : ℕ) : List (ℕ × ℕ) → Steps Legs2
  | [] => do tick; return none
  | p :: R => do
    let Z ← mapL cz l
    let ps ← mapL cz (p :: R)
    let f ← (legProg S M Y).build (wz W 0) Z ps
    let m ← (do let m ← mapOps.const (M + Y) 0; fillS l m)
    return some (f, m)

/-- The point `c` appears or disappears: the new structure, the intervals of the first legs, those of the second legs. -/
def event2 (S M Y : ℕ) (s : Legs2) (c : ℕ × ℕ) : Steps (Legs2 × List (ℕ × ℕ) × Array (ℕ × ℕ)) := match s with
  | none => do tick; return (none, [], #[])
  | some f => do
    let t ← tagS f.2 c
    let o ← (legProg S M Y).event f.1 (cz c) t.1
    let I ← mapL (fun e => spanA e.1) o.2.2
    let J ← mapL (fun e => spanB Y e.2) o.2.2
    let H ← toArrayL J
    return (some (o.2.1, t.2), I, H)

/-- What the program `legsProg` keeps (proved to exist in the library, `sideGood'`). -/
noncomputable def sideInv := sideGood'.2.choose

/-- `s` is the structure for the legs of the pivots `R` in the window `W` of scale `D` and the points of `P`; at most `a` events since the build. -/
def Is2 (S M Y : ℕ) (P : Finset (ℕ × ℕ)) (W : ℕ × ℕ) (D : ℕ) (R : Array (ℕ × ℕ)) (a : ℕ) (s : Legs2) : Prop :=
  IsPts M Y (inWin P W) ∧ W.2 ≤ Y ∧ IsScale S M D ∧ (∀ i < R.size, W.1 < R[i]!.2 ∧ R[i]!.2 ≤ W.2 ∧ R[i]!.1 ≤ M) ∧ match s with
    | none => R.size = 0
    | some f => IsTag (M + Y) f.2 (inWin P W) ∧ ∃ a' ≤ a, K9.legInv sideInv S (M + Y) 0 M f.1 (wz W (Nat.log 2 (D / S))) (gz (inWin P W)) (R.toList.map cz) a'

variable {M Y S D : ℕ} {P P' : Finset (ℕ × ℕ)} {c : ℕ × ℕ} {W : ℕ × ℕ}

theorem spanA_spec (o : Option Band) (x : ℕ) : (∃ b ∈ o, b.Row x) ↔ (spanA o).1 ≤ x ∧ x ≤ (spanA o).2 := by
  rcases o with _ | ⟨c0, c1, r0, r1⟩
  · simp [spanA]; omega
  · simp only [spanA, Option.mem_some_iff, exists_eq_left', Band.Row]
    split_ifs with h
    · refine iff_of_false (fun h' => ?_) (by dsimp only; omega)
      have := h'.2; omega
    · rcases r0 with _ | r0 <;> simp <;> omega

theorem spanB_spec (o : Option Jump) {z : ℕ} (hz : z ≤ Y) : (∃ b ∈ o, b.At z) ↔ (spanB Y o).1 ≤ z ∧ z ≤ (spanB Y o).2 := by
  rcases o with _ | ⟨a, _ | b⟩
  · simp [spanB]; omega
  · simp [spanB, Jump.At]; omega
  · simp only [spanB, Option.mem_some_iff, exists_eq_left', Jump.At]
    split_ifs with h
    · refine iff_of_false (fun h' => ?_) (by dsimp only; omega)
      have := h'.2 b rfl; omega
    · simp; omega

theorem bump_ne {o : Option Jump} {i u v : ℤ} (h : u = v + DynLIS.CubeOuter.bump o i) : u ≠ v ↔ ∃ b ∈ o, b.At i := by
  unfold DynLIS.CubeOuter.bump at h
  split_ifs at h with h'
  · exact iff_of_true (by omega) h'
  · exact iff_of_false (by omega) h'

/-- The ratio of the scale: `2^k = D/S`. -/
theorem scale_pow (hS : 1 ≤ S) (h : IsScale S M D) : 2 ^ Nat.log 2 (D / S) = D / S ∧ S * 2 ^ Nat.log 2 (D / S) = D ∧ 1 ≤ D := by
  obtain ⟨i, rfl, -⟩ := h
  rw [Nat.mul_div_cancel_left _ hS, Nat.log_pow (by norm_num)]
  exact ⟨rfl, rfl, Nat.mul_pos hS (Nat.two_pow_pos i)⟩

theorem get_cz {R : Array (ℕ × ℕ)} {i : ℕ} (h : i < R.size) : (R.toList.map cz)[i]? = some (cz R[i]!) := by
  rw [List.getElem?_map, Array.getElem?_toList, getElem!_pos R i h, Array.getElem?_eq_getElem h]; rfl

/-- The two legs of a pivot are scores of the library. -/
theorem first_gz (h : IsPts M Y (inWin P W)) {p : ℕ × ℕ} {x : ℕ} (h1 : W.1 ≤ x) (h2 : x ≤ p.2) (h3 : p.2 ≤ W.2) :
    score (gz (inWin P W)) ((0 : ℤ), (x : ℤ)) (cz p) = ch P (0, x) p := by
  rw [← cz_start, score_gz h ⟨Nat.zero_le _, h2⟩]; exact ch_inWin (u := (0, x)) h1 h3

theorem second_gz (h : IsPts M Y (inWin P W)) {p : ℕ × ℕ} {z : ℕ} (h0 : p.1 ≤ M) (h1 : W.1 ≤ p.2) (h2 : p.2 ≤ z) (h3 : z ≤ W.2) :
    score (gz (inWin P W)) (cz p) ((M : ℤ), (z : ℤ)) = ch P p (M, z) :=
  (score_gz h (u := p) (v := (M, z)) ⟨h0, h2⟩).trans (ch_inWin (v := (M, z)) h1 h3)

end RangeLIS.PaperText.Cube
