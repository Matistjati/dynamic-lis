import RangeLIS.Short.ShortSizeQuery

/-!
# Short proof, sizes 7: what is given at a birth, and the cells of a crossing unit

**Paper:** `lem:cells`, `eq:pivots`, with `sec:limits` ("slots, heights, dates, … polynomial in `n`").

| here | says |
|---|---|
| `givenIn M G` | everything that a parent gives: `S`, `g`, the number of levels, the seed, the place with its date, points, sources, first name, size, divider |
| `cellIn M c` | a rectangle of a crossing: its box, the pivots of all layers, `rows`, `points` |
| **`cells_in`** | from the contract `CellsOk` alone: every cell of every program of lem:cells, and their number |
| `crossIn M s`, `cross_keeps` | the state of a crossing unit without the calculations inside: no command changes it |

**Not covered**: the calculations inside of a cell (`body`).
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.Curve.Ind (Truth Place Seed)
open RangeLIS.Curve.Text (L)
open Pass (Term)
open Query (ptsIn boxIn viewIn)

/-! ### What is given -/

def pIn (M : ℕ) (c : PaperText.Below.Pt) : Prop := |c.1| ≤ (M : ℤ) ∧ |c.2| ≤ (M : ℤ)

def placeIn (M : ℕ) (I : Place) : Prop := (|I.a| ≤ (M : ℤ) ∧ |I.b| ≤ (M : ℤ)) ∧ (|I.d| ≤ (M : ℤ) ∧ |I.e| ≤ (M : ℤ)) ∧ I.D₀ ≤ M

def seedIn (M : ℕ) (sd : Seed) : Prop := sd.X ≤ M ∧ sd.n ≤ M ∧ ∀ w ∈ sd.χ, w ≤ M

/-- **What is given at a birth**, one conjunct for each field. -/
def givenIn (M : ℕ) (G : Given) : Prop :=
  (G.N.S ≤ M ∧ G.N.g ≤ M ∧ G.N.h ≤ M) ∧ seedIn M G.sd ∧ placeIn M G.I ∧ (G.Z.length ≤ M ∧ ∀ c ∈ G.Z, pIn M c) ∧ (G.src.length ≤ M ∧ ∀ c ∈ G.src, pIn M c) ∧ |G.i₀| ≤ (M : ℤ) ∧ G.x ≤ M ∧ |G.mid| ≤ (M : ℤ)

/-! ### Cells -/

def cellIn (M : ℕ) (c : Cell) : Prop :=
  boxIn M c.box ∧ (∀ ls, c.layers = some ls → ls.length ≤ M ∧ ∀ ps ∈ ls, ps.length ≤ M ∧ ∀ p ∈ ps, pIn M p) ∧ (c.rows.length ≤ M ∧ ∀ x ∈ c.rows, |x| ≤ (M : ℤ)) ∧ c.points ≤ M

/-- A strictly increasing list between two numbers. -/
theorem incr_len : ∀ (l : List ℤ) (a b : ℤ), a ≤ b + 1 → l.Pairwise (· < ·) → (∀ x ∈ l, a ≤ x ∧ x ≤ b) → (l.length : ℤ) ≤ b + 1 - a
  | [], a, b, h, _, _ => by simp only [List.length_nil, Nat.cast_zero]; omega
  | x :: l, a, b, h, p, m => by
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 p
    have hx := m x List.mem_cons_self
    have := incr_len l (x + 1) b (by omega) p2 fun y hy => ⟨p1 y hy, (m y (List.mem_cons_of_mem _ hy)).2⟩
    rw [List.length_cons]; push_cast; omega

section
variable {b : ℕ} {W : Truth} {r : Life} {ω M : ℕ}

/-- **One right cell.** -/
theorem cell_in (hW : W.Ok b) (hI : r.G.I.Ok W) (hS : r.G.N.S ≤ M) (hg : 1 ≤ r.G.N.g) (hM : 12 * W.n + 5 ≤ M) (hω : ω ≤ M) {c : Cell} (h : c.Ok W r ω) : cellIn M c := by
  obtain ⟨s1, s2, s3⟩ := hI.slab
  obtain ⟨l1, l2, l3⟩ := hI.labels
  have X := hW.pos.2
  obtain ⟨⟨b1, b2, b3⟩, b4, b5, b6⟩ := h.box
  have mem : ∀ x ∈ c.rows, c.box.X₀ ≤ x ∧ x ≤ c.box.X₁ := fun x hx => ((h.rows.2 x).1 hx).1
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun ls e => ⟨(h.many ls e).2.trans hω, fun ps hp => ?_⟩, ⟨?_, fun x hx => ?_⟩, h.points.2.trans (by omega)⟩
  any_goals rw [abs_le]; omega
  · obtain ⟨p1, p2, -, p4⟩ := h.pivots ls e ps hp
    refine ⟨?_, fun p hq => ?_⟩
    · have : ps.length ≤ 2 * r.G.N.g * ps.length := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · obtain ⟨i, hi, q⟩ := List.mem_iff_getElem.1 hq
      have w : (bare ps).W = (ps.length : ℤ) := by unfold LayerView.W bare; rw [List.size_toArray]
      have m : (bare ps).mk' ((i : ℤ) + 1) = p := by
        unfold LayerView.mk' bare
        rw [show ((i : ℤ) + 1 - 1).toNat = i by omega, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem hi, Option.getD_some, q]
      have h1 := p2.col (i + 1) (by omega) (by omega)
      rw [m] at h1
      have h2 := p4 p hq
      constructor <;> rw [abs_le] <;> omega
  · have := incr_len _ _ _ (by omega) h.rows.1 mem
    omega
  · have := mem x hx
    rw [abs_le]; omega
end

/-- **All cells**, for every program with the contract of lem:cells. -/
theorem cells_in {cells : Given → Steps (List Cell)} (H : CellsOk cells) (b : ℕ) : ∃ a, ∀ (h : ℕ) (W : Truth) (r : Life), r.Ok W ⟨b, W.n, h⟩ → 2 ≤ W.n → CrossLife W r →
    ∀ M, r.G.N.S ≤ M → 1 ≤ r.G.N.g → 12 * W.n + 5 ≤ M → L W.n ^ a ≤ M → (cells r.G).val.length ≤ M ∧ ∀ c ∈ (cells r.G).val, cellIn M c := by
  obtain ⟨a, ha⟩ := H b
  refine ⟨a, fun h W r ok hn cl M h1 h2 h3 h4 => ?_⟩
  obtain ⟨c1, -, c3, -⟩ := ha h W r ok hn cl
  exact ⟨c3.trans h4, fun c hc => cell_in ok.truth ok.right.place h1 h2 h3 h4 (c1 c hc)⟩

/-! ### The crossing unit -/

section
variable {B Lw : SMaker}

/-- The state without the calculations inside: what was given, and each cell with its size. -/
def crossIn (M : ℕ) (s : CrossState B Lw) : Prop := givenIn M s.G ∧ s.cells.size ≤ M ∧ ∀ y ∈ s.cells, cellIn M y.c ∧ y.size ≤ M

/-- The cells and their sizes. -/
def CrossState.fixedOf (s : CrossState B Lw) : List (Cell × ℕ) := s.cells.toList.map fun y => (y.c, y.size)

theorem step_fixed (sd : Seed) (g : Bool) (D : ℕ) (c : Cmd) (y : CellSt B Lw) : ((y.step sd g D c).val.c, (y.step sd g D c).val.size) = (y.c, y.size) := by
  unfold CellSt.step
  simp only [val_bind]
  split <;> rfl

theorem crossIn_iff {M : ℕ} {s : CrossState B Lw} : crossIn M s ↔ givenIn M s.G ∧ s.fixedOf.length ≤ M ∧ ∀ x ∈ s.fixedOf, cellIn M x.1 ∧ x.2 ≤ M := by
  unfold crossIn CrossState.fixedOf
  simp

/-- **No command changes the cells.** -/
theorem cross_keeps (cells : Given → Steps (List Cell)) {M : ℕ} (s : CrossState B Lw) (D : ℕ) (c : Cmd) (h : crossIn M s) : crossIn M ((crossOf cells B Lw).act s D c).val.1 := by
  obtain ⟨G, ys⟩ := s
  have e : CrossState.fixedOf (B := B) (Lw := Lw) ((crossOf cells B Lw).act (⟨G, ys⟩ : CrossState B Lw) D c).val.1 = CrossState.fixedOf ⟨G, ys⟩ := by
    simp only [crossOf, val_bind, val_pure, CrossState.fixedOf, val_toArrayL, mapS_val, List.map_map]
    exact List.map_congr_left fun y _ => step_fixed _ _ _ _ y
  have g := crossIn_iff.1 h
  exact crossIn_iff.2 ⟨g.1, by rw [e]; exact g.2.1, by rw [e]; exact g.2.2⟩
end

end RangeLIS.Short
