import RangeLIS.Curve.KSizeFindSw
import RangeLIS.Curve.OCrossDefs

/-!
# The size of the stored numbers, openings 1: the versions of one term

**Paper:** `sec:formal`, "The size of the numbers".

| here | says |
|---|---|
| `verN` | all numbers of a version: the weights of the sites, the first switch tree, the second one |
| `VerIn H m` | the same with bounds, after at most `m` shifts: sums of weights are at most `m`, thresholds at most `H` |
| `TermIn H`, `BlockIn H` | the birth of a version has the bound with `m = 0`; every shift raises `m` by one |
| `plain_in`, `layered_in`, `slot_in` | an ordinary term and a layer are `TermIn`, if their ends and pivots are small |
| `versN`, `VersIn` | all numbers of the versions of one group |

Nothing is asked of the readers, so nothing of the tape.  The first tree is `jointSet_in`.  Every threshold of the second tree is found by bisection among the terminals.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps
open RangeLIS.BelowHalf.Store (Vec Table)
open RangeLIS.PaperText (Switch.SwT)
open RangeLIS.Curve.Low (Ver TermOps Block Plain Versions oneSolver oneSlab)

/-! ### The second tree -/

def swtN : Switch.SwT → List ℤ
  | .leaf => []
  | .node s s' l r => (s : ℤ) :: (s' : ℤ) :: (swtN l ++ swtN r)

theorem searchS_le (P : ℕ → Steps Bool) : ∀ (k lo hi : ℕ), hi - lo ≤ k → lo ≤ hi → (TreeAlg.searchS P lo hi).val ≤ hi := by
  intro k
  induction k with
  | zero =>
    intro lo hi h1 h2
    rw [TreeAlg.searchS]
    simp only [val_bind]
    rw [dite_eq_right (by omega), val_pure]
  | succ k ih =>
    intro lo hi h1 h2
    rw [TreeAlg.searchS]
    simp only [val_bind]
    split_ifs with h
    · simp only [val_bind, val_ite]
      split_ifs
      · exact (ih _ _ (by omega) (by omega)).trans (by omega)
      · exact ih _ _ (by omega) (by omega)
    · rw [val_pure]

variable {H : ℤ} {N : ℕ} {ev : ℕ → ℕ → Steps ℤ}

theorem link_in (hN : (N : ℤ) ≤ H) {l r : Switch.SwT} (hl : Sized H (swtN l)) (hr : Sized H (swtN r)) (a b : ℕ) : Sized H (swtN (RangeLIS.PaperText.Switch.link (fun _ => 0) N ev l r a b).val) := by
  have k : ∀ P, |(((TreeAlg.searchS P 0 N).val : ℕ) : ℤ)| ≤ H := fun P => by
    have := searchS_le P _ 0 N le_rfl (Nat.zero_le _)
    rw [abs_of_nonneg (by positivity)]; omega
  simp only [RangeLIS.PaperText.Switch.link, val_bind, val_pure]
  exact sized_cons.2 ⟨k _, sized_cons.2 ⟨k _, sized_append.2 ⟨hl, hr⟩⟩⟩

theorem build_in (hN : (N : ℤ) ≤ H) : ∀ (k a b : ℕ), b - a ≤ k → Sized H (swtN (RangeLIS.PaperText.Switch.build (fun _ => 0) N ev a b).val) := by
  intro k
  induction k with
  | zero =>
    intro a b h
    rw [RangeLIS.PaperText.Switch.build]
    simp only [val_bind]
    rw [ite_eq_right (by omega)]
    exact sized_nil
  | succ k ih =>
    intro a b h
    rw [RangeLIS.PaperText.Switch.build]
    simp only [val_bind]
    split_ifs with c
    · simp only [val_bind]
      exact link_in hN (ih _ _ (by omega)) (ih _ _ (by omega)) a b
    · exact sized_nil

theorem repairS_in (hN : (N : ℤ) ≤ H) : ∀ (t : Switch.SwT) (a b : ℕ) (S : List ℕ), Sized H (swtN t) → Sized H (swtN (RangeLIS.PaperText.Switch.repair (fun _ => 0) N ev t a b S).val)
  | .leaf, _, _, _, _ => sized_nil
  | .node s s' l r, a, b, S, h => by
    have c := sized_append.1 (sized_cons.1 (sized_cons.1 h).2).2
    simp only [RangeLIS.PaperText.Switch.repair, val_bind]
    split_ifs
    · exact h
    · simp only [val_bind]
      exact link_in hN (repairS_in hN l _ _ _ c.1) (repairS_in hN r _ _ _ c.2) a b

/-! ### A version -/

/-- All numbers of a version. -/
def verN : Ver → List ℤ
  | ⟨(w, J), two⟩ => vecN w ++ (swN J ++ two.elim [] swtN)

/-- The bounds after at most `m` shifts. -/
def VerIn (H : ℤ) (m : ℕ) : Ver → Prop
  | ⟨(w, J), two⟩ => (w.In H ∧ w.Fits m m) ∧ SwIn H H J ∧ Sized H (two.elim [] swtN)

theorem VerIn.mono {m m' : ℕ} {s : Ver} (h : VerIn H m s) (hm : m ≤ m') : VerIn H m' s :=
  ⟨⟨h.1.1, h.1.2.mono (by omega) (by omega)⟩, h.2⟩

theorem VerIn.sized {m : ℕ} {s : Ver} (hH : 0 ≤ H) (h : VerIn H m s) : Sized (3 * H + 2 * m + 3) (verN s) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  exact sized_append.2 ⟨(vec_sized h1 h2 le_rfl hH).mono (by omega), sized_append.2 ⟨(h3.sized hH hH).mono (by omega), h4.mono (by omega)⟩⟩

/-! ### Terms -/

/-- **The versions of a term stay small.** -/
def TermIn (H : ℤ) (O : TermOps Ver) : Prop := VerIn H 0 O.start.val ∧ ∀ m s x, VerIn H m s → VerIn H (m + 1) (O.bump s x).val

/-- **The searches of a group keep small versions.** -/
def BlockIn (H : ℤ) (B : Block Ver) : Prop := ∀ k, TermIn H (B.term k)

theorem TermIn.move {O : TermOps Ver} (h : TermIn H O) (δ : ℤ) : TermIn H (O.move δ) := ⟨h.1, fun m s x hs => h.2 m s (x + δ) hs⟩

theorem BlockIn.move {B : Block Ver} (h : BlockIn H B) (δ : ℤ) : BlockIn H (B.move δ) := fun k => (h k).move δ

/-- The first tree with its shifts, after one more shift. -/
theorem one_shift {m : ℕ} {a : Entry} {X : Slab} (hX : SlabIn H H X) {s : Vec × Sw} (h1 : s.1.In H ∧ s.1.Fits m m) (h2 : SwIn H H s.2) (up : Bool) (l r : ℤ) :
    let s' := ((oneSolver a X).shift s up l r).val; (s'.1.In H ∧ s'.1.Fits (m + 1 : ℕ) (m + 1 : ℕ)) ∧ SwIn H H s'.2 := by
  refine ⟨⟨h1.1, ?_⟩, jointSet_in hX h2 _ fun u hu => absurd hu List.not_mem_nil⟩
  have := Vec.add_one zero_small (by omega) h1.2 l r (c := if up then 1 else -1) (by split_ifs <;> simp)
  exact this.mono (by push_cast; omega) (by push_cast; omega)

theorem one_start {x₀ x₁ : ℤ} (h0 : |x₀| ≤ H) (h1 : |x₁| ≤ H) : ((lineStart x₀ x₁).val.1.In H ∧ (lineStart x₀ x₁).val.1.Fits (0 : ℕ) (0 : ℕ)) ∧ SwIn H H (lineStart x₀ x₁).val.2 :=
  ⟨⟨RangeLIS.BelowHalf.Piece.vec_in h0 h1, Vec.start_size _ _ (by simp)⟩, trivial⟩

/-- The ends of an ordinary term. -/
def PlainIn (H : ℤ) : Plain → Prop
  | ⟨x₀, x₁, z₀, z₁, d, _a⟩ => (|x₀| ≤ H ∧ |x₁| ≤ H) ∧ (|z₀| ≤ H ∧ |z₁ + 1| ≤ H) ∧ (d : ℤ) ≤ H

/-- The ends and the pivots of a layer. -/
def LayeredIn (H : ℤ) : Low.Layered → Prop
  | ⟨x₀, x₁, z₀, z₁, p₀, p₁, d, _a, _c, _h⟩ => (|x₀| ≤ H ∧ |x₁| ≤ H) ∧ (|z₀| ≤ H ∧ |z₁| ≤ H ∧ z₁ + 1 - z₀ ≤ H) ∧ (|p₀| ≤ H ∧ |p₁ + 1| ≤ H) ∧ (d : ℤ) ≤ H

theorem plain_in {T : Plain} (h : PlainIn H T) : TermIn H T.ops := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, -⟩ := h
  have H0 : 0 ≤ H := (abs_nonneg _).trans a1
  have hX : SlabIn H H T.slab := ⟨⟨by change |(0 : ℤ)| ≤ H; simpa, by change |(0 : ℤ)| ≤ H; simpa⟩, a3, a4⟩
  obtain ⟨b1, b2⟩ := one_start a1 a2
  refine ⟨⟨b1, b2, sized_nil⟩, fun m s x hs => ?_⟩
  obtain ⟨⟨w, J⟩, two⟩ := s
  obtain ⟨c1, c2⟩ := one_shift (a := T.a) hX (s := (w, J)) hs.1 hs.2.1 true x T.x₁
  exact ⟨c1, c2, sized_nil⟩

theorem layered_in {T : Low.Layered} (h : LayeredIn H T) : TermIn H T.ops := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4, a5⟩, ⟨a6, a7⟩, -⟩ := h
  have H0 : 0 ≤ H := (abs_nonneg _).trans a1
  have hX : SlabIn H H T.slab := ⟨⟨by change |(0 : ℤ)| ≤ H; simpa, by change |(0 : ℤ)| ≤ H; simpa⟩, a6, a7⟩
  have hE : (T.ends : ℤ) ≤ H := by
    have a5 : T.z₁ + 1 - T.z₀ ≤ H := a5
    unfold Low.Layered.ends; omega
  obtain ⟨b1, b2⟩ := one_start a1 a2
  refine ⟨⟨b1, b2, build_in hE _ _ _ le_rfl⟩, fun m s x hs => ?_⟩
  obtain ⟨⟨w, J⟩, two⟩ := s
  obtain ⟨c1, c2⟩ := one_shift (a := T.a) hX (s := (w, J)) hs.1 hs.2.1 true x T.x₁
  have c3 := hs.2.2
  change VerIn H (m + 1) (T.bumpT ⟨(w, J), two⟩ x).val
  simp only [Low.Layered.bumpT, val_bind]
  cases two with
  | none => exact ⟨c1, c2, sized_nil⟩
  | some t =>
    simp only [val_ite]
    split_ifs
    · exact ⟨c1, c2, c3⟩
    · simp only [val_bind, val_pure]
      exact ⟨c1, c2, repairS_in hE t _ _ _ c3⟩

def SlotIn (H : ℤ) : Ind.Slot → Prop
  | .inl Q => PlainIn H Q
  | .inr Q => LayeredIn H Q

theorem slot_in {Q : Ind.Slot} (h : SlotIn H Q) : TermIn H (Ind.opsOf Q) := by
  cases Q with
  | inl Q => exact plain_in h
  | inr Q => exact layered_in h

/-! ### The versions of a group -/

/-- **All numbers of the versions**: of the names, of both tables, of every version of every term. -/
def VersIn (B : ℤ) : Versions Ver → Prop
  | ⟨num, tab⟩ => Sized B (vecN num) ∧ TabIn B (TabIn B fun s => Sized B (verN s)) tab

theorem TabIn.grow {α : Type} {B B' : ℤ} {P : α → Prop} {T : Table α} (h : TabIn B P T) (hB : B ≤ B') : TabIn B' P T := ⟨⟨h.1.1.trans hB, h.1.2.1.trans hB, h.1.2.2.trans hB⟩, h.2⟩

theorem VersIn.mono {B B' : ℤ} {V : Versions Ver} (h : VersIn B V) (hB : B ≤ B') : VersIn B' V :=
  ⟨h.1.mono hB, (h.2.grow hB).imp fun _ k => (k.grow hB).imp fun _ k => k.mono hB⟩

end RangeLIS.Curve.Size
