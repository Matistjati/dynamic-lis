module

public import RangeLIS.CubeOuter.SizeStep
public import RangeLIS.CubeOuter.SizeEvent

/-!
# The numbers in the state of `cubeSlow`

`cube_clocked`: the blocks of the program satisfy what the chain uses (`Clocked`, `SizeSlot.lean`), with the clock `Life`: every index in the block is
`MadeLegs` or `MadeShort` with at most `j` changes. So `ChainFine` holds after any assignments (`SizeStep.lean`), and from it follow
* `ChainFine.words`: the traversal `Words.chain`, with every bound `B` for which `Wide` holds;
* `ChainFine.life`: **the lifetime**: every index of a block that answers was changed at most `2 (T / 4) - 1` times since it was built.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Words

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open O7 (bd findS Blocks blockOf strip)
open Slow (Row Item Chain)

variable {M R T N b : ℕ} {B : ℤ}

/-- A bound for the numbers of the outer layers, for `N` cells, blocks of `M` cells, and values of `-b … b`. -/
structure Wide (N M b : ℕ) (B : ℤ) : Prop where
  cells : (N : ℤ) ≤ B
  rooms : 5 * (M : ℤ) ≤ B
  tails : 2 * (b : ℤ) + 1 ≤ B

/-- The number `n` of the chain. -/
abbrev whole (N M b : ℕ) : ℕ := N + M + b + 3

/-- **The clock of a block**: its numbers are fine, and no index in it has more than `j` changes since it was built. -/
def Life (T M N b : ℕ) (B : ℤ) (k : ℕ) (X : Grid) (j : ℕ) (s : BlockT) : Prop :=
  Fine (legsAt T (whole N M b) (bd N M k) (bd N M (k + 1))) (shortsAt (whole N M b) (bd N M k) (bd N M (k + 1))) T M (whole N M b) b (bd N M k)
    (bd N M (k + 1)) B X j s

variable (hT : 1 ≤ T) (tm : T ≤ M) (W : Wide N M b B)

include hT tm W in
theorem site (k : ℕ) : Site T M (whole N M b) b (bd N M k) (bd N M (k + 1)) B := by
  have h1 := O7.bd_step N M k
  have h2 := O7.bd_range (N := N) (k := k) (hT.trans tm)
  have h3 := O7.bd_range (N := N) (k := k + 1) (hT.trans tm)
  have := W.cells; have := W.tails; have := W.rooms
  exact ⟨hT, tm, by unfold whole; omega, by unfold whole; omega, h1.1, by omega, by omega, by omega, by omega, by omega⟩

include hT tm W in
/-- **The blocks of the program.** -/
theorem cube_clocked : Clocked (Blocks.of (blockAt M R T 1)) T N b (Life T M N b B) where
  build k a ω d _ hv := by
    have hs : Sorted (strip a (bd N M k) (bd N M (k + 1))) := (point_sorted a 0).filter _
    have := build_fine (K := (⟨cutter, longAt T (whole N M b) (bd N M k) (bd N M (k + 1)), O3.pivot, shortAt (whole N M b) (bd N M k) (bd N M (k + 1)),
      tableOps M _ _⟩ : Kit BlockT _ _ M R)) (c := 1) rfl rfl rfl rfl (site hT tm W k) ω d hs
        fun z hz _ _ => hv _ (O7.value_mem (List.mem_filter.1 hz).1)
    rwa [show (strip a (bd N M k) (bd N M (k + 1))).filter (fun z => decide (bd N M k < z.1 ∧ z.1 ≤ bd N M (k + 1))) = strip a (bd N M k) (bd N M (k + 1))
      by unfold strip; rw [List.filter_filter]; simp] at this
  external {k _ _ _} d d' I h :=
    ⟨external_fine (K := (⟨cutter, longAt T (whole N M b) (bd N M k) (bd N M (k + 1)), O3.pivot, shortAt (whole N M b) (bd N M k) (bd N M (k + 1)),
      tableOps M _ _⟩ : Kit BlockT _ _ M R)) rfl rfl rfl (site hT tm W k) (findS b) d d' I h, fun _ => external_jump (findS_near b) _ _ _ _ _⟩
  event {k _ _ _ _} d z add h hj hz st :=
    ⟨event_fine (K := kitAt M R T 1 (whole N M b) (bd N M k) (bd N M (k + 1))) rfl rfl rfl (site hT tm W k) (findS b) hj hz st h,
      fun _ => event_jump (findS_near b) _ _ _ _ _⟩
  mono h hj := Fine.mono h hj

/-! ### The traversal -/

include hT tm W in
theorem Life.words {k j : ℕ} {X : Grid} {s : BlockT} (h : Life T M N b B k X j s) : block B (innerBound (whole N M b)) (sumBound (whole N M b) T) s := by
  have h1 := O7.bd_step N M k
  have h2 := O7.bd_range (N := N) (k := k) (hT.trans tm)
  have h3 := O7.bd_range (N := N) (k := k + 1) (hT.trans tm)
  have st : Strip (whole N M b) (bd N M k) (bd N M (k + 1)) := ⟨by unfold whole; omega, h1.1, by unfold whole; omega, by unfold whole; omega⟩
  exact Fine.scale (site hT tm W k) h (fun _ _ _ _ _ _ m => inside_legs st m) fun _ _ _ _ _ m => inside_short st m

theorem row_words {f : ℕ → Option ℤ} (hf : ∀ i, opt B (f i)) : ∀ {d : ℕ} {t : Row} {lo : ℕ}, Row.Is d t lo f → ((2 : ℤ) ^ (d - 1) ≤ B) → row B t
  | 0, .cell o, lo, h, _ => by rw [show o = f lo from h]; exact hf lo
  | d + 1, .pair _ l r, lo, ⟨e, h1, h2⟩, hB => by
    have hB' : (2 : ℤ) ^ (d - 1) ≤ B := le_trans (by gcongr <;> omega) hB
    exact ⟨by rw [e]; exact_mod_cast hB, row_words hf h1 hB', row_words hf h2 hB'⟩
  | 0, .pair _ _ _, _, h, _ => h.elim
  | _ + 1, .cell _, _, h, _ => h.elim

theorem Wide.jump (W : Wide N M b B) {I : Jump} (h : jump b I) : jump B I := h.mono (by have := W.tails; omega)

theorem ItemFine.words (W : Wide N M b B) : ∀ {e : Item}, ItemFine N b e → item B e
  | .inner _ _ _ _, ⟨h1, h2, h3⟩ => ⟨h1.tree W.tails, by have := W.cells; omega, h3.trans (by have := W.tails; omega)⟩
  | .outer _ _ _ _, ⟨h1, h2, h3⟩ => ⟨h1.tree W.tails, h2.tree W.tails, W.jump h3⟩

variable {a : Arr} {E d : ℕ} {g : Chain BlockT}

theorem Okay.cells (ha : Okay N b a) (W : Wide N M b B) (i : ℕ) : opt B (a.toArray.getD i none) := by
  refine opt_iff.2 fun v hv => (ha.vals v ?_).trans (by have := W.tails; omega)
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray] at hv
  cases e : a[i]? with
  | none => rw [e] at hv; exact absurd hv (by simp)
  | some x =>
    rw [e] at hv
    have : x = some v := hv
    simpa [DynLIS.vals] using this ▸ List.mem_of_getElem? e

include hT tm W in
/-- **Every number of the chain** is at most `B`, the budget of a round is `E`. -/
theorem ChainFine.words (ha : Okay N b a) (h : ChainFine (Life T M N b B) T M N b (Slow.height M) E a g) :
    chain B (innerBound (whole N M b)) (sumBound (whole N M b) T) E g := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have w1 := W.tails; have w2 := W.rooms
  refine ⟨by omega, h2.le, fun o ho => ?_, fun t ht => ?_, fun o ho s hs => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 ho
    have := ha.cells W i
    rwa [← h3, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi] at this
  · obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 ht
    have := h4 i
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi] at this
    exact Tails.tree this W.tails
  · obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 ho
    obtain ⟨s1, s2, s3, ⟨X₀, j₀, s4, _⟩, s5⟩ := h5 i s (by rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, hs]; rfl)
    refine ⟨s3.words hT tm W, row_words (fun i => ?_) s1 ?_, by omega, ⟨s4.words hT tm W, fun e he => (s5 e (Or.inl he)).words W⟩,
      fun e he => (s5 e (Or.inr he)).words W⟩
    · unfold Slow.cellsOf
      split_ifs
      · exact ha.cells W i
      · trivial
    · have : (2 : ℕ) ^ (Slow.height M - 1) ≤ M := Nat.pow_log_le_self 2 (by omega)
      have : (2 : ℤ) ^ (Slow.height M - 1) ≤ M := by exact_mod_cast this
      omega

end DynLIS.CubeOuter.Words
