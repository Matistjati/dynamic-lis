module

public import RangeLIS.CubeOuter.SizeSlot
public import RangeLIS.CubeOuter.SlowGood

/-!
# The chain of blocks: every slot is fine after every assignment (`Chain*.lean` and `Slow`)

`ChainFine a g`: the cells of `g` are the array `a`, all trees of tails are search trees with values of `-b … b`, and every block is `SlotFine`. It holds
after preprocessing (`start_fine`) and after every assignment (`assign_fine`, both in `SizeStep.lean`), for **every** tape and every budget. It does not
say that an answer is right: on a bad tape it may be wrong. Here: one block, for an event before it (`outer_fine`) and in it (`inner_fine`), and the
pass over the later blocks (`pass_fine`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Words

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open O7 (bd readS findS moveS Blocks blockOf strip Jump.real mem_points filter_ext)
open Slow (Row Item Stage Job Slot Chain applyS makeS roundsS orderS outerS innerS share cellsOf passS eventS leaveS lastS assignS blocksS startS)
open RangeLIS.Corridor (Later)
open RangeLIS.SqrtAlg (getD_set_eq' getD_set_ne' replayS)

variable {β : Type} {M R T N b : ℕ}

/-- The array: `N` cells with values of `-b … b`. -/
structure Okay (N b : ℕ) (a : Arr) : Prop where
  len : a.length = N
  vals : ∀ v ∈ vals a, |v| ≤ b

/-- One block, for the array `a`. -/
structure SlotFine (F : ℕ → Grid → ℕ → β → Prop) (T M N b d : ℕ) (a : Arr) (k : ℕ) (s : Slot β) : Prop where
  row : Row.Is d s.row (k * M) (cellsOf a ((k + 1) * M))
  seen : s.seen < T / 4
  serve : F k (strip a (bd N M k) (bd N M (k + 1))) (T / 4 + s.seen) s.st
  job : JobFine (F k) N b (bd N M k) (bd N M (k + 1)) (strip a (bd N M k) (bd N M (k + 1))) s.seen s.job

variable {O : Blocks β M R} {F : ℕ → Grid → ℕ → β → Prop} (C : Clocked O T N b F) {E d k : ℕ} {ω : Tape (Shared.Scale M) R} {a a' : Arr}
  {s : Slot β} (hd : M ≤ 2 ^ d)

/-! ### Building -/

include C hd in
theorem make_fine (ha : Okay N b a) (t : Ordnode ℤ) {row : Row} (hr : Row.Is d row (k * M) (cellsOf a ((k + 1) * M))) :
    (makeS O ω N b k row t).val.rest = [] ∧ F k (strip a (bd N M k) (bd N M (k + 1))) 0 (makeS O ω N b k row t).val.st := by
  have hp := Slow.row_points hd hr
  rw [ha.len] at hp
  refine ⟨rfl, ?_⟩
  simp only [makeS, val_bind, val_pure, hp]
  exact C.build k a ω _ ha.len ha.vals

include C hd in
theorem order_fine (ha : Okay N b a) (t : Ordnode ℤ) {row : Row} (hr : Row.Is d row (k * M) (cellsOf a ((k + 1) * M))) :
    JobFine (F k) N b (bd N M k) (bd N M (k + 1)) (strip a (bd N M k) (bd N M (k + 1))) 0 (orderS O ω N b k row t) := by
  obtain ⟨h1, h2⟩ := make_fine (O := O) (ω := ω) C hd ha t hr
  have e : (orderS O ω N b k row t).now.result.rest = [] := h1
  refine ⟨⟨_, 0, h2, ?_⟩, fun x hx => ?_⟩
  · rw [e]; exact ⟨rfl, rfl⟩
  · rw [e] at hx
    exact hx.elim (fun h => absurd h List.not_mem_nil) fun h => absurd h List.not_mem_nil

/-! ### One event at one block -/

include C in
/-- An event before the block. -/
theorem outer_fine (h : SlotFine F T M N b d a k s) {t t' : Ordnode ℤ} (ht : Tails b t) (ht' : Tails b t') {I : Jump} (hI : jump b I) (add : Bool) :
    let e := (outerS O N b k E t t' I add s).val
    SlotFine F T M N b d a k e.1 ∧ ∀ J, e.2 = some J → jump b J := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨g1, g2⟩ := C.external (readS (if add then t' else t)) (readS t') I h3
  exact ⟨⟨h1, h2, g1, rounds_fine C (show s.seen ≤ T by omega) 2 (h4.outer ht ht' hI)⟩, g2⟩

include C hd in
/-- An event in the block. The next copy takes over with at most `T / 4` changes. -/
theorem inner_fine (hT : 4 ≤ T) (ha' : Okay N b a') (h : SlotFine F T M N b d a k s) {t : Ordnode ℤ} (ht : Tails b t) {x : ℕ} {v : ℤ} {add : Bool}
    (hx : x < N) (hv : |v| ≤ b) (st : Edit add (strip a (bd N M k) (bd N M (k + 1))) (strip a' (bd N M k) (bd N M (k + 1))) ((x : ℤ), v)
      (bd N M k) (bd N M (k + 1))) (hr : Row.Is d (Slow.putS (if add then some v else none) s.row (x - k * M)).val (k * M) (cellsOf a' ((k + 1) * M))) :
    let e := (innerS O T ω N b k E t x v add s).val
    SlotFine F T M N b d a' k e.1 ∧ ∀ J, e.2 = some J → jump b J := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨g1, g2⟩ := C.event (readS t) ((x : ℤ), v) add h3 (by omega) hv st
  have g3 := rounds_fine (E := E) C (by omega) (share T M) (h4.inner ht hx hv st)
  have g4 := order_fine (O := O) (ω := ω) C hd ha' t hr
  have g5 := make_fine (O := O) (ω := ω) C hd ha' t hr
  have q : 0 < T / 4 := by omega
  generalize ho : (if add then some v else none) = o at hr g4 g5
  simp only [innerS, ho, val_bind]
  by_cases hs : s.seen + 1 < T / 4
  · simp only [hs, ite_true, val_pure]
    exact ⟨⟨hr, hs, C.mono g1 (by simp only; omega), g3⟩, g2⟩
  simp only [hs, ite_false]
  cases hj : ((roundsS O N b k E (share T M) ⟨s.job.now, .inner t x v add :: s.job.back⟩).val).ready with
  | some st' => exact ⟨⟨hr, q, C.mono (g3.done hj) (by simp only; omega), g4⟩, g2⟩
  | none => exact ⟨⟨hr, q, C.mono g5.2 (by simp only; omega), g4⟩, g2⟩

/-! ### All blocks -/

/-- Every slot is right for the array. -/
def SlotsFine (F : ℕ → Grid → ℕ → β → Prop) (T M N b d : ℕ) (a : Arr) (ss : Array (Option (Slot β))) : Prop :=
  ∀ k s, ss.getD k none = some s → SlotFine F T M N b d a k s

theorem SlotsFine.set {ss : Array (Option (Slot β))} (h : ∀ j s, j ≠ k → ss.getD j none = some s → SlotFine F T M N b d a j s)
    (hs : SlotFine F T M N b d a k s) : SlotsFine F T M N b d a (ss.setIfInBounds k (some s)) := fun j s' hj => by
  by_cases e : j = k
  · subst e
    by_cases hk : j < ss.size
    · rw [getD_set_eq' _ hk] at hj
      exact Option.some.inj hj ▸ hs
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [Array.size_setIfInBounds]; omega)] at hj
      simp at hj
  · rw [getD_set_ne' _ (Ne.symm e)] at hj
    exact h j s' e hj

def TailsFine (b : ℕ) (ts : Array (Ordnode ℤ)) : Prop := ∀ k, Tails b (ts.getD k .nil)

theorem TailsFine.set {ts : Array (Ordnode ℤ)} (h : TailsFine b ts) {t : Ordnode ℤ} (ht : Tails b t) (k : ℕ) : TailsFine b (ts.setIfInBounds k t) :=
  fun j => by
    by_cases e : j = k
    · subst e
      by_cases hk : j < ts.size
      · rw [getD_set_eq' _ hk]; exact ht
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [Array.size_setIfInBounds]; omega)]; exact tails_nil b
    · rw [getD_set_ne' _ (Ne.symm e)]; exact h j

include C in
/-- The change passes the later blocks. -/
theorem pass_fine (add : Bool) : ∀ (fuel k : ℕ) (o : Option Jump) (ts : Array (Ordnode ℤ)) (ss : Array (Option (Slot β))), (∀ J, o = some J → jump b J) →
    TailsFine b ts → SlotsFine F T M N b d a ss → let r := (passS O N b E add fuel k o ts ss).val
    TailsFine b r.1 ∧ SlotsFine F T M N b d a r.2
  | 0, _, _, _, _, _, ht, hs => ⟨ht, hs⟩
  | _ + 1, _, none, _, _, _, ht, hs => ⟨ht, hs⟩
  | fuel + 1, k, some I, ts, ss, ho, ht, hs => by
    have hI := ho I rfl
    cases hr : Jump.real I with
    | false => simp only [passS, hr, Bool.false_eq_true, ↓reduceIte, val_bind, val_pure]; exact ⟨ht, hs⟩
    | true =>
      have m := move_tails (ht k) hI add
      cases h : ss.getD k none with
      | none =>
        simp only [passS, hr, ↓reduceIte, h, val_bind, val_writeA, val_pure]
        exact ⟨ht.set m k, hs⟩
      | some s =>
        obtain ⟨e1, e2⟩ := outer_fine (E := E) C (hs k s h) (ht k) m hI add
        simp only [passS, hr, ↓reduceIte, h, val_bind, val_writeA]
        exact pass_fine add fuel (k + 1) _ _ _ e2 (ht.set m k) (SlotsFine.set (fun j s _ => hs j s) e1)

/-- **The chain**, for the array `a`. -/
structure ChainFine (F : ℕ → Grid → ℕ → β → Prop) (T M N b d E : ℕ) (a : Arr) (g : Chain β) : Prop where
  bound : g.B = b
  budget : g.E = E
  cells : g.cells = a.toArray
  tails : TailsFine b g.tails
  slots : SlotsFine F T M N b d a g.slots

/-- The strip of a block without the changed cell. -/
theorem slot_far {x : ℕ} {o : Option ℤ} (hM : 1 ≤ M) (hx : x < N) (hj : k ≠ x / M) (h : SlotFine F T M N b d a k s) :
    SlotFine F T M N b d (a.set x o) k s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have far : x < k * M ∨ (k + 1) * M ≤ x := by
    rcases Nat.lt_or_gt_of_ne hj with h | h
    · exact Or.inr ((Nat.mul_le_mul_right M (show k + 1 ≤ x / M by omega)).trans (Nat.div_mul_le_self x M))
    · exact Or.inl ((Nat.div_lt_iff_lt_mul hM).1 h)
  have es : strip (a.set x o) (bd N M k) (bd N M (k + 1)) = strip a (bd N M k) (bd N M (k + 1)) := by
    unfold strip
    refine filter_ext (point_sorted _ 0) (point_sorted _ 0) fun z hz => ?_
    have := of_decide_eq_true hz
    refine O7.off_set a x o z fun e => ?_
    unfold bd at this
    rcases far with far | far
    · have : (x : ℤ) < (k : ℤ) * M := by exact_mod_cast far
      omega
    · have : ((k : ℤ) + 1) * M ≤ x := by exact_mod_cast far
      push_cast at *
      omega
  refine ⟨h1.congr fun i i1 i2 => ?_, h2, es ▸ h3, es ▸ h4⟩
  unfold cellsOf
  split_ifs with w
  · exact Slow.same_cells ⟨o, rfl⟩ far i i1 w
  · rfl

end DynLIS.CubeOuter.Words
