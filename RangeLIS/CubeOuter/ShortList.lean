module

public import RangeLIS.CubeOuter.ShortScene
public import RangeLIS.ProductIndex

/-!
# One short window: the small lists

Values and steps of `insertS`, `shiftMarks`, `bandMarks`, and of `mend`, which brings the old tree up to date after a local event: with at most as
many marks as rows it sorts them and repairs, otherwise it builds the tree again. So the logarithm of the sort is that of the number of rows; the
number of marks itself has no bound that is polynomial in `n`, since `T ≤ n` is not assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps CubeBlock

namespace O4

theorem insertS_val (y : ℤ) (L : List ℤ) (h : L.Pairwise (· < ·)) :
    (insertS y L).val.Pairwise (· < ·) ∧ (∀ v, v ∈ (insertS y L).val ↔ v = y ∨ v ∈ L) ∧ (insertS y L).val.length ≤ L.length + 1 := by
  induction L with
  | nil => simp [insertS]
  | cons x L ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    obtain ⟨a, b, c⟩ := ih h2
    simp only [insertS, val_bind, val_ite, val_pure]
    split_ifs with h3 h4
    · exact ⟨List.pairwise_cons.2 ⟨fun v hv => by
        rcases List.mem_cons.1 hv with rfl | hv
        · exact h3
        · exact h3.trans (h1 v hv), h⟩, fun v => by simp, by simp⟩
    · subst h4
      exact ⟨h, fun v => by simp, by simp⟩
    · refine ⟨List.pairwise_cons.2 ⟨fun v hv => ?_, a⟩, fun v => ?_, by simpa using c⟩
      · rcases (b v).1 hv with rfl | hv
        · omega
        · exact h1 v hv
      · rw [List.mem_cons, b, List.mem_cons]; tauto

theorem insertS_cost (y : ℤ) (L : List ℤ) : (insertS y L).cost ≤ L.length + 1 := by
  induction L with
  | nil => simp [insertS]
  | cons x L ih =>
    simp only [insertS, cost_bind, cost_tick, cost_ite, cost_pure, List.length_cons]
    split_ifs <;> omega

theorem shiftMarks_sorted (I : Jump) : (shiftMarks I).Pairwise (· ≤ ·) := by
  unfold shiftMarks
  cases I.stop with
  | none => simp
  | some b => simp only; split_ifs <;> simp <;> omega

theorem shiftMarks_length (I : Jump) : (shiftMarks I).length ≤ 2 := by
  unfold shiftMarks
  cases I.stop with
  | none => simp
  | some b => simp only; split_ifs <;> simp

theorem mem_shiftMarks (I : Jump) (x : ℤ) (h : x ∈ (I.first + 1) :: (I.stop.toList.map (· + 1))) : x ∈ shiftMarks I := by
  unfold shiftMarks
  cases hs : I.stop with
  | none => simpa [hs] using h
  | some b =>
    simp only [hs, Option.toList_some, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    simp only
    split_ifs <;> simp <;> omega

theorem bandMarks_val (bs : List Band) : (bandMarks bs).val = bs.flatMap Band.marks := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [bandMarks, val_bind, List.flatMap_cons, Band.marks]
    cases b.r0 <;> simp [ih]

theorem bandMarks_cost (bs : List Band) : (bandMarks bs).cost = bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [bandMarks, cost_bind, cost_tick, List.length_cons, ih]
    cases b.r0 <;> simp <;> omega

theorem marks_length (bs : List Band) : (bs.flatMap Band.marks).length ≤ 2 * bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have : b.marks.length ≤ 2 := by unfold Band.marks; cases b.r0 <;> simp
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

variable {σ τ : Type} {l r : ℤ} {w : Win} {V : Finset ℤ} {D : ℤ → ℤ} {O : ShortOps σ} {E : TreeOps τ}
  {einv : (ℤ → ℤ → Option ℤ) → List ℤ → τ → Prop} {PT : Price} {c n κ : ℕ} {Z : Grid} {g : σ} {d : ℤ → Run ℤ} {m₀ : ℤ → ℤ → Option ℤ}

theorem mend_ok (hT : TreeGood E einv PT) {s : ShortPart σ τ} (h : Scene O c n l r w V D Z g s.base s.newA) (hd : Reads D d κ)
    (hv : s.vals = s.base.toList) (hn : s.base.size ≤ n) {ms : List ℤ} (ht : einv m₀ s.vals s.t)
    (hm : Marked m₀ (shortM D Z l r w) s.vals ms) :
    einv (shortM D Z l r w) s.vals (mend O E d g ms s).val ∧
      (mend O E d g ms s).cost ≤ (4 * lg n + 3 + treeUnit PT n κ c) * (ms.length + 1) := by
  have hlen : s.vals.length = s.base.size := by rw [hv]; simp
  obtain ⟨⟨b1, b2⟩, rep, -⟩ := scene_tree hT h hd (rows := s.vals) (fun v hx => (h.vals v).2 (Or.inl (hv ▸ hx))) (hv ▸ h.baseS) (by omega)
  simp only [mend, val_bind, val_lenL, cost_bind, cost_lenL]
  by_cases hk : ms.length ≤ s.base.size
  · simp only [hk, ↓reduceIte, val_bind, cost_bind, val_ofPair, cost_ofPair]
    have srt := KP.msort_pairwise (fun a b : ℤ => decide (a ≤ b)) (by simp only [decide_eq_true_eq]; intros; omega)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; intros; omega) ms.length ms le_rfl
    have perm := msort_perm (fun a b : ℤ => decide (a ≤ b)) ms.length ms
    have cost := msort_cost (fun a b : ℤ => decide (a ≤ b)) ms.length (lg n) ms (by have := K3.lt_two_pow_lg n; omega)
    generalize msort (fun a b : ℤ => decide (a ≤ b)) ms.length ms = q at *
    obtain ⟨r1, r2⟩ := rep m₀ s.t q.1 ht (marked_mono hm fun x hx => perm.symm.subset hx) (srt.imp fun h => by simpa using h)
    refine ⟨r1, ?_⟩
    rw [perm.length_eq] at r2
    nlinarith [Nat.zero_le (lg n)]
  · simp only [hk, ↓reduceIte]
    refine ⟨b1, ?_⟩
    have : treeUnit PT n κ c * (s.vals.length + 1) ≤ treeUnit PT n κ c * (ms.length + 1) := by gcongr; omega
    nlinarith [Nat.zero_le (lg n * ms.length), Nat.zero_le (lg n)]

end O4

end DynLIS.CubeOuter
