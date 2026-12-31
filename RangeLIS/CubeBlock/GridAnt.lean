module

public import RangeLIS.CubeBlock.GridView

/-!
# `ant` computes the kernel of two strips one after the other (`ant_view`)

From the row view of `P → C` and the column view of `C → Q`, `ant` computes the row view and the column view of `P → Q`. Its sums are `dom` by
`minPlusAt_dom`, since the (min,+) value is unique; the entry of a row is where the difference of two neighbouring rows of sums jumps; and the
two results of `ant` are transposes of each other (`ant_transp`). The number of steps is `RangeLIS.ant_cost`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K1

open WaveLIS DirectLIS CubeOuter RangeLIS

variable {X Y : ℤ} {P C Q : ℤ → ℤ} {L : Finset (Bool × ℤ)} {Z : Grid}

/-- Two neighbouring rows of sums differ by the entry of the row. -/
theorem rsum_next {V : View} {i : ℕ} {o : Option ℕ} (k : ℕ) (hs : (V.map Prod.fst).Pairwise (· < ·)) (h : (i, o) ∈ V) :
    rsum V i k = rsum V (i + 1) k + if oLt o k then 1 else 0 := by
  induction V with
  | nil => simp at h
  | cons x V ih =>
    rw [List.map_cons, List.pairwise_cons] at hs
    unfold rsum at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · have e : V.filter (fun e => decide (i ≤ e.1) && oLt e.2 k) = V.filter (fun e => decide (i + 1 ≤ e.1) && oLt e.2 k) :=
        List.filter_congr fun y hy => by
          have := hs.1 y.1 (List.mem_map_of_mem hy)
          have a : i ≤ y.1 := by simp only at this; omega
          have b : i + 1 ≤ y.1 := by simp only at this; omega
          simp [a, b]
      rw [List.filter_cons, List.filter_cons, e]
      cases oLt o k <;> simp
    · have := hs.1 i (List.mem_map_of_mem (f := Prod.fst) h)
      have a : ¬ i ≤ x.1 := by omega
      have b : ¬ i + 1 ≤ x.1 := by omega
      rw [List.filter_cons, List.filter_cons, decide_eq_false a, decide_eq_false b]
      exact ih hs.2 h

/-- The mixed difference of `dom` at a row with a label in `L`. -/
theorem dom_cell {e c : ℤ} (he : IsE X Y e) (hc : IsE X Y c) (h : label P e ∈ L) :
    dom X Y L P Q Z e (c + 1) - dom X Y L P Q Z (e + 1) (c + 1) - dom X Y L P Q Z e c + dom X Y L P Q Z (e + 1) c = raw (mat P Q Z) e c := by
  have i : (Finset.Ico e Y).filter (fun e => label P e ∈ L) = insert e ((Finset.Ico (e + 1) Y).filter fun e => label P e ∈ L) := by
    ext x
    have := he.2
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
    constructor
    · rintro ⟨a, b⟩
      rcases eq_or_lt_of_le a.1 with rfl | k
      · exact Or.inl rfl
      · exact Or.inr ⟨by omega, b⟩
    · rintro (rfl | ⟨a, b⟩)
      · exact ⟨by omega, h⟩
      · exact ⟨by omega, b⟩
  have j : Finset.Ico (-X) (c + 1) = insert c (Finset.Ico (-X) c) := by
    ext x; have := hc.1; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have step : ∀ t, dom X Y L P Q Z e t = ∑ c ∈ Finset.Ico (-X) t, raw (mat P Q Z) e c + dom X Y L P Q Z (e + 1) t := fun t => by
    unfold dom
    rw [i, Finset.sum_insert (by simp)]
  rw [step, step, j, Finset.sum_insert (by simp)]
  ring

theorem dom_nonneg (hZ : InGrid X Y Z) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hPQ : Under X Y P Q) {s t : ℤ} (hs : IsV X Y s) (ht : IsV X Y t) :
    0 ≤ dom X Y L P Q Z s t := by
  unfold dom
  refine Finset.sum_nonneg fun e he => Finset.sum_nonneg fun c hc => ?_
  have a := Finset.mem_Ico.mp (Finset.mem_filter.mp he).1
  have b := Finset.mem_Ico.mp hc
  rcases (unitStmt X Y P Q Z hZ hP hQ hPQ).1 e c ⟨hs.1.trans a.1, a.2⟩ ⟨b.1, b.2.trans_le ht.2⟩ with k | k <;> omega

/-- **The kernel of two strips one after the other**, by rows and by columns, is what `ant` computes from the kernels of the two. -/
theorem ant_view (hZ : InGrid X Y Z) (hP : IsCut X Y P) (hC : IsCut X Y C) (hQ : IsCut X Y Q) (PC : Under X Y P C) (CQ : Under X Y C Q)
    (hL : labels (between P Q Z) ⊆ L) {A B : View} (hA : RowView X Y L P C Z A) (hB : ColView X Y L C Q Z B) {d : ℕ} (hd : X + Y ≤ 2 ^ d) :
    RowView X Y L P Q Z (ant d 0 A B).1.1 ∧ ColView X Y L P Q Z (ant d 0 A B).1.2 := by
  have PQ : Under X Y P Q := fun s hs => (PC s hs).trans (CQ s hs)
  have hyp := antHyp_views hZ hP hC hQ PC CQ hA hB hd
  obtain ⟨fA, fB, sums⟩ := ant_correct hyp
  have tr := ant_transp hyp
  generalize (ant d 0 A B).1.1 = R at *
  generalize (ant d 0 A B).1.2 = K at *
  have sR : (R.map Prod.fst).Pairwise (· < ·) := fA ▸ hA.sorted
  have sK : (K.map Prod.fst).Pairwise (· < ·) := fB ▸ hB.sorted
  have sum : ∀ s t, IsV X Y s → IsV X Y t → (rsum R (shift X s) (shift X t) : ℤ) = dom X Y L P Q Z s t := by
    intro s t hs ht
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (dom_nonneg (L := L) hZ hP hQ PQ hs ht)
    rw [hn, minPlusAt_unique (sums _ _).1 (minPlusAt_dom hZ hP hC hQ PC CQ hL hA hB hs ht hn.symm)]
  have up : ∀ e, IsE X Y e → shift X (e + 1) = shift X e + 1 := fun e he => by unfold IsE at he; unfold shift; omega
  -- the entry of a row is its cell
  have val : ∀ e c o, Cell X Y L P Q Z e c → (shift X e, o) ∈ R → o = some (shift X c) := by
    intro e c o h m
    obtain ⟨he, hc, hl, one⟩ := h
    have ve : IsV X Y e := ⟨he.1, he.2.le⟩
    have ve' : IsV X Y (e + 1) := ⟨by have := he.1; omega, he.2⟩
    have vc : IsV X Y c := ⟨hc.1, hc.2.le⟩
    have vc' : IsV X Y (c + 1) := ⟨by have := hc.1; omega, hc.2⟩
    have g := dom_cell (Q := Q) (Z := Z) he hc hl
    rw [one, ← sum _ _ ve vc', ← sum _ _ ve' vc', ← sum _ _ ve vc, ← sum _ _ ve' vc, up e he, up c hc, rsum_next _ sR m, rsum_next _ sR m] at g
    cases o with
    | none => simp [oLt] at g
    | some x =>
      simp only [oLt, decide_eq_true_eq] at g
      congr 1
      split_ifs at g <;> push_cast at g <;> omega
  have rows : ∀ i, (∃ o, (i, o) ∈ R) ↔ ∃ e, IsE X Y e ∧ label P e ∈ L ∧ i = shift X e := by
    intro i
    have a : (∃ o, (i, o) ∈ R) ↔ i ∈ R.map Prod.fst := by simp
    rw [a, fA]
    constructor
    · intro h
      obtain ⟨⟨i, o⟩, m, rfl⟩ := List.mem_map.mp h
      obtain ⟨e, c, k, rfl, _⟩ := (hA.mem _ _).mp m
      exact ⟨e, k.1, k.2.2.1, rfl⟩
    · rintro ⟨e, he, hl, rfl⟩
      obtain ⟨c, hc, _⟩ := (unitStmt X Y P C Z hZ hP hC PC).2.1 e he
      exact List.mem_map.mpr ⟨_, (hA.mem _ _).mpr ⟨e, c, ⟨he, hc.1, hl, hc.2⟩, rfl, rfl⟩, rfl⟩
  have rv : RowView X Y L P Q Z R := by
    refine ⟨sR, fun i o => ⟨fun m => ?_, ?_⟩⟩
    · obtain ⟨e, he, hl, rfl⟩ := (rows i).mp ⟨o, m⟩
      obtain ⟨c, hc, _⟩ := (unitStmt X Y P Q Z hZ hP hQ PQ).2.1 e he
      exact ⟨e, c, ⟨he, hc.1, hl, hc.2⟩, rfl, val e c o ⟨he, hc.1, hl, hc.2⟩ m⟩
    · rintro ⟨e, c, h, rfl, rfl⟩
      obtain ⟨o, m⟩ := (rows (shift X e)).mpr ⟨e, h.1, h.2.2.1, rfl⟩
      rwa [val e c o h m] at m
  refine ⟨rv, sK, fun k o => ⟨fun m => ?_, ?_⟩⟩
  · have hk : k ∈ B.map Prod.fst := fB ▸ List.mem_map_of_mem (f := Prod.fst) m
    obtain ⟨⟨k, o'⟩, m', rfl⟩ := List.mem_map.mp hk
    obtain ⟨e', c, h, rfl, _⟩ := (hB.mem _ _).mp m'
    have hl : label Q c ∈ L :=
      (cell_label hZ hC hQ CQ ((labels_between_mono hZ PC fun _ _ => le_rfl).trans hL) h.1 h.2.1 h.2.2.2).mp h.2.2.1
    obtain ⟨e, he, _⟩ := (unitStmt X Y P Q Z hZ hP hQ PQ).2.2 c h.2.1
    have cell : Cell X Y L P Q Z e c := ⟨he.1, h.2.1, (cell_label hZ hP hQ PQ hL he.1 h.2.1 he.2).mpr hl, he.2⟩
    have mk := (tr _ _).mp ((rv.mem _ _).mpr ⟨e, c, cell, rfl, rfl⟩)
    exact ⟨e, c, cell, rfl, congrArg Prod.snd (rp_uniq sK m mk rfl)⟩
  · rintro ⟨e, c, h, rfl, rfl⟩
    exact (tr _ _).mp ((rv.mem _ _).mpr ⟨e, c, h, rfl, rfl⟩)

end DynLIS.CubeBlock.K1
