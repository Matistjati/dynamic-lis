import RangeLIS.PaperText.BPhi
import RangeLIS.PaperText.ADefs
import RangeLIS.Headline.Corridor
import RangeLIS.Headline.CorridorWorst

set_option linter.style.longLine false

/-!
# The theorems of the introduction for ranges: thm:snapshot, thm:main, thm:worst, cor:line — their terms

Positions are `1, …, n` as in the text; an array is a function `A : ℕ → Option ℤ` (`none` = empty; only `1..n` counts), and `LISr A l r` is
`LIS(A[l..r])` (`ADefs.lean`). The library numbers positions from 0 and keeps arrays as lists. This file translates (`cells`, `shift`,
`rangeLis_cells`) and defines what the statements speak of.

`Struct` packs the programs of a structure: every operation is a program of the cost model, so its result has `.val` and `.cost`. A number of
steps means something only for a given program. So the theorems are about the named programs `amortised n E` (`Corridor/WrapDefs.lean`),
`worstCase n E` (`Corridor/WorstDefs.lean`) and `corridor` (`Corridor/AlgDefs*.lean`), and not about "some" structure.
-/

namespace RangeLIS.PaperText.B

open RangeLIS.Corridor

/-- The array `A[1..n]` as a list. -/
def cells (n : ℕ) (A : ℕ → Option ℤ) : RangeLIS.Arr := (List.range n).map fun i => A (i + 1)
/-- Assignments with positions from 0. -/
def shift (us : List (ℕ × Option ℤ)) : List (ℕ × Option ℤ) := us.map fun a => (a.1 - 1, a.2)
/-- The array after the assignments `us`, in this order. -/
def applyAll (A : ℕ → Option ℤ) (us : List (ℕ × Option ℤ)) : ℕ → Option ℤ := us.foldl (fun A a => Function.update A a.1 a.2) A
/-- All assignments are to positions `1..n`. -/
def InRange (n : ℕ) (us : List (ℕ × Option ℤ)) : Prop := ∀ a ∈ us, 1 ≤ a.1 ∧ a.1 ≤ n
/-- The number of different positions that were assigned by the last `m` assignments. -/
def distinctLast (us : List (ℕ × Option ℤ)) (m : ℕ) : ℕ := ((us.drop (us.length - m)).map Prod.fst).toFinset.card

/-- A structure for arrays of `n` positions: programs of the cost model, and a number for the space after a sequence of
assignments (what it counts is said at thm:main). -/
structure Struct where
  State : Type
  build : (ℕ → Option ℤ) → Steps State
  assign : State → ℕ → Option ℤ → Steps State
  query : State → ℕ → ℕ → Steps ℕ
  space : (ℕ → Option ℤ) → List (ℕ × Option ℤ) → ℕ

/-- The state after preprocessing for `A` and the assignments `us`. -/
def Struct.run (S : Struct) (A : ℕ → Option ℤ) (us : List (ℕ × Option ℤ)) : S.State :=
  us.foldl (fun s a => (S.assign s a.1 a.2).val) (S.build A).val
/-- The time of the assignment `a` after the assignments `us`. -/
def Struct.assignTime (S : Struct) (A : ℕ → Option ℤ) (us : List (ℕ × Option ℤ)) (a : ℕ × Option ℤ) : ℕ :=
  (S.assign (S.run A us) a.1 a.2).cost
/-- The time of all assignments `us` together. -/
def Struct.totalTime (S : Struct) (A : ℕ → Option ℤ) (us : List (ℕ × Option ℤ)) : ℕ :=
  ∑ i : Fin us.length, S.assignTime A (us.take i) us[i]

/-- The structure of the proof of thm:main. -/
noncomputable def amortised (n E : ℕ) : Struct where
  State := Wrap.State corridor
  build A := Wrap.build corridor (Wrap.fixed E) (cells n A)
  assign s x y := Wrap.assign corridor s (x - 1) y
  query s l r := Wrap.query corridor s (l - 1) (r - 1)
  space A us := Wrap.memory corridor (Wrap.fixed E) (cells n A) (shift us)
/-- The structure of the proof of thm:worst. -/
noncomputable def worstCase (n E : ℕ) : Struct where
  State := Worst.State corridor
  build A := Worst.build corridor (Wrap.fixed E) (Worst.phiS 149) (cells n A)
  assign s x y := Worst.assign corridor s (x - 1) y
  query s l r := Worst.query corridor s (l - 1) (r - 1)
  space A us := Worst.memory corridor (Wrap.fixed E) (Worst.phiS 149) (cells n A) (shift us)

/-! ### Translation -/

theorem cells_length (n : ℕ) (A : ℕ → Option ℤ) : (cells n A).length = n := by simp [cells]
theorem shift_length (us : List (ℕ × Option ℤ)) : (shift us).length = us.length := by simp [shift]
theorem get_cells (n : ℕ) (A : ℕ → Option ℤ) (i : ℕ) : RangeLIS.get (cells n A) i = if i < n then A (i + 1) else none := by
  unfold RangeLIS.get cells
  split_ifs with h
  · simp [h]
  · simp [h]

theorem cells_set {n x : ℕ} (A : ℕ → Option ℤ) (y : Option ℤ) (hx : 1 ≤ x) : (cells n A).set (x - 1) y = cells n (Function.update A x y) := by
  refine List.ext_getElem (by simp [cells]) fun i h1 h2 => ?_
  simp only [cells, List.getElem_set, List.getElem_map, List.getElem_range, Function.update_apply]
  by_cases h : x - 1 = i
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem opsApply_cells {n : ℕ} (us : List (ℕ × Option ℤ)) : ∀ A, InRange n us → opsApply (cells n A) (shift us) = cells n (applyAll A us) := by
  induction us with
  | nil => intro A _; rfl
  | cons a us ih =>
    intro A h
    have h1 := h a (by simp)
    have := ih (Function.update A a.1 a.2) fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [opsApply, shift, applyAll, List.map_cons, List.foldl_cons] at this ⊢
    rw [cells_set A a.2 h1.1]; exact this

/-- The brute-force number of the library is `LIS(A[l..r])` of the text. -/
theorem rangeLis_cells {n l r : ℕ} (A : ℕ → Option ℤ) (hl : 1 ≤ l) (hlr : l ≤ r) (hr : r ≤ n) :
    rangeLis (cells n A) (l - 1) (r - 1) = LISr A l r := by
  have hb : ∀ s, IncSubArr A l r s → s.length ≤ rangeLis (cells n A) (l - 1) (r - 1) := fun s hs => by
    have hg : ∀ h ∈ s, RangeLIS.get (cells n A) (h - 1) = A h := fun h hh => by
      have := hs.range h hh
      rw [get_cells, ite_eq_left (by omega), show h - 1 + 1 = h by omega]
    have hc : RangeLIS.IsChain (cells n A) (l - 1) (r - 1) (s.map (· - 1)) := by
      constructor
      · intro i hi
        obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hi
        have := hs.range h hh
        exact ⟨by omega, by omega, by rw [hg h hh]; exact hs.cell h hh⟩
      · rw [List.pairwise_map]
        refine ((List.Pairwise.and_mem.1 (hs.left.and hs.inc)).imp ?_)
        rintro a b ⟨ha, hb, h1, h2⟩
        have := hs.range a ha
        rw [hg a ha, hg b hb]
        exact ⟨by omega, h2⟩
    simpa using RangeLIS.IsChain.length_le hc
  obtain ⟨c, hc, hlen⟩ := Basket.exists_maxChain (cells n A) (l - 1) (r - 1)
  have hs : IncSubArr A l r (c.map (· + 1)) := by
    have hg : ∀ i ∈ c, RangeLIS.get (cells n A) i = A (i + 1) := fun i hi => by
      have := hc.1 i hi
      rw [get_cells, ite_eq_left (by omega)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.pairwise_map]; exact hc.2.imp fun h => by have := h.1; omega
    · intro h hh
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hh
      have := hc.1 i hi
      omega
    · intro h hh
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hh
      rw [← hg i hi]; exact (hc.1 i hi).2.2
    · rw [List.pairwise_map]
      refine (List.Pairwise.and_mem.1 hc.2).imp ?_
      rintro a b ⟨ha, hb, h1, h2⟩
      rw [hg a ha, hg b hb] at h2; exact h2
  refine le_antisymm ?_ ?_
  · rw [← hlen]
    refine le_csSup ⟨rangeLis (cells n A) (l - 1) (r - 1), fun m hm => ?_⟩ ⟨c.map (· + 1), hs, by simp⟩
    obtain ⟨s, h1, rfl⟩ := hm
    exact hb s h1
  · refine csSup_le ⟨(c.map (· + 1)).length, c.map (· + 1), hs, rfl⟩ ?_
    rintro m ⟨s, h1, rfl⟩
    exact hb s h1

theorem touched_card {n : ℕ} {us : List (ℕ × Option ℤ)} (h : InRange n us) (m k : ℕ) (hm : m = us.length - k) :
    (Wrap.touched n ((shift us).drop m)).card = distinctLast us k := by
  subst hm
  unfold Wrap.touched distinctLast shift
  have hd : ∀ x ∈ ((us.drop (us.length - k)).map Prod.fst).toFinset, 1 ≤ x ∧ x ≤ n := fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    exact h a (List.mem_of_mem_drop ha)
  rw [← Finset.card_image_of_injOn (f := fun x => x - 1) (s := ((us.drop (us.length - k)).map Prod.fst).toFinset)
    (fun x hx y hy e => by have := hd x hx; have := hd y hy; simp only at e; omega)]
  congr 1
  ext x
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨⟨b, hb, rfl⟩, -⟩
    rw [← List.map_drop] at hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact ⟨a.1, ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    have := h a (List.mem_of_mem_drop ha)
    refine ⟨⟨(a.1 - 1, a.2), ?_, rfl⟩, by omega⟩
    rw [← List.map_drop]
    exact List.mem_map.2 ⟨a, ha, rfl⟩

theorem changed_amortised {n E : ℕ} {us : List (ℕ × Option ℤ)} (h : InRange n us) :
    Wrap.changed E n (shift us) = distinctLast us (us.length % E) := by
  refine touched_card h _ _ ?_
  rw [Wrap.snapAt, shift_length]
  have := Nat.div_add_mod' us.length E; omega

theorem changed_worst {n E : ℕ} {us : List (ℕ × Option ℤ)} (h : InRange n us) :
    Worst.changed E n (shift us) = distinctLast us (if us.length < E then us.length else E + us.length % E) := by
  refine touched_card h _ _ ?_
  rw [Worst.served, shift_length]
  have h1 := Nat.div_add_mod' us.length E
  split_ifs with hE
  · rw [Nat.div_eq_of_lt hE]; simp
  · rcases Nat.eq_zero_or_pos E with rfl | h0
    · simp
    · have h2 : 1 ≤ us.length / E := (Nat.one_le_div_iff h0).2 (by omega)
      rw [Nat.sub_mul, one_mul]; omega

theorem run_amortised (n E : ℕ) (A : ℕ → Option ℤ) (us : List (ℕ × Option ℤ)) :
    (amortised n E).run A us = Wrap.run corridor (Wrap.fixed E) (cells n A) (shift us) := by
  unfold Struct.run Wrap.run shift; rw [List.foldl_map]; rfl
theorem run_worst (n E : ℕ) (A : ℕ → Option ℤ) (us : List (ℕ × Option ℤ)) :
    (worstCase n E).run A us = Worst.run corridor (Wrap.fixed E) (Worst.phiS 149) (cells n A) (shift us) := by
  unfold Struct.run Worst.run shift; rw [List.foldl_map]; rfl

theorem totalTime_eq (S : Struct) (A : ℕ → Option ℤ) (us : List (ℕ × Option ℤ)) (a : ℕ × Option ℤ) :
    S.totalTime A us = ∑ i ∈ Finset.range us.length, S.assignTime A (us.take i) (us.getD i a) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => S.assignTime A (us.take i) (us.getD i a))]
  exact Finset.sum_congr rfl fun i _ => by rw [List.getD_eq_getElem _ _ i.2]; rfl

theorem totalTime_append (S : Struct) (A : ℕ → Option ℤ) (us : List (ℕ × Option ℤ)) (a : ℕ × Option ℤ) :
    S.totalTime A (us ++ [a]) = S.totalTime A us + S.assignTime A us a := by
  rw [totalTime_eq _ _ _ a, totalTime_eq _ _ us a, List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [List.take_append_of_le_length hi.le, List.getD_append _ _ _ _ hi]
  · simp

/-- The sum of the times is what the library calls `total`. -/
theorem total_amortised (n E : ℕ) (A : ℕ → Option ℤ) (us : List (ℕ × Option ℤ)) :
    (amortised n E).totalTime A us = Wrap.total corridor (Wrap.fixed E) (cells n A) (shift us) := by
  have hb : ∀ us, (Wrap.booked corridor (Wrap.fixed E) (cells n A) (shift us)).1 = Wrap.run corridor (Wrap.fixed E) (cells n A) (shift us) := fun us => by
    induction us using List.reverseRecOn with
    | nil => rfl
    | append_singleton us a ih =>
      simp only [shift, List.map_append, List.map_cons, List.map_nil] at ih ⊢
      simp only [Wrap.booked, Wrap.run, List.foldl_append, List.foldl_cons, List.foldl_nil, Wrap.book] at ih ⊢
      rw [ih]
  induction us using List.reverseRecOn with
  | nil => rfl
  | append_singleton us a ih =>
    rw [totalTime_append, ih, Struct.assignTime, run_amortised, ← hb us]
    simp only [Wrap.total, shift, List.map_append, List.map_cons, List.map_nil, Wrap.booked, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Wrap.book]
    rfl

end RangeLIS.PaperText.B
