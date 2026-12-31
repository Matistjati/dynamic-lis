import Mathlib

set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# The definitions of Section "Common preliminaries" (Section 2 of paper 1): words, transfers, keys, the LIS of a range

Each definition says what it is in the text. Nothing here comes from the library of the project, so a
reader needs only this file and Mathlib. The lemmas in this file only show that the definitions are the
intended ones.

* `IsWord w`           a word: a finite sequence of distinct positive integers
* `IncSub w x z s`     `s` is an increasing subsequence of `w` with all heights in `(x, z]`
* `transfer w x z`     `T_w(x, z)`, the largest length of such an `s` (Definition "transfer")
* `Arr`                an array: a position holds an integer or is empty
* `IncSubArr`, `LISr`  an increasing subsequence of `A[l..r]`; the length of a longest one
* `keyLT`, `IsWordOf`  the order of the keys `(A[h], -h)`; `w` is the word `w(A)` of the array
-/

namespace RangeLIS.PaperText

/-- "A *word* is a finite sequence of distinct positive integers, which we call *heights*." -/
structure IsWord (w : List ℕ) : Prop where
  /-- the heights are distinct -/
  nodup : w.Nodup
  /-- the heights are positive -/
  pos : ∀ h ∈ w, 0 < h

/-- `s` is an increasing subsequence of `w` with all heights in `(x, z] = {x+1, …, z}`. -/
structure IncSub (w : List ℕ) (x z : ℕ) (s : List ℕ) : Prop where
  /-- a subsequence of `w` -/
  sub : s.Sublist w
  /-- increasing: every element is smaller than all later ones -/
  inc : s.Pairwise (· < ·)
  /-- all heights in the window -/
  win : ∀ h ∈ s, x < h ∧ h ≤ z

/-- The transfer `T_w(x, z)`: the largest length of an increasing subsequence of `w` with all heights in
`(x, z]`. (That the maximum exists is `transfer_isGreatest`.) For `x > z` the value is `0`; the text does
not use such pairs. -/
noncomputable def transfer (w : List ℕ) (x z : ℕ) : ℕ :=
  sSup {m | ∃ s, IncSub w x z s ∧ s.length = m}

theorem incSub_nil (w : List ℕ) (x z : ℕ) : IncSub w x z [] :=
  ⟨List.nil_sublist _, List.Pairwise.nil, by simp⟩

theorem transfer_bddAbove (w : List ℕ) (x z : ℕ) :
    BddAbove {m | ∃ s, IncSub w x z s ∧ s.length = m} :=
  ⟨w.length, by rintro m ⟨s, hs, rfl⟩; exact hs.sub.length_le⟩

/-- `transfer` is the maximum of Definition "transfer". -/
theorem transfer_isGreatest (w : List ℕ) (x z : ℕ) :
    IsGreatest {m | ∃ s, IncSub w x z s ∧ s.length = m} (transfer w x z) :=
  ⟨Nat.sSup_mem ⟨0, [], incSub_nil w x z, rfl⟩ (transfer_bddAbove w x z),
    fun _ hm => le_csSup (transfer_bddAbove w x z) hm⟩

theorem IncSub.length_le {w s : List ℕ} {x z : ℕ} (h : IncSub w x z s) : s.length ≤ transfer w x z :=
  (transfer_isGreatest w x z).2 ⟨s, h, rfl⟩

theorem exists_incSub (w : List ℕ) (x z : ℕ) : ∃ s, IncSub w x z s ∧ s.length = transfer w x z :=
  (transfer_isGreatest w x z).1

/-- To show `T_w(x, z) ≤ m`, bound every increasing subsequence. -/
theorem transfer_le {w : List ℕ} {x z m : ℕ} (h : ∀ s, IncSub w x z s → s.length ≤ m) :
    transfer w x z ≤ m := by
  obtain ⟨s, hs, hl⟩ := exists_incSub w x z
  exact hl ▸ h s hs

/-! ### A recursion for examples -/

/-- The same number by a recursion over the word; only used to compute examples. -/
def transferRec : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | h :: w, x, z => if x < h ∧ h ≤ z then max (transferRec w x z) (transferRec w h z + 1) else transferRec w x z

theorem transfer_nil (x z : ℕ) : transfer [] x z = 0 :=
  Nat.le_zero.1 (transfer_le fun s hs => by simp [List.eq_nil_of_sublist_nil hs.sub])

theorem transfer_cons (h : ℕ) (w : List ℕ) (x z : ℕ) :
    transfer (h :: w) x z =
      if x < h ∧ h ≤ z then max (transfer w x z) (transfer w h z + 1) else transfer w x z := by
  have h1 : transfer w x z ≤ transfer (h :: w) x z := by
    obtain ⟨s, hs, hl⟩ := exists_incSub w x z
    exact hl ▸ IncSub.length_le ⟨hs.sub.cons _, hs.inc, hs.win⟩
  split_ifs with hh
  · refine le_antisymm (transfer_le fun s hs => ?_) (max_le h1 ?_)
    · rcases s with _ | ⟨a, s⟩
      · simp
      · rcases List.sublist_cons_iff.1 hs.sub with h2 | ⟨r, hr, h2⟩
        · exact le_max_of_le_left (IncSub.length_le ⟨h2, hs.inc, hs.win⟩)
        · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
          refine le_max_of_le_right ?_
          have h3 := List.pairwise_cons.1 hs.inc
          simpa using IncSub.length_le (w := w) (x := a) (z := z)
            ⟨h2, h3.2, fun b hb => ⟨h3.1 b hb, (hs.win b (List.mem_cons_of_mem _ hb)).2⟩⟩
    · obtain ⟨s, hs, hl⟩ := exists_incSub w h z
      rw [← hl]
      refine IncSub.length_le (s := h :: s) ⟨hs.sub.cons_cons _, List.pairwise_cons.2
        ⟨fun b hb => (hs.win b hb).1, hs.inc⟩, ?_⟩
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hh
      · exact ⟨hh.1.trans (hs.win b hb).1, (hs.win b hb).2⟩
  · refine le_antisymm (transfer_le fun s hs => ?_) h1
    rcases List.sublist_cons_iff.1 hs.sub with h2 | ⟨r, rfl, h2⟩
    · exact IncSub.length_le ⟨h2, hs.inc, hs.win⟩
    · exact absurd (hs.win h (by simp)) hh

theorem transfer_eq_rec (w : List ℕ) (x z : ℕ) : transfer w x z = transferRec w x z := by
  induction w generalizing x with
  | nil => simp [transfer_nil, transferRec]
  | cons h w ih => rw [transfer_cons, transferRec, ih, ih]

/-! ### Arrays, keys, the LIS of a range -/

/-- "The array is `A[1..n]`. A position holds an integer or is *empty*." Position `h` is `A h`; only the
positions `1, …, n` count. -/
abbrev Arr := ℕ → Option ℤ

/-- `s` (a list of positions, left to right) is a strictly increasing subsequence of the subarray
`A[l..r]`. "Empty positions never belong to a subsequence." -/
structure IncSubArr (A : Arr) (l r : ℕ) (s : List ℕ) : Prop where
  /-- from left to right -/
  left : s.Pairwise (· < ·)
  /-- positions of the range -/
  range : ∀ h ∈ s, l ≤ h ∧ h ≤ r
  /-- no empty position -/
  cell : ∀ h ∈ s, (A h).isSome
  /-- the values increase strictly -/
  inc : s.Pairwise fun h h' => ∀ a ∈ A h, ∀ a' ∈ A h', a < a'

/-- `LIS(A[l..r])`: the length of a longest strictly increasing subsequence of the subarray. -/
noncomputable def LISr (A : Arr) (l r : ℕ) : ℕ :=
  sSup {m | ∃ s, IncSubArr A l r s ∧ s.length = m}

/-- "We give the cell at position `h` the *key* `(A[h], -h)` and compare keys lexicographically." This is
"the key of `h` is smaller than the key of `h'`", for two cells. -/
def keyLT (A : Arr) (h h' : ℕ) : Prop :=
  ∃ a ∈ A h, ∃ a' ∈ A h', toLex (a, -(h : ℤ)) < toLex (a', -(h' : ℤ))

/-- `w` is the word `w(A)` of the array: it "lists the non-empty positions by increasing key"
(Section "The index of a snapshot"). -/
structure IsWordOf (A : Arr) (n : ℕ) (w : List ℕ) : Prop where
  /-- exactly the non-empty positions of `1..n` -/
  mem : ∀ h, h ∈ w ↔ 1 ≤ h ∧ h ≤ n ∧ (A h).isSome
  /-- by increasing key -/
  sorted : w.Pairwise (keyLT A)

end RangeLIS.PaperText
