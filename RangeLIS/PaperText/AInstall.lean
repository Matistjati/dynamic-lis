import RangeLIS.PaperText.ACount

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Section 13 of paper 1, "The edits of a query" (`sec:install`)

The section has no numbered statement. Its claims are used by `lem:count` and by the cost of a query: the snapshot becomes the present by at most
`2e` edits, the present words of the leaves together are the word of the present array, and the edits of a node lead from its word in the snapshot to
its present word, through words.

* `keyAt A h`        the key `(A[h], -h)` in the lexicographic order
* `IsPool`           the cells of the present at the given positions, sorted by their keys
* `leavesI`          the leaves (gap, cell, gap, …, gap), each with its word in the snapshot and its present word
* `leafCnt`          the number of edits of a leaf
* `install`          everything together; `install_gap`: which heights enter which gap
-/

namespace RangeLIS.PaperText

/-- The key `(A[h], -h)` of the cell at `h`, in the lexicographic order. (For an empty position it has no meaning and is not used.) -/
def keyAt (A : Arr) (h : ℕ) : ℤ ×ₗ ℤ := toLex ((A h).getD 0, -(h : ℤ))

/-- "It determines `h`. So different positions never have the same key, even at different times." So "if it is equal to one of them", then it "is the key
of the cell at `h` itself". -/
theorem keyAt_inj {A B : Arr} {h h' : ℕ} (e : keyAt A h = keyAt B h') : h = h' := by
  have := congrArg (fun x => (ofLex x).2) e
  simp only [keyAt, ofLex_toLex] at this
  omega

theorem keyLT_iff_keyAt {A : Arr} {h h' : ℕ} (ha : (A h).isSome) (ha' : (A h').isSome) : keyLT A h h' ↔ keyAt A h < keyAt A h' := by
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 ha
  obtain ⟨a', e'⟩ := Option.isSome_iff_exists.1 ha'
  simp only [keyLT, keyAt, e, e', Option.mem_def, Option.some.injEq, exists_eq_left', Option.getD_some]

theorem IsWordOf.pairwise {A : Arr} {n : ℕ} {w : List ℕ} (h : IsWordOf A n w) : w.Pairwise fun a b => keyAt A a < keyAt A b :=
  h.sorted.imp_of_mem fun ha hb hab => (keyLT_iff_keyAt ((h.mem _).1 ha).2.2 ((h.mem _).1 hb).2.2).1 hab

theorem IsWordOf.isWord {A : Arr} {n : ℕ} {w : List ℕ} (h : IsWordOf A n w) : IsWord w :=
  ⟨h.pairwise.imp fun hab e => absurd hab (by rw [e]; exact lt_irrefl _), fun a ha => ((h.mem a).1 ha).1⟩

/-- The new cells: "for a given position `h` with a cell in the present, the height `h` enters a gap". `H` is the set of the given positions. The list is
sorted: "inside a gap the new heights are sorted by their keys". -/
structure IsPool (B : Arr) (n : ℕ) (H : Finset ℕ) (ins : List ℕ) : Prop where
  mem : ∀ h, h ∈ ins ↔ h ∈ H ∧ 1 ≤ h ∧ h ≤ n ∧ (B h).isSome
  sorted : ins.Pairwise fun a b => keyAt B a < keyAt B b

/-- The leaves with the pair (word in the snapshot, present word), for the cells `cs` of the snapshot and the new cells `ins`. "A gap, the cell with the
smallest key, a gap, the next cell, and so on, up to a last gap." "For a given position `h` with a cell in the snapshot, the height `h` leaves its leaf." A
new cell "enters a gap: we search the key of the present cell among the keys of the snapshot. If it lies between two of them, we take the gap between
these two; if it is equal to one of them, … we take the gap before it." -/
def leavesI (A B : Arr) (H : Finset ℕ) : List ℕ → List ℕ → List (List ℕ × List ℕ)
  | [], ins => [([], ins)]
  | c :: cs, ins => ([], ins.filter fun h => decide (keyAt B h ≤ keyAt A c)) :: ([c], if c ∈ H then [] else [c]) ::
      leavesI A B H cs (ins.filter fun h => decide (keyAt A c < keyAt B h))

/-- The number of edits of a leaf: heights that leave plus heights that enter. -/
def leafCnt (l : List ℕ × List ℕ) : ℕ := (l.1.length - l.2.length) + (l.2.length - l.1.length)

variable {A B : Arr} {n : ℕ} {H : Finset ℕ}

theorem leavesI_length : ∀ cs ins, (leavesI A B H cs ins).length = 2 * cs.length + 1
  | [], _ => rfl
  | c :: cs, ins => by simp only [leavesI, List.length_cons, leavesI_length cs]; omega

theorem leavesI_old : ∀ cs ins, (leavesI A B H cs ins).flatMap Prod.fst = cs
  | [], _ => rfl
  | c :: cs, ins => by simp only [leavesI, List.flatMap_cons, leavesI_old cs, List.nil_append, List.singleton_append]

/-- "In the leaf of a cell there is at most one edit, a deletion; in a gap all edits are insertions." -/
theorem leavesI_leaf : ∀ cs ins, ∀ l ∈ leavesI A B H cs ins, l.1 = [] ∨ ∃ c, l.1 = [c] ∧ (l.2 = [c] ∨ l.2 = [] ∧ c ∈ H)
  | [], _, l, h => by rw [List.mem_singleton.1 h]; exact Or.inl rfl
  | c :: cs, ins, l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl rfl
    · rcases List.mem_cons.1 h with rfl | h
      · by_cases hc : c ∈ H <;> simp [hc]
      · exact leavesI_leaf cs _ l h

/-- The number of all edits: every given cell of the snapshot and every given cell of the present once. -/
theorem leavesI_cnt : ∀ cs ins, ((leavesI A B H cs ins).map leafCnt).sum = (cs.filter fun c => decide (c ∈ H)).length + ins.length
  | [], ins => by simp [leavesI, leafCnt]
  | c :: cs, ins => by
    have h1 : (ins.filter fun h => decide (keyAt B h ≤ keyAt A c)).length + (ins.filter fun h => decide (keyAt A c < keyAt B h)).length = ins.length := by
      have := List.length_eq_length_filter_add (l := ins) fun h => decide (keyAt B h ≤ keyAt A c)
      rw [this]; congr 2; exact List.filter_congr fun h _ => by simp [← not_le]
    simp only [leavesI, List.map_cons, List.sum_cons, leavesI_cnt cs]
    by_cases hc : c ∈ H <;> simp [leafCnt, hc] <;> omega

/-- "Then the concatenation of the present words of all leaves is" sorted by the keys of the present, and has the right elements. -/
theorem leavesI_new : ∀ cs ins, cs.Pairwise (fun a b => keyAt A a < keyAt A b) → (∀ c ∈ cs, c ∉ H → keyAt B c = keyAt A c) →
    ins.Pairwise (fun a b => keyAt B a < keyAt B b) → (∀ h ∈ ins, h ∈ H) →
    ((leavesI A B H cs ins).flatMap Prod.snd).Pairwise (fun a b => keyAt B a < keyAt B b) ∧
    ∀ h, h ∈ (leavesI A B H cs ins).flatMap Prod.snd ↔ h ∈ ins ∨ (h ∈ cs ∧ h ∉ H)
  | [], ins, _, _, h3, _ => by simpa [leavesI] using h3
  | c :: cs, ins, h1, h2, h3, h4 => by
    obtain ⟨h5, h6⟩ := List.pairwise_cons.1 h1
    obtain ⟨g1, g2⟩ := leavesI_new cs (ins.filter fun h => decide (keyAt A c < keyAt B h)) h6 (fun c' hc' => h2 c' (List.mem_cons_of_mem _ hc'))
      (h3.sublist List.filter_sublist) fun h hh => h4 h (List.mem_of_mem_filter hh)
    have late : ∀ h, h ∈ (leavesI A B H cs (ins.filter fun h => decide (keyAt A c < keyAt B h))).flatMap Prod.snd → keyAt A c < keyAt B h := fun h hh => by
      rcases (g2 h).1 hh with hh | ⟨hh, hn⟩
      · simpa using (List.mem_filter.1 hh).2
      · rw [h2 h (List.mem_cons_of_mem _ hh) hn]; exact h5 h hh
    have cell : ∀ h, h ∈ (if c ∈ H then [] else [c]) ↔ h = c ∧ c ∉ H := fun h => by by_cases hc : c ∈ H <;> simp [hc]
    simp only [leavesI, List.flatMap_cons]
    refine ⟨?_, fun h => ?_⟩
    · refine List.pairwise_append.2 ⟨h3.sublist List.filter_sublist, List.pairwise_append.2 ⟨by by_cases hc : c ∈ H <;> simp [hc], g1, ?_⟩, ?_⟩
      · intro a ha b hb
        obtain ⟨rfl, hn⟩ := (cell a).1 ha
        rw [h2 a List.mem_cons_self hn]; exact late b hb
      · intro a ha b hb
        have ha' : a ∈ ins ∧ keyAt B a ≤ keyAt A c := by simpa using ha
        rcases List.mem_append.1 hb with hb | hb
        · obtain ⟨rfl, hn⟩ := (cell b).1 hb
          rw [h2 b List.mem_cons_self hn]
          refine lt_of_le_of_ne ha'.2 fun e => hn ?_
          rw [← keyAt_inj e]; exact h4 a ha'.1
        · exact ha'.2.trans_lt (late b hb)
    · rw [List.mem_append, List.mem_append, cell, g2, List.mem_filter, List.mem_filter, List.mem_cons]
      simp only [decide_eq_true_eq]
      constructor
      · rintro (h | ⟨rfl, h⟩ | h | h)
        exacts [Or.inl h.1, Or.inr ⟨Or.inl rfl, h⟩, Or.inl h.1, Or.inr ⟨Or.inr h.1, h.2⟩]
      · rintro (h | ⟨rfl | h, hn⟩)
        · rcases le_or_gt (keyAt B ‹ℕ›) (keyAt A c) with h' | h'
          exacts [Or.inl ⟨h, h'⟩, Or.inr (Or.inr (Or.inl ⟨h, h'⟩))]
        · exact Or.inr (Or.inl ⟨rfl, hn⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨h, hn⟩))

/-- Which gap: the new heights in the gap number `i` (after `i` cells) are those whose present key is larger than the keys of all cells before the gap and
at most those of all cells behind it. So a key between two keys of the snapshot goes between them, and a key that is equal to one goes before it. -/
theorem install_gap : ∀ (cs ins : List ℕ), cs.Pairwise (fun a b => keyAt A a < keyAt A b) → ∀ i ≤ cs.length, ∃ g, (leavesI A B H cs ins)[2 * i]? = some ([], g) ∧
    ∀ h, h ∈ g ↔ h ∈ ins ∧ (∀ c ∈ cs.take i, keyAt A c < keyAt B h) ∧ ∀ c ∈ cs.drop i, keyAt B h ≤ keyAt A c
  | [], ins, _, i, hi => by
    obtain rfl : i = 0 := by simpa using hi
    exact ⟨ins, rfl, by simp⟩
  | c :: cs, ins, h1, 0, _ => by
    refine ⟨_, rfl, fun h => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq, List.take_zero, List.not_mem_nil, false_implies, implies_true, true_and, List.drop_zero, List.mem_cons,
      forall_eq_or_imp]
    exact ⟨fun h2 => ⟨h2.1, h2.2, fun c' hc' => h2.2.trans ((List.pairwise_cons.1 h1).1 c' hc').le⟩, fun h2 => ⟨h2.1, h2.2.1⟩⟩
  | c :: cs, ins, h1, i + 1, hi => by
    obtain ⟨g, g1, g2⟩ := install_gap cs (ins.filter fun h => decide (keyAt A c < keyAt B h)) (List.pairwise_cons.1 h1).2 i (by simpa using hi)
    refine ⟨g, ?_, fun h => ?_⟩
    · rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring]; exact g1
    · rw [g2 h]
      simp only [List.mem_filter, decide_eq_true_eq, List.take_succ_cons, List.drop_succ_cons, List.mem_cons, forall_eq_or_imp]
      tauto

end RangeLIS.PaperText
