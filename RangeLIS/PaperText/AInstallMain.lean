import RangeLIS.PaperText.AInstall

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Section 13 of paper 1, "The edits of a query" (`sec:install`): the edits of a node

`Edits.of_sublist`, `Edits.to_sublist`: deletions and insertions one by one. `install`: the claims of the section, for all nodes at once: a node is a list
of consecutive leaves.
-/

namespace RangeLIS.PaperText

theorem Edits.trans {d d' : ℕ} {u v w : List ℕ} (h : Edits d u v) (h' : Edits d' v w) : Edits (d + d') u w := by
  induction h' with
  | refl _ _ => exact h
  | insert _ hw ih => exact (ih h).insert hw
  | delete _ ih => exact (ih h).delete

/-- Heights leave a word one by one; "every intermediate state is a word again" is a part of `Edits`. -/
theorem Edits.to_sublist {w' w : List ℕ} (h : w'.Sublist w) : ∀ a, IsWord (a ++ w) → Edits (w.length - w'.length) (a ++ w) (a ++ w') := by
  induction h with
  | slnil => exact fun a ha => Edits.refl _ ha
  | @cons l₁ l₂ x hs ih =>
    intro a ha
    have h1 := ih (a ++ [x]) (by simpa using ha)
    have h2 := hs.length_le
    rw [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append] at h1
    rw [List.length_cons, Nat.sub_add_comm h2]
    exact h1.delete
  | @cons_cons l₁ l₂ x hs ih =>
    intro a ha
    have h1 := ih (a ++ [x]) (by simpa using ha)
    rw [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append] at h1
    rw [List.length_cons, List.length_cons, Nat.add_sub_add_right]
    exact h1

theorem IsWord.sublist {w' w : List ℕ} (hw : IsWord w) (h : w'.Sublist w) : IsWord w' := ⟨hw.nodup.sublist h, fun x hx => hw.pos x (h.subset hx)⟩

/-- Heights enter a word one by one. -/
theorem Edits.of_sublist {w' w : List ℕ} (h : w'.Sublist w) : ∀ a, IsWord (a ++ w) → Edits (w.length - w'.length) (a ++ w') (a ++ w) := by
  induction h with
  | slnil => exact fun a ha => Edits.refl _ ha
  | @cons l₁ l₂ x hs ih =>
    intro a ha
    have h2 := hs.length_le
    rw [List.length_cons, Nat.sub_add_comm h2]
    exact (ih a (ha.sublist ((List.sublist_cons_self x l₂).append_left a))).insert ha
  | @cons_cons l₁ l₂ x hs ih =>
    intro a ha
    have h1 := ih (a ++ [x]) (by simpa using ha)
    rw [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append] at h1
    rw [List.length_cons, List.length_cons, Nat.add_sub_add_right]
    exact h1

/-- What is left of a leaf after the deletions and before the insertions. -/
def stay (l : List ℕ × List ℕ) : List ℕ := if l.1 = [] then [] else l.2

/-- For a list of leaves: after the deletions the word is a part of the old and of the new word, and the two differences together are the edits. -/
theorem stay_spec : ∀ M : List (List ℕ × List ℕ), (∀ l ∈ M, l.1 = [] ∨ ∃ c, l.1 = [c] ∧ (l.2 = [c] ∨ l.2 = [])) →
    (M.flatMap stay).Sublist (M.flatMap Prod.fst) ∧ (M.flatMap stay).Sublist (M.flatMap Prod.snd) ∧
    ((M.flatMap Prod.fst).length - (M.flatMap stay).length) + ((M.flatMap Prod.snd).length - (M.flatMap stay).length) = (M.map leafCnt).sum
  | [], _ => ⟨List.Sublist.slnil, List.Sublist.slnil, rfl⟩
  | l :: M, h => by
    obtain ⟨h1, h2, h3⟩ := stay_spec M fun l hl => h l (List.mem_cons_of_mem _ hl)
    have key : (stay l).Sublist l.1 ∧ (stay l).Sublist l.2 ∧ (l.1.length - (stay l).length) + (l.2.length - (stay l).length) = leafCnt l := by
      rcases h l List.mem_cons_self with e | ⟨c, e, e' | e'⟩ <;> simp [stay, leafCnt, *]
    have a1 := h1.length_le
    have a2 := h2.length_le
    have a3 := key.1.length_le
    have a4 := key.2.1.length_le
    have a5 := key.2.2
    refine ⟨?_, ?_, ?_⟩
    · simpa only [List.flatMap_cons] using key.1.append h1
    · simpa only [List.flatMap_cons] using key.2.1.append h2
    · simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]; omega

/-- **`sec:install`** (Section "The edits of a query"). "Let `e` positions be given, and suppose that the present array agrees with the snapshot at all
others." `A` is the snapshot, `B` the present, `H` the set of the given positions, `wA` the word of the snapshot, `ins` the new cells sorted by their
keys, and `L` the list of the leaves.
1. there are `2m+1` leaves, and their words in the snapshot together are the word of the snapshot;
2. "the concatenation of the present words of all leaves is the word of the present array";
3. "In the leaf of a cell there is at most one edit, a deletion; in a gap all edits are insertions";
4. "We turn the snapshot into the present by at most `2e` edits": the numbers of edits of all leaves add up to at most `2e`;
5. for every node, that is, for consecutive leaves `M`: "The deletions are carried out first and then the insertions": the word `mid` between them is a
   part of both words, so the first edits only delete and the last ones only insert; "every intermediate state is a word again" (part of `Edits`); and
   the number of edits is the sum `d_v` over the leaves (so "the numbers of the children of `v` add up to `d_v`").
Difference: none. This gives the hypothesis `Edits d w₀ w` of `lem:count` for every node. New proof. -/
theorem install {A B : Arr} {n : ℕ} {H : Finset ℕ} {wA ins : List ℕ} (hA : IsWordOf A n wA) (hagree : ∀ h, 1 ≤ h → h ≤ n → h ∉ H → A h = B h)
    (hins : IsPool B n H ins) :
    let L := leavesI A B H wA ins
    (L.length = 2 * wA.length + 1 ∧ L.flatMap Prod.fst = wA) ∧
    IsWordOf B n (L.flatMap Prod.snd) ∧
    (∀ l ∈ L, l.1 = [] ∨ ∃ c, l.1 = [c] ∧ (l.2 = [c] ∨ l.2 = [] ∧ c ∈ H)) ∧
    (L.map leafCnt).sum ≤ 2 * H.card ∧
    ∀ M, M <:+: L → ∃ mid d₁ d₂, mid.Sublist (M.flatMap Prod.fst) ∧ mid.Sublist (M.flatMap Prod.snd) ∧
      Edits d₁ (M.flatMap Prod.fst) mid ∧ d₁ = (M.flatMap Prod.fst).length - mid.length ∧
      Edits d₂ mid (M.flatMap Prod.snd) ∧ d₂ = (M.flatMap Prod.snd).length - mid.length ∧
      d₁ + d₂ = (M.map leafCnt).sum ∧ Edits (M.map leafCnt).sum (M.flatMap Prod.fst) (M.flatMap Prod.snd) := by
  intro L
  have hsame : ∀ c ∈ wA, c ∉ H → keyAt B c = keyAt A c := fun c hc hn => by
    have := (hA.mem c).1 hc
    simp only [keyAt, hagree c this.1 this.2.1 hn]
  obtain ⟨h1, h2⟩ := leavesI_new wA ins hA.pairwise hsame hins.sorted fun h hh => ((hins.mem h).1 hh).1
  have hmem : ∀ h, h ∈ L.flatMap Prod.snd ↔ 1 ≤ h ∧ h ≤ n ∧ (B h).isSome := fun h => by
    rw [h2, hins.mem, hA.mem]
    by_cases hH : h ∈ H
    · simp [hH]
    · constructor
      · rintro (h' | ⟨⟨a, b, c⟩, -⟩)
        · exact absurd h'.1 hH
        · exact ⟨a, b, hagree h a b hH ▸ c⟩
      · rintro ⟨a, b, c⟩
        exact Or.inr ⟨⟨a, b, (hagree h a b hH).symm ▸ c⟩, hH⟩
  have hB : IsWordOf B n (L.flatMap Prod.snd) :=
    ⟨hmem, h1.imp_of_mem fun ha hb hab => (keyLT_iff_keyAt ((hmem _).1 ha).2.2 ((hmem _).1 hb).2.2).2 hab⟩
  have hleaf := leavesI_leaf (A := A) (B := B) (H := H) wA ins
  refine ⟨⟨leavesI_length _ _, leavesI_old _ _⟩, hB, hleaf, ?_, fun M hM => ?_⟩
  · have card : ∀ l : List ℕ, l.Nodup → (∀ h ∈ l, h ∈ H) → l.length ≤ H.card := fun l hl hs => by
      rw [← List.toFinset_card_of_nodup hl]
      exact Finset.card_le_card fun h hh => hs h (List.mem_toFinset.1 hh)
    have c1 := card (wA.filter fun c => decide (c ∈ H)) (hA.isWord.nodup.sublist List.filter_sublist) fun h hh => by simpa using (List.mem_filter.1 hh).2
    have c2 := card ins (hins.sorted.imp fun hab e => absurd hab (by rw [e]; exact lt_irrefl _)) fun h hh => ((hins.mem h).1 hh).1
    have := leavesI_cnt (A := A) (B := B) (H := H) wA ins
    change ((leavesI A B H wA ins).map leafCnt).sum ≤ _
    omega
  · have sub : ∀ f : List ℕ × List ℕ → List ℕ, (M.flatMap f).Sublist (L.flatMap f) := fun f => by
      obtain ⟨s, t, e⟩ := hM
      rw [← e, List.flatMap_append, List.flatMap_append]
      exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
    obtain ⟨s1, s2, s3⟩ := stay_spec M fun l hl => by
      rcases hleaf l (hM.subset hl) with e | ⟨c, e, e' | e'⟩
      exacts [Or.inl e, Or.inr ⟨c, e, Or.inl e'⟩, Or.inr ⟨c, e, Or.inr e'.1⟩]
    have w1 : IsWord (M.flatMap Prod.fst) := hA.isWord.sublist (by have := sub Prod.fst; rwa [show L.flatMap Prod.fst = wA from leavesI_old _ _] at this)
    have w2 : IsWord (M.flatMap Prod.snd) := hB.isWord.sublist (sub Prod.snd)
    have e1 := Edits.to_sublist s1 [] w1
    have e2 := Edits.of_sublist s2 [] w2
    exact ⟨_, _, _, s1, s2, e1, rfl, e2, rfl, s3, s3 ▸ e1.trans e2⟩

/-- An example: the array of the text, `A = (5, 2, 5, empty, 3)`, with the word `2 5 3 1`. The positions `2, 3, 4` are given; position `2` becomes `5`,
position `3` stays `5`, position `4` becomes `4`. The height `3` leaves its leaf and enters the gap before it; the present word is `5 4 3 2 1`. -/
example : (leavesI (fun h => ([none, some 5, some 2, some 5, none, some 3] : List (Option ℤ)).getD h none)
      (fun h => ([none, some 5, some 5, some 5, some 4, some 3] : List (Option ℤ)).getD h none) {2, 3, 4} [2, 5, 3, 1] [4, 3, 2]) =
    [([], []), ([2], []), ([], []), ([5], [5]), ([], [4, 3]), ([3], []), ([], [2]), ([1], [1]), ([], [])] := by decide

end RangeLIS.PaperText
