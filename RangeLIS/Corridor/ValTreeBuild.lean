module

public import RangeLIS.Corridor.ValTreePut

/-!
# The snapshot tree is a snapshot block

`PreOK`: a block before its selectors are made. `sealKids`, `nodePre`, `level` keep it, whatever the fan-out `K ≥ 1` and the height,
and they keep the list of the words of the leaves.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V7

open Steps

variable {C α : Type}

structure PreOK (n : ℕ) (ls : C → List Word) (ok : C → Prop) (b : Pre C) : Prop where
  word : b.word = (ls b.body).flatten
  cnt : b.cnt = (ls b.body).length
  ker : b.ker = (kerBuild b.word).val
  kerR : b.kerR = (kerBuild (flip n b.word)).val
  body : ok b.body

/-- Selectors, from the word before and the word behind. -/
theorem PreOK.shell {n : ℕ} {ls : C → List Word} {ok : C → Prop} {b : Pre C} (h : PreOK n ls ok b) {pre post : Word}
    (hg : OnGrid n (pre ++ b.word ++ post)) {s s' : Split} (hs : s = (splitBuild b.word post).val)
    (hs' : s' = (splitBuild (flip n b.word) (flip n pre)).val) :
    Shell n ls ⟨b.cnt, 0, b.ker, b.kerR, s, s', b.body⟩ pre post where
  cnt := h.cnt
  d := rfl
  ker rev := by
    cases rev
    · exact h.ker.trans (by rw [h.word]; rfl)
    · exact h.kerR.trans (by rw [h.word]; rfl)
  sel rev := by
    cases rev
    · exact hs.trans (by rw [h.word]; rfl)
    · exact hs'.trans (by rw [h.word]; rfl)
  grid := by rw [h.word] at hg; exact hg

/-- The words of the leaves below some blocks. -/
abbrev pw (ls : C → List Word) (bs : List (Pre C)) : List Word := bs.flatMap fun b => ls b.body

theorem flatten_pw {n : ℕ} {ls : C → List Word} {ok : C → Prop} : ∀ bs : List (Pre C), (∀ b ∈ bs, PreOK n ls ok b) →
    (pw ls bs).flatten = bs.flatMap Pre.word
  | [], _ => rfl
  | b :: bs, h => by
    rw [pw, List.flatMap_cons, List.flatMap_cons, List.flatten_append, flatten_pw bs fun b hb => h b (List.mem_cons_of_mem _ hb),
      (h b List.mem_cons_self).word]

theorem sealKids_spec {n : ℕ} {ls : C → List Word} {ok : C → Prop} : ∀ (bs : List (Pre C)) (p : Word), (∀ b ∈ bs, PreOK n ls ok b) →
    OnGrid n (p ++ bs.flatMap Pre.word) →
    Sib n ls ok (sealKids n bs p).val.list p ∧ (sealKids n bs p).val.word = bs.flatMap Pre.word ∧
      (sealKids n bs p).val.cnt = (pw ls bs).length ∧
      ((sealKids n bs p).val.list.flatMap fun b => ls b.body) = pw ls bs ∧ (sealKids n bs p).val.list.length = bs.length
  | [], p, _, _ => ⟨trivial, rfl, rfl, rfl, rfl⟩
  | b :: bs, p, h, hg => by
    have hb := h b List.mem_cons_self
    have hbs : ∀ b ∈ bs, PreOK n ls ok b := fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [List.flatMap_cons, ← List.append_assoc] at hg
    obtain ⟨h1, h2, h3, h4, h5⟩ := sealKids_spec bs (p ++ b.word) hbs hg
    have e : (sealKids n (b :: bs) p).val = ⟨⟨b.cnt, 0, b.ker, b.kerR, (splitBuild b.word (sealKids n bs (p ++ b.word)).val.word).val,
        (splitBuild (flip n b.word) (flip n p)).val, b.body⟩ :: (sealKids n bs (p ++ b.word)).val.list,
        b.word ++ (sealKids n bs (p ++ b.word)).val.word, b.cnt + (sealKids n bs (p ++ b.word)).val.cnt⟩ := by
      simp only [sealKids, val_bind, val_pure, val_appendL, val_flipS, List.append_nil]
    rw [e]
    have h6 : (sealKids n bs (p ++ b.word)).val.list.flatMap (wd ls) = bs.flatMap Pre.word := by
      rw [← flatten_flatMap, h4, flatten_pw bs hbs]
    refine ⟨⟨⟨?_, hb.body⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [h6, h2]
      exact hb.shell hg rfl rfl
    · have : wd ls ⟨b.cnt, 0, b.ker, b.kerR, (splitBuild b.word (sealKids n bs (p ++ b.word)).val.word).val,
        (splitBuild (flip n b.word) (flip n p)).val, b.body⟩ = b.word := hb.word.symm
      rw [this]; exact h1
    · simp only [h2, List.flatMap_cons]
    · simp only [h3, hb.cnt, List.flatMap_cons, List.length_append]
    · simp only [h4, List.flatMap_cons]
    · simp only [h5, List.length_cons]

/-- The block above the given ones. -/
def above (n j : ℕ) (bs : List (Pre (Body j))) : Pre (Body (j + 1)) := (nodePre n bs).val

theorem above_spec {n j : ℕ} {bs : List (Pre (Body j))} (h : ∀ b ∈ bs, PreOK n (leafB j) (BodyOK n j) b) (hne : bs ≠ [])
    (hg : OnGrid n (bs.flatMap Pre.word)) :
    PreOK n (leafB (j + 1)) (BodyOK n (j + 1)) (above n j bs) ∧ leafB (j + 1) (above n j bs).body = pw (leafB j) bs := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := sealKids_spec bs [] h hg
  have e : above n j bs = ⟨(sealKids n bs []).val.word, (sealKids n bs []).val.cnt, (kerBuild (sealKids n bs []).val.word).val,
      (kerBuild (flip n (sealKids n bs []).val.word)).val, (sealKids n bs []).val.list⟩ := by
    simp only [above, nodePre, val_bind, val_pure, val_flipS, List.append_nil]
    rfl
  have e4 : leafB (j + 1) (above n j bs).body = pw (leafB j) bs := by rw [e]; exact h4
  refine ⟨⟨?_, ?_, by rw [e], by rw [e], ?_⟩, e4⟩
  · rw [e4, flatten_pw bs h, e]; exact h2
  · rw [e4, e]; exact h3
  · rw [e]
    refine ⟨fun h0 => hne (List.eq_nil_of_length_eq_zero ?_), h1⟩
    rw [← h5]
    exact congrArg List.length h0

theorem chunks_spec {K : ℕ} (hK : 1 ≤ K) : ∀ (fuel : ℕ) (l : List α), l.length ≤ fuel →
    (chunks K fuel l).val.flatten = l ∧ ∀ c ∈ (chunks K fuel l).val, c ≠ []
  | 0, l, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨rfl, fun c hc => absurd hc List.not_mem_nil⟩
  | fuel + 1, [], _ => ⟨rfl, fun c hc => absurd hc List.not_mem_nil⟩
  | fuel + 1, x :: l, h => by
    obtain ⟨h1, h2⟩ := chunks_spec hK fuel ((x :: l).drop K) (by rw [List.length_drop]; omega)
    have e : (chunks K (fuel + 1) (x :: l)).val = (x :: l).take K :: (chunks K fuel ((x :: l).drop K)).val := by
      simp [chunks]
    rw [e]
    refine ⟨by rw [List.flatten_cons, h1, List.take_append_drop], fun c hc => ?_⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · intro h0
      rcases List.take_eq_nil_iff.1 h0 with h0 | h0
      · omega
      · exact absurd h0 (List.cons_ne_nil _ _)
    · exact h2 c hc

theorem level_spec {n K : ℕ} (hK : 1 ≤ K) {l : List (Pre (Body 0))} (h : ∀ b ∈ l, PreOK n (leafB 0) (BodyOK n 0) b)
    (hg : OnGrid n (l.flatMap Pre.word)) (hne : l ≠ []) : ∀ j : ℕ,
    (∀ b ∈ (level n K j l).val, PreOK n (leafB j) (BodyOK n j) b) ∧ pw (leafB j) (level n K j l).val = pw (leafB 0) l ∧
      (level n K j l).val ≠ [] := by
  intro j
  induction j with
  | zero => exact ⟨h, rfl, hne⟩
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨c1, c2⟩ := chunks_spec hK (level n K j l).val.length (level n K j l).val le_rfl
    have hg' : OnGrid n ((level n K j l).val.flatMap Pre.word) := by
      rw [← flatten_pw _ h1, h2, flatten_pw _ h]; exact hg
    have e : (level n K (j + 1) l).val =
        (chunks K (level n K j l).val.length (level n K j l).val).val.map (above n j) := by
      simp only [level, val_bind, val_lenL]
      exact val_traverseL _ _
    have key : ∀ c ∈ (chunks K (level n K j l).val.length (level n K j l).val).val,
        PreOK n (leafB (j + 1)) (BodyOK n (j + 1)) (above n j c) ∧ leafB (j + 1) (above n j c).body = pw (leafB j) c := fun c hc => by
      have hs : c.Sublist (level n K j l).val := by
        have := List.sublist_flatten_of_mem hc
        rwa [c1] at this
      exact above_spec (fun b hb => h1 b (hs.subset hb)) (c2 c hc) (grid_sublist hg' (hs.flatMap _))
    refine ⟨fun b hb => ?_, ?_, ?_⟩
    · rw [e] at hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      exact (key c hc).1
    · rw [← h2, e]
      have hc : ∀ cs : List (List (Pre (Body j))), (∀ c ∈ cs, leafB (j + 1) (above n j c).body = pw (leafB j) c) →
          pw (leafB (j + 1)) (cs.map (above n j)) = pw (leafB j) cs.flatten := fun cs hcs => by
        induction cs with
        | nil => rfl
        | cons c cs ih =>
          have h4 := ih fun c hc => hcs c (List.mem_cons_of_mem _ hc)
          have h5 := hcs c List.mem_cons_self
          simp only [pw] at h4 h5 ⊢
          rw [List.map_cons, List.flatMap_cons, h4, h5, List.flatten_cons, List.flatMap_append]
      rw [hc _ fun c hc => (key c hc).2, c1]
    · rw [e]
      intro h0
      rw [List.map_eq_nil_iff.1 h0] at c1
      exact h3 c1.symm

end RangeLIS.Corridor.Alg.V7
