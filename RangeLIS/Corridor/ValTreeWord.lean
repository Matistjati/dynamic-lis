module

public import RangeLIS.Corridor.AlgSpec

/-!
# The present word, leaf by leaf

`newW o ls cs`: the leaves number `o, o + 1, …` have the snapshot words `ls`; a leaf with edits in `cs` holds the heights that come,
in the order of `cs`, the others keep their word. `Fit o ls cs`: a leaf with an old point only loses. Both split along an append of leaves
(`newW_append`, `fit_append`) and see only the edits of their own leaves (`newW_congr`).
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V7

open Steps

/-! ### Passes -/

theorem val_flipS (n : ℕ) : ∀ w acc : Word, (flipS n w acc).val = flip n w ++ acc
  | [], _ => rfl
  | h :: w, acc => by simp [flipS, val_flipS n w, flip]

/-- The heights that come. -/
def come (cs : List Chg) : Word := cs.filterMap Chg.ins

theorem val_comeS : ∀ cs : List Chg, (comeS cs).val = come cs
  | [] => rfl
  | c :: cs => by
    simp only [comeS, val_bind, val_pure, val_comeS cs, come, List.filterMap_cons]
    cases c.ins <;> rfl

theorem come_length_le (cs : List Chg) : (come cs).length ≤ cs.length := List.length_filterMap_le _ _

theorem come_eq_nil {cs : List Chg} (h : ∀ c ∈ cs, c.ins = none) : come cs = [] := by
  simpa [come, List.filterMap_eq_nil_iff] using h

/-- By leaf. -/
abbrev LeafLe (a b : Chg) : Prop := a.leaf ≤ b.leaf

theorem val_cutChgs (e : ℕ) : ∀ cs : List Chg, cs.Pairwise LeafLe →
    (cutChgs e cs).val = (cs.filter fun c => decide (c.leaf < e), cs.filter fun c => decide (e ≤ c.leaf))
  | [], _ => rfl
  | c :: cs, h => by
    rw [List.pairwise_cons] at h
    by_cases hc : c.leaf < e
    · simp [cutChgs, hc, val_cutChgs e cs h.2]
    · have h1 : ∀ c' ∈ cs, e ≤ c'.leaf := fun c' hc' => by have := h.1 c' hc'; simp only [LeafLe] at this; omega
      have e1 : cs.filter (fun c => decide (c.leaf < e)) = [] :=
        List.filter_eq_nil_iff.2 fun c' hc' => by have := h1 c' hc'; simpa using this
      have e2 : cs.filter (fun c => decide (e ≤ c.leaf)) = cs := List.filter_eq_self.2 fun c' hc' => by simpa using h1 c' hc'
      simp only [cutChgs, val_bind, ite_eq_right hc, val_pure, List.filter_cons, decide_eq_true_eq, e1, e2,
        ite_eq_left (not_lt.1 hc)]

/-! ### The present word -/

/-- The edits of the leaf `e`. -/
def atLeaf (cs : List Chg) (e : ℕ) : List Chg := cs.filter fun c => decide (c.leaf = e)

theorem mem_atLeaf {cs : List Chg} {e : ℕ} {c : Chg} : c ∈ atLeaf cs e ↔ c ∈ cs ∧ c.leaf = e := by simp [atLeaf]

/-- The present word of a leaf with the snapshot word `w`. -/
def leafNow (w : Word) (cs : List Chg) : Word := if cs.isEmpty then w else come cs

def newW : ℕ → List Word → List Chg → Word
  | _, [], _ => []
  | o, w :: ls, cs => leafNow w (atLeaf cs o) ++ newW (o + 1) ls cs

def Fit : ℕ → List Word → List Chg → Prop
  | _, [], _ => True
  | o, w :: ls, cs => (w = [] ∨ ∀ c ∈ cs, c.leaf = o → c.ins = none) ∧ Fit (o + 1) ls cs

theorem newW_append (cs : List Chg) (l' : List Word) : ∀ (l : List Word) (o : ℕ),
    newW o (l ++ l') cs = newW o l cs ++ newW (o + l.length) l' cs
  | [], _ => rfl
  | w :: l, o => by
    rw [List.cons_append, newW, newW, newW_append cs l' l (o + 1), List.append_assoc, List.length_cons,
      show o + 1 + l.length = o + (l.length + 1) by omega]

theorem newW_congr {cs cs' : List Chg} : ∀ (l : List Word) (o : ℕ),
    (∀ e, o ≤ e → e < o + l.length → atLeaf cs e = atLeaf cs' e) → newW o l cs = newW o l cs'
  | [], _, _ => rfl
  | w :: l, o, h => by
    rw [List.length_cons] at h
    rw [newW, newW, h o le_rfl (by omega), newW_congr l (o + 1) fun e h1 h2 => h e (by omega) (by omega)]

theorem newW_nil : ∀ (l : List Word) (o : ℕ), newW o l [] = l.flatten
  | [], _ => rfl
  | w :: l, o => by rw [newW, newW_nil l]; rfl

theorem fit_append (cs : List Chg) (l' : List Word) : ∀ (l : List Word) (o : ℕ),
    Fit o (l ++ l') cs ↔ Fit o l cs ∧ Fit (o + l.length) l' cs
  | [], _ => by simp [Fit]
  | w :: l, o => by
    rw [List.cons_append, Fit, Fit, fit_append cs l' l (o + 1), List.length_cons, and_assoc,
      show o + 1 + l.length = o + (l.length + 1) by omega]

theorem Fit.sub {cs cs' : List Chg} (hs : ∀ c ∈ cs', c ∈ cs) : ∀ {l : List Word} {o : ℕ}, Fit o l cs → Fit o l cs'
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨h.1.imp id fun h1 c hc => h1 c (hs c hc), Fit.sub hs h.2⟩

theorem fit_nil : ∀ (l : List Word) (o : ℕ), Fit o l []
  | [], _ => trivial
  | _ :: l, o => ⟨Or.inr fun _ h => absurd h List.not_mem_nil, fit_nil l (o + 1)⟩

/-! ### Cutting the edits at a leaf -/

/-- The edits before the leaf `m`, and the others. -/
abbrev before (m : ℕ) (cs : List Chg) : List Chg := cs.filter fun c => decide (c.leaf < m)
abbrev behind (m : ℕ) (cs : List Chg) : List Chg := cs.filter fun c => decide (m ≤ c.leaf)

theorem atLeaf_before {m e : ℕ} (h : e < m) (cs : List Chg) : atLeaf (before m cs) e = atLeaf cs e := by
  rw [atLeaf, atLeaf, before, List.filter_filter]
  refine List.filter_congr fun c _ => ?_
  rw [← Bool.decide_and, decide_eq_decide]
  omega

theorem atLeaf_behind {m e : ℕ} (h : m ≤ e) (cs : List Chg) : atLeaf (behind m cs) e = atLeaf cs e := by
  rw [atLeaf, atLeaf, behind, List.filter_filter]
  refine List.filter_congr fun c _ => ?_
  rw [← Bool.decide_and, decide_eq_decide]
  omega

theorem length_before_behind (m : ℕ) (cs : List Chg) : (before m cs).length + (behind m cs).length = cs.length := by
  rw [List.length_eq_length_filter_add (l := cs) fun c => decide (c.leaf < m)]
  congr 2
  exact List.filter_congr fun c _ => by rw [← decide_not, decide_eq_decide]; omega

/-- The present word of the leaves of a child and of the leaves behind it. -/
theorem newW_cut (o : ℕ) (l l' : List Word) (cs : List Chg) :
    newW o (l ++ l') cs = newW o l (before (o + l.length) cs) ++ newW (o + l.length) l' (behind (o + l.length) cs) := by
  rw [newW_append]
  congr 1
  · exact newW_congr l o fun e _ h => (atLeaf_before h cs).symm
  · exact newW_congr l' _ fun e h _ => (atLeaf_behind h cs).symm

/-! ### Differences of two words -/

theorem diff_append {d d' : ℕ} {u u' w w' : Word} (h : Diff d u u') (h' : Diff d' w w') : Diff (d + d') (u ++ w) (u' ++ w') := by
  obtain ⟨m, h1, h2, h3⟩ := h
  obtain ⟨m', h1', h2', h3'⟩ := h'
  refine ⟨m ++ m', h1.append h1', h2.append h2', ?_⟩
  have := h1.length_le; have := h2.length_le; have := h1'.length_le; have := h2'.length_le
  simp only [List.length_append]
  omega

theorem diff_refl (w : Word) : Diff 0 w w := ⟨w, List.Sublist.refl w, List.Sublist.refl w, by omega⟩

theorem diff_eq {w w' : Word} (h : Diff 0 w w') : w = w' := by
  obtain ⟨m, h1, h2, h3⟩ := h
  have := h1.length_le
  have := h2.length_le
  exact (h1.eq_of_length (by omega)).symm.trans (h2.eq_of_length (by omega))

theorem grid_sublist {n : ℕ} {u w : Word} (h : OnGrid n w) (hu : u.Sublist w) : OnGrid n u :=
  ⟨h.1.sublist hu, fun a ha => h.2 a (hu.subset ha)⟩

end RangeLIS.Corridor.Alg.V7
