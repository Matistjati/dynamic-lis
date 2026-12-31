import RangeLIS.Short.LeafGap

/-!
# Leaf units, part 10: the two loops

**Paper (short proof):** `lem:prices` ("an event changes only the terms that see its height"), *Save*, line 3.

**`gaps_loop`**: the event is pushed to all terms of a list, and they are marked; **`closes_loop`**: `finish` for the marked terms.  Both for any property `Q` of the new changes.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf

open RangeLIS.Steps WaveLIS
open RangeLIS.Curve.Little (Kit Site Cell)
open RangeLIS.BelowHalf.Store (Table tableGood)

variable {σs σl : Type} {K : Kit σs σl} {q : Site}

/-- The marks are the terms with a stored change. -/
def Marked (F : ℤ → Option Gap) (M : List ℕ) : Prop := M.Nodup ∧ ∀ j : ℕ, j ∈ M ↔ F j ≠ none

theorem gaps_loop {N C : ℕ} {up : Bool} {z : Point} {old new : Table (Cell σs σl)} {Q : Curve.Little.Item → Gap → Prop} : ∀ (es : List Curve.Little.Item) (T : Table Gap) (F : ℤ → Option Gap) (M : List ℕ), Table.Is 0 N T F → Curve.Little.Listed N es → Marked F M →
    (∀ e ∈ es, let r := gapT K q up z old new e.id (F e.id); Q e r.val ∧ r.cost ≤ C) → let r := gapsT K q up z old new es (T, M)
    ∃ F', Table.Is 0 N r.val.1 F' ∧ Marked F' r.val.2 ∧ (∀ e ∈ es, ∃ g, F' e.id = some g ∧ Q e g) ∧ (∀ i, (∀ e ∈ es, (e.id : ℤ) ≠ i) → F' i = F i) ∧ r.cost ≤ es.length * (C + 2 * tableGood.1.unit N 0 + 1) + 1
  | [], T, F, M, hT, _, hM, _ => ⟨F, hT, hM, fun e he => absurd he List.not_mem_nil, fun i _ => rfl, by simp [gapsT]⟩
  | e :: es, T, F, M, hT, hl, hM, hq => by
    obtain ⟨l1, l2⟩ := hl.tail
    have i1 : (e.id : ℤ) ≤ N := by exact_mod_cast hl.small e List.mem_cons_self
    obtain ⟨x1, x2⟩ := hq e List.mem_cons_self
    obtain ⟨⟨g1, g2⟩, p⟩ := (tableGood.2 Gap N 0 N (Int.natCast_nonneg _) (by omega)).2 T F hT e.id (Int.natCast_nonneg _) i1
    obtain ⟨p1, p2⟩ := p (gapT K q up z old new e.id (F e.id)).val
    have hM' : Marked (fun j => if j = (e.id : ℤ) then some (gapT K q up z old new e.id (F e.id)).val else F j) (if (F e.id).isNone then e.id :: M else M) := by
      cases hF : F e.id with
      | none =>
        refine ⟨List.nodup_cons.2 ⟨fun h => (hM.2 _).1 h hF, hM.1⟩, fun j => ?_⟩
        change (j ∈ e.id :: M) ↔ (if (j : ℤ) = e.id then some _ else F j) ≠ none
        rw [List.mem_cons, hM.2 j]
        by_cases c : j = e.id
        · subst c; simp
        · have : (j : ℤ) ≠ e.id := by exact_mod_cast c
          simp [c, this]
      | some g =>
        refine ⟨hM.1, fun j => ?_⟩
        change j ∈ M ↔ (if (j : ℤ) = e.id then some _ else F j) ≠ none
        rw [hM.2 j]
        by_cases c : j = e.id
        · subst c; simp [hF]
        · have : (j : ℤ) ≠ e.id := by exact_mod_cast c
          simp [this]
    obtain ⟨F', f1, f2, f3, f4, f5⟩ := gaps_loop es _ _ _ p1 l1 hM' fun y hy => by
      have := hq y (List.mem_cons_of_mem _ hy)
      rwa [if_neg (l2 y hy)]
    simp only [gapsT, val_bind, cost_bind, cost_tick, g1]
    refine ⟨F', f1, f2, fun y hy => ?_, fun i hi => ?_, ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨_, by rw [f4 _ l2]; exact if_pos rfl, x1⟩
      · exact f3 y hy
    · rw [f4 i fun y hy => hi y (List.mem_cons_of_mem _ hy)]; exact if_neg fun c => hi e List.mem_cons_self c.symm
    · rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

theorem closes_loop {N : ℕ} {C : ℕ → ℕ} {cells : Table (Cell σs σl)} {Q : ℕ → Gap → Prop} : ∀ (js : List ℕ) (T : Table Gap) (F : ℤ → Option Gap), Table.Is 0 N T F → js.Nodup → (∀ j ∈ js, j ≤ N) →
    (∀ j ∈ js, ∃ g, F j = some g ∧ let r := closeT cells j g; Q j r.val ∧ r.cost ≤ C j) → let r := closesT cells js T
    ∃ F', Table.Is 0 N r.val F' ∧ (∀ j ∈ js, ∃ g, F' j = some g ∧ Q j g) ∧ (∀ i, (∀ j ∈ js, (j : ℤ) ≠ i) → F' i = F i) ∧ r.cost ≤ (js.map fun j => C j + 2 * tableGood.1.unit N 0 + 1).sum + 1
  | [], T, F, hT, _, _, _ => ⟨F, hT, fun e he => absurd he List.not_mem_nil, fun i _ => rfl, by simp [closesT]⟩
  | j :: js, T, F, hT, hn, hl, hq => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hn
    have l2 : ∀ y ∈ js, (y : ℤ) ≠ j := fun y hy c => n1 ((by exact_mod_cast c : y = j) ▸ hy)
    have i1 : (j : ℤ) ≤ N := by exact_mod_cast hl j List.mem_cons_self
    obtain ⟨g, x0, x1, x2⟩ := hq j List.mem_cons_self
    obtain ⟨⟨g1, g2⟩, p⟩ := (tableGood.2 Gap N 0 N (Int.natCast_nonneg _) (by omega)).2 T F hT j (Int.natCast_nonneg _) i1
    obtain ⟨p1, p2⟩ := p (closeT cells j g).val
    obtain ⟨F', f1, f3, f4, f5⟩ := closes_loop js _ _ p1 n2 (fun y hy => hl y (List.mem_cons_of_mem _ hy)) fun y hy => by
      obtain ⟨g', y1, y2⟩ := hq y (List.mem_cons_of_mem _ hy)
      exact ⟨g', by rw [if_neg (l2 y hy)]; exact y1, y2⟩
    rw [x0] at g1
    simp only [closesT, val_bind, cost_bind, cost_tick, g1]
    refine ⟨F', f1, fun y hy => ?_, fun i hi => ?_, ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨_, by rw [f4 _ l2]; exact if_pos rfl, x1⟩
      · exact f3 y hy
    · rw [f4 i fun y hy => hi y (List.mem_cons_of_mem _ hy)]; exact if_neg fun c => hi j List.mem_cons_self c.symm
    · rw [List.map_cons, List.sum_cons]
      omega

end RangeLIS.Short.Leaf
