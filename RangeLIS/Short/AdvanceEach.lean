import RangeLIS.Short.AdvanceMove

/-!
# Short proof: a list of terms is changed in the store

`each_spec`: the program `eachT` changes the records of the terms `js` one after the other; the other terms, and everything under other keys, stay.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps

/-- The record of the term with the rectangle `t` in the group `f` is `r`. -/
def ASt.Has (s : ASt) (T : Dic TRec) (f : ℕ) (t : Pass.Term) (r : TRec) : Prop := (T.getT (3 * s.d) (s.termKey f t)).val = some r

/-- The keys of the terms of a view are different, and small enough. -/
structure ASt.Keys (s : ASt) (G : GView) (f : ℕ) : Prop where
  small : ∀ j τ, (G.term j).val = some τ → s.termKey f τ.box < 2 ^ (3 * s.d)
  inj : ∀ j j' τ τ', (G.term j).val = some τ → (G.term j').val = some τ' → s.termKey f τ.box = s.termKey f τ'.box → j = j'

/-- The cost of the change of the term `j`. -/
def costOf (G : GView) (c : TermView → ℕ) (j : ℕ) : ℕ := match (G.term j).val with
  | some τ => c τ
  | none => 0

theorem each_spec {s : ASt} {G : GView} {f ω : ℕ} (K : s.Keys G f) (hω : ∀ j, (G.term j).cost ≤ ω) {m : TermView → TRec → Steps TRec} {c : TermView → ℕ} {Q Q' : TermView → TRec → Prop} {Z : TRec → Prop} (hZ : ∀ τ r, Q' τ r → Z r) : ∀ (js : List ℕ) (T : Dic TRec), js.Nodup →
    (∀ j ∈ js, ∀ τ, (G.term j).val = some τ → ∀ r, Q τ r → Q' τ (m τ r).val ∧ (m τ r).cost ≤ c τ) →
    (∀ j τ, (G.term j).val = some τ → ∃ r, s.Has T f τ.box r ∧ if j ∈ js then Q τ r else Q' τ r) → T.All Z →
    let r := s.eachT G f m js T
    (∀ j τ, (G.term j).val = some τ → ∃ r', s.Has r.val f τ.box r' ∧ Q' τ r') ∧
      (∀ k < 2 ^ (3 * s.d), (∀ j ∈ js, ∀ τ, (G.term j).val = some τ → k ≠ s.termKey f τ.box) → (r.val.getT (3 * s.d) k).val = (T.getT (3 * s.d) k).val) ∧
      r.val.All Z ∧ r.cost ≤ (js.map (costOf G c)).sum + js.length * (ω + 6 * s.d + 3) + 1
  | [], T, _, _, h, z => ⟨fun j τ e => by obtain ⟨r, a, b⟩ := h j τ e; exact ⟨r, a, by simpa using b⟩, fun _ _ _ => rfl, z, by simp [ASt.eachT]⟩
  | j :: js, T, nd, hm, h, z => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    have hj := hω j
    have ec : (js.length + 1) * (ω + 6 * s.d + 3) = js.length * (ω + 6 * s.d + 3) + (ω + 6 * s.d + 3) := by ring
    simp only [ASt.eachT, val_bind, cost_bind, val_tick, cost_tick, List.map_cons, List.sum_cons, List.length_cons]
    cases o : (G.term j).val with
    | none =>
      have ih := each_spec K hω hZ js T n2 (fun j' a => hm j' (List.mem_cons_of_mem _ a)) (fun j' τ e => by
        obtain ⟨r, a, b⟩ := h j' τ e
        have ne : j' ≠ j := fun q => by rw [q, o] at e; cases e
        exact ⟨r, a, by simpa [ne] using b⟩) z
      dsimp only at ih ⊢
      obtain ⟨i1, i2, iz, i3⟩ := ih
      exact ⟨i1, fun k hk a => i2 k hk fun j' b => a j' (List.mem_cons_of_mem _ b), iz, by omega⟩
    | some τ =>
      obtain ⟨r, a, b⟩ := h j τ o
      rw [if_pos List.mem_cons_self] at b
      obtain ⟨m1, m2⟩ := hm j List.mem_cons_self τ o r b
      have kj := K.small j τ o
      have ih := each_spec K hω hZ js (T.putT (m τ r).val (3 * s.d) (s.termKey f τ.box)).val n2 (fun j' a => hm j' (List.mem_cons_of_mem _ a)) (fun j' τ' e => by
        by_cases q : j' = j
        · subst q
          obtain rfl : τ = τ' := by rw [o] at e; exact Option.some.inj e
          exact ⟨(m τ r).val, by unfold ASt.Has; rw [Dic.getT_putT _ _ _ _ _ kj kj, if_pos rfl], by rw [if_neg n1]; exact m1⟩
        · obtain ⟨r', a', b'⟩ := h j' τ' e
          refine ⟨r', ?_, by simpa [q] using b'⟩
          unfold ASt.Has
          rw [Dic.getT_putT _ _ _ _ _ kj (K.small j' τ' e), if_neg fun w => q (K.inj _ _ _ _ e o w)]; exact a') (Dic.All.put (hZ τ _ m1) _ _ _ z)
      have cg := Dic.getT_cost (3 * s.d) (s.termKey f τ.box) T
      have cp := Dic.putT_cost (m τ r).val (3 * s.d) (s.termKey f τ.box) T
      have co : costOf G c j = c τ := by unfold costOf; rw [o]
      have a' : (T.getT (3 * s.d) (s.termKey f τ.box)).val = some r := a
      simp only [val_bind, cost_bind, a']
      dsimp only at ih ⊢
      obtain ⟨i1, i2, iz, i3⟩ := ih
      refine ⟨i1, fun k hk q => ?_, iz, by omega⟩
      rw [i2 k hk fun j' b => q j' (List.mem_cons_of_mem _ b), Dic.getT_putT _ _ _ _ _ kj hk, if_neg (q j List.mem_cons_self τ o)]

end RangeLIS.Short
