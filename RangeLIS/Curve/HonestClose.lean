import RangeLIS.Curve.HonestBirth

/-!
# D6: all closings of one date

**Paper:** `lem:setup`.

`closes_loop`: each closing is paid by the account `ended` of its generation, the births after it by their own accounts; 3 steps are left for each new generation (its first searches), and 5 steps, with 2 for each term of a crossing, are missing for each closing.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp.Honest

open Steps
open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {A A' : Maker}

theorem Grow.get {D : ℕ} {s s' : GroupSt T A A'} {N : List Base} (h : Grow D s s' N) {i : ℕ} {k : Base × Option T.name.St} (hk : (Honest.keys s)[i]? = some k) : (Honest.keys s')[i]? = some k := by
  rw [h.keys, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hk).1]; exact hk

theorem closes_loop (D : ℕ) : ∀ (L : List (Gen × List Plan)) (s : GroupSt T A A') (h : Hist), All s h → (∀ x ∈ L, Open s h x.1) → (L.map fun x => x.1.name).Nodup → let r := closesT D L s
    ∃ h' : Hist, All r.val.2 h' ∧ (∃ N : List Base, Grow D s r.val.2 N ∧ r.val.1 = N.map Base.g) ∧ (∀ i, h' i = if i ∈ L.map (fun x => x.1.name) then ((h i).1, some D) else h i) ∧
      pot s h + r.cost + 3 * r.val.1.length ≤ pot r.val.2 h' + 2 * (L.map fun x => loopOf x.1).sum + 5 * L.length + 1
  | [], s, h, ha, _, _ => ⟨h, ha, ⟨[], .refl D s, rfl⟩, fun i => by simp, by simp [closesT]⟩
  | y :: L, s, h, ha, ho, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨x, x1, x2, x3, x4⟩ := (ho y List.mem_cons_self).get ha
    obtain ⟨x', t1, t2, t3⟩ := genClose D x1 x3 x4
    rw [x2] at t1 t2 t3
    rw [x2] at x1
    obtain ⟨⟨a1, a2⟩, a3⟩ := ha.turn (p := ((h y.1.name).1, some D)) x1 t1 t2
    have op := (ho y List.mem_cons_self).2
    have c := a3 (genCloseT D y.1 s).cost (2 * loopOf y.1 + 2) (by unfold pay loopOf; rw [op]; simp only; omega)
    obtain ⟨d1, ⟨N, d2, d3⟩, d4⟩ := born_loop D y.2 _ _ a1
    obtain ⟨h', b1, ⟨N', b2, b3⟩, b4, b5⟩ := closes_loop D L _ _ d1 (fun z hz => by
      have ne : z.1.name ≠ y.1.name := fun e => hn.1 (e ▸ List.mem_map_of_mem (f := fun x : Gen × List Plan => x.1.name) hz)
      obtain ⟨⟨k, h1, h2⟩, h3⟩ := ho z (List.mem_cons_of_mem _ hz)
      exact ⟨⟨k, d2.get (a2.keys ▸ h1), h2⟩, by rw [Function.update_of_ne ne]; exact h3⟩) hn.2
    refine ⟨h', b1, ⟨N ++ N', a2.grow (d2.trans b2), ?_⟩, fun i => ?_, ?_⟩
    · show (bornT D y.2 (genCloseT D y.1 s).val).val.1 ++ (closesT D L (bornT D y.2 (genCloseT D y.1 s).val).val.2).val.1 = _
      rw [d3, b3, List.map_append]
    · rw [b4 i, List.map_cons]
      by_cases hi : i = y.1.name
      · subst hi
        rw [if_neg hn.1, if_pos List.mem_cons_self, Function.update_self]
      · rw [Function.update_of_ne hi]
        simp only [List.mem_cons, hi, false_or]
    · show pot s h + (1 + ((genCloseT D y.1 s).cost + ((bornT D y.2 (genCloseT D y.1 s).val).cost + ((closesT D L (bornT D y.2 (genCloseT D y.1 s).val).val.2).cost + (((bornT D y.2 (genCloseT D y.1 s).val).val.1.length + 1) + 0))))) +
          3 * ((bornT D y.2 (genCloseT D y.1 s).val).val.1 ++ (closesT D L (bornT D y.2 (genCloseT D y.1 s).val).val.2).val.1).length ≤ pot (closesT D L (bornT D y.2 (genCloseT D y.1 s).val).val.2).val.2 h' + _ + _ + _
      rw [List.length_append, List.length_cons, List.map_cons, List.sum_cons]
      omega

end RangeLIS.Curve.Ind.Comp.Honest
