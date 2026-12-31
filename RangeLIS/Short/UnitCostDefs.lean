import RangeLIS.Short.UnitPay3

/-!
# Short proof, the costs of a group, part 1: names, sums over a tree, *Event*

**Paper:** `lem:units` (d), `lem:structure-time`: "an event concerns one unit of each depth".

`Fair F P`: what is known of a present unit: its births have the prices of the contracts, its names weigh at least one, and `F` gives the weights of the names of the group.  **`event_cost`**: the walk of *Event*, its names with their weights included, is paid by the growth of `money`, and saves `credit` for the end of the period.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock.Pay

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

variable {b u t τ D D' ω K Λ X e₀ : ℕ} {W : Truth} {G : Given} {A : Makers} {P : Part} {fin : Prop} {v : Ev} {F : ℕ → ℕ} {d e : ℤ} {T : Tree}

/-- **What is known of a present unit** at the save `τ`. -/
structure Fair (A : Makers) (ω K : ℕ) (F : ℕ → ℕ) (τ : ℕ) (P : Part) : Prop where
  cheap : Cheap A K P
  heavy : Heavy (upOf A P τ).view
  all : (upOf A P τ).view.all.cost ≤ ω * (1 + (upOf A P τ).view.all.val.length)
  named : ∀ i, F ((upOf A P τ).name i) = wt ((upOf A P τ).view.term i).val

/-- The weights of the names in a list. -/
def fsum (F : ℕ → ℕ) (l : List ℕ) : ℕ := (l.map F).sum

/-- To write down the names of a unit. -/
theorem names_toll (h : Fair A ω K F τ P) (js acc : List ℕ) : ((upOf A P τ).namesT js acc).cost + fsum F ((upOf A P τ).namesT js acc).val = toll (upOf A P τ).view js + fsum F acc := by
  have e1 : (js.map (upOf A P τ).name).map F = js.map fun j => wt ((upOf A P τ).view.term j).val := by
    rw [List.map_map]; exact List.map_congr_left fun j _ => h.named j
  rw [namesT_cost, namesT_val]
  unfold fsum toll
  rw [List.map_append, List.sum_append, List.map_reverse, List.sum_reverse, e1]; omega

def _root_.RangeLIS.Short.Clock.Tree.root : Tree → Part
  | .leaf P => P
  | .cross P _ _ => P

theorem root_mem : ∀ T : Tree, T.root ∈ T.parts
  | .leaf _ => List.mem_singleton_self _
  | .cross _ _ _ => List.mem_cons_self

theorem parts_lo {Q : Part} {lo hi : Tree} {p : Part → Prop} (h : ∀ P ∈ (Tree.cross Q lo hi).parts, p P) : p Q ∧ (∀ P ∈ lo.parts, p P) ∧ ∀ P ∈ hi.parts, p P :=
  ⟨h _ List.mem_cons_self, fun _ q => h _ (List.mem_cons_of_mem _ (List.mem_append_left _ q)), fun _ q => h _ (List.mem_cons_of_mem _ (List.mem_append_right _ q))⟩

theorem sum_le {f g : Part → ℕ} : ∀ {T : Tree}, (∀ P ∈ T.parts, f P ≤ g P) → T.sum f ≤ T.sum g
  | .leaf P, h => by rw [Tree.sum_leaf, Tree.sum_leaf]; exact h _ (List.mem_singleton_self _)
  | .cross P lo hi, h => by
    obtain ⟨h1, h2, h3⟩ := parts_lo h
    rw [Tree.sum_cross, Tree.sum_cross]; exact Nat.add_le_add h1 (Nat.add_le_add (sum_le h2) (sum_le h3))

theorem hear_up : (upOf A P τ).Hears v ↔ P.Hears v := by unfold UPart.Hears Part.Hears; rw [(upOf_same (A := A) (P := P) (τ := τ)).1]

/-- **The walk of *Event*.** -/
theorem event_cost (hW : W.Ok b) (hΛ : Sorts W Λ) (hX : Rates ω K Λ X e₀) (h1 : D < D') (h2 : D' ≤ W.es.length) (hv : G.I.dated W D D' = [(D', v)]) :
    ∀ {T : Tree} {d e : ℤ} (acc : List ℕ), T.Ok u W G τ D False d e → (∀ P ∈ (T.event (paper u) τ D' v).parts, Fair A ω K F τ P) →
    ((upT A τ T).eventT (paper u) τ D' v acc).cost + fsum F ((upT A τ T).eventT (paper u) τ D' v acc).val.2 + T.sum (money A X) + (T.event (paper u) τ D' v).sum (credit (2 * e₀) 2) ≤
      (T.event (paper u) τ D' v).sum (money A X) + T.sum (credit (2 * e₀) 2) + fsum F acc + if T.root.Hears v then 0 else 1 := by
  have sm := hX.small
  have unit : ∀ {P : Part}, Fit u W G τ D False P → P.Hears v → Fair A ω K F τ (P.event (paper u) τ D' v) → ((upOf A P τ).eventT (paper u) τ D' v).val.1 = upOf A (P.event (paper u) τ D' v) τ ∧
      ∀ acc, ((upOf A P τ).eventT (paper u) τ D' v).cost + ((upOf A (P.event (paper u) τ D' v) τ).namesT ((upOf A P τ).eventT (paper u) τ D' v).val.2 acc).cost +
        fsum F ((upOf A (P.event (paper u) τ D' v) τ).namesT ((upOf A P τ).eventT (paper u) τ D' v).val.2 acc).val + money A X P + credit (2 * e₀) 2 (P.event (paper u) τ D' v) + e₀ ≤
          money A X (P.event (paper u) τ D' v) + credit (2 * e₀) 2 P + fsum F acc := by
    intro P f q w
    have hv' : P.G.I.dated W D D' = [(D', v)] := by rw [f.dated, hv]; simp [q]
    refine ⟨event_val hW f h1 h2 hv', fun acc => ?_⟩
    have p := event_pay hW hΛ hX f h1 h2 hv' w.cheap w.heavy
    have n := names_toll w ((upOf A P τ).eventT (paper u) τ D' v).val.2 acc
    omega
  intro T
  induction T with
  | leaf P =>
    intro d e acc h H
    obtain ⟨r, f, -⟩ := h
    unfold Tree.event at H ⊢
    unfold upT UTree.eventT Tree.root
    by_cases q : P.Hears v
    · rw [ite_eq_left q] at H ⊢
      obtain ⟨n1, n2⟩ := unit f q (H _ (List.mem_singleton_self _))
      have n2 := n2 acc
      rw [cost_bind, val_bind, ite_eq_left (hear_up.2 q), ite_eq_left q, Tree.sum_leaf, Tree.sum_leaf, Tree.sum_leaf, Tree.sum_leaf]
      simp only [cost_bind, val_bind, cost_pure, val_pure, cost_tick, n1]
      omega
    · rw [ite_eq_right q, ite_eq_right q, cost_bind, val_bind, ite_eq_right (fun w => q (hear_up.1 w))]
      simp only [cost_pure, val_pure, cost_tick]
      omega
  | cross P lo hi ih ih' =>
    intro d e acc h H
    obtain ⟨r, f, x, y, a, a'⟩ := h
    unfold Tree.event at H ⊢
    unfold upT UTree.eventT Tree.root
    by_cases q : P.Hears v
    · rw [ite_eq_left q] at H ⊢
      obtain ⟨H1, H2, H3⟩ := parts_lo H
      obtain ⟨n1, n2⟩ := unit f q H1
      have n2 := n2 acc
      rw [cost_bind, val_bind, ite_eq_left (hear_up.2 q), ite_eq_left q]
      simp only [Tree.sum_cross, cost_bind, val_bind, cost_pure, val_pure, cost_tick, n1]
      have i1 := ih ((upOf A (P.event (paper u) τ D' v) τ).namesT ((upOf A P τ).eventT (paper u) τ D' v).val.2 acc).val a H2
      have i2 := ih' ((upT A τ lo).eventT (paper u) τ D' v ((upOf A (P.event (paper u) τ D' v) τ).namesT ((upOf A P τ).eventT (paper u) τ D' v).val.2 acc).val).val.2 a' H3
      have o : ∀ T : Tree, (if T.root.Hears v then 0 else 1) ≤ 1 := fun T => by split_ifs <;> omega
      have o1 := o lo; have o2 := o hi
      omega
    · rw [ite_eq_right q, ite_eq_right q, cost_bind, val_bind, ite_eq_right (fun w => q (hear_up.1 w))]
      simp only [cost_pure, val_pure, cost_tick]
      omega

end RangeLIS.Short.Clock.Pay
