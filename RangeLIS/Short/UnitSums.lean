import RangeLIS.Short.UnitState

/-!
# Short proof, units, part 19: numbers of terms, **lem:units (c)** with scores

**Paper:** `lem:units` (c): "there are `≲ 1 + (m+N)/S` units, terms and pivots".  **`units_sum`**: the sum of `1 + m_U/S` over the units of a height tree, where `m_U` counts the points that were ever in the heights of the unit.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open Steps
open RangeLIS.Curve.Ind (Place Truth)

variable {b u t τ D ω K : ℕ} {W : Truth} {G : Given} {A : Makers} {P : Part} {fin : Prop} {d e : ℤ} {T : Tree}

theorem units_sum (hW : W.Ok b) (hS : 1 ≤ G.N.S) : ∀ {T : Tree} {d e : ℤ} (ℓ : ℕ), T.Ok u W G τ D fin d e → e - d < 2 ^ ℓ →
    T.sum (fun P => 1 + told' W G.I D P.G.I.d P.G.I.e / G.N.S) ≤ 1 + 4 * (ℓ + 1) * (told' W G.I D d e / G.N.S)
  | .leaf P, d, e, ℓ, h, _ => by
    rw [Tree.sum_leaf, h.1.1, h.1.2]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _
  | .cross P lo hi, d, e, ℓ, ⟨r, f, x, y, a, a'⟩, hl => by
    have y1 := y.1
    cases ℓ with
    | zero => simp at hl; omega
    | succ m =>
    rw [pow_succ] at hl
    have i := units_sum hW hS m a (by omega)
    have i' := units_sum hW hS m a' (by omega)
    rw [Tree.sum_cross, r.1, r.2]
    have t1 := told_pop hW y.2
    have q : 1 ≤ told' W G.I D d e / G.N.S := (Nat.one_le_div_iff hS).2 (le_trans (Nat.le_self_pow (by omega) _) t1.le)
    have t3 := (Nat.add_div_le_add_div _ _ _).trans (Nat.div_le_div_right (c := G.N.S) (told_split (W := W) (G := G) (D := D) (d := d) (m := (d + e + 1) / 2 - 1) (m' := (d + e + 1) / 2) (e := e) (by omega) (by omega) (by omega)))
    have t4 := Nat.mul_le_mul_left (4 * (m + 1)) t3
    rw [Nat.mul_add] at t4
    have e1 : 4 * (m + 1 + 1) * (told' W G.I D d e / G.N.S) = 4 * (m + 1) * (told' W G.I D d e / G.N.S) + 4 * (told' W G.I D d e / G.N.S) := by ring
    rw [e1]; omega

/-- The points that the programs of a unit know. -/
theorem work_told (hW : W.Ok b) (h : Fit u W G τ D fin P) : (P.work D).G.Z.length + (P.work D).events (P.work D).cs.length ≤ told' W G.I D P.G.I.d P.G.I.e := by
  cases hs : P.sus with
  | none =>
    have e : P.work D = ⟨P.G, P.cs, D⟩ := by unfold Part.work; rw [hs]
    rw [e]
    have := h.told hW
    unfold Part.age at this
    unfold Life.events; rw [List.take_length, ← evs_count]; exact this
  | some f =>
    have e : P.work D = ⟨f.G, f.cs, D⟩ := by unfold Part.work; rw [hs]
    have o := (h.old f hs).2
    rw [e]
    unfold Life.events; rw [List.take_length, ← evs_count, Right.evs o.right]
    show f.G.Z.length + (f.G.I.dated W f.G.I.D₀ D).length ≤ _
    rw [o.made]
    show (ptsOf W P.G.I τ).length + (P.G.I.dated W τ D).length ≤ _
    have le := h.birth
    rw [pts_len, Place.dated_len le.2.2]
    have ep : part G.I P.G.I.d P.G.I.e = { P.G.I with D₀ := G.I.D₀ } := by unfold part; rw [← h.same.2.2.1, ← h.same.2.2.2.1, ← h.same.2.2.2.2]
    have q := Curve.Ind.Tall.pop_count (I := { P.G.I with D₀ := G.I.D₀ }) hW (le.1.trans le.2.1)
    have o1 := congrArg List.length (Place.own_split (W := W) (I := { P.G.I with D₀ := G.I.D₀ }) (le.1.trans le.2.1) le.2.2)
    rw [List.length_append] at o1
    unfold told'; rw [ep]
    change (P.G.I.pop W τ).card ≤ _ at q
    change _ = _ + (P.G.I.own W τ D).length at o1
    omega

/-! ### Names and terms -/

/-- A name of a unit in the tree is found there. -/
theorem look_unit (hG : Real W G) {i : ℕ} {σ : TermView} : ∀ {T : Tree} {d e : ℤ}, T.Ok u W G τ D fin d e → ∀ P ∈ T.parts, Reg W.n d e ((upOf A P t).name i) ∧ ((upT A t T).look ((upOf A P t).name i) σ → (upOf A P t).look ((upOf A P t).name i) σ)
  | .leaf Q, d, e, h, P, hP => by
    obtain ⟨k, hk⟩ := (Tree.Ok.keys hG).1 h
    rw [List.mem_singleton.1 hP]
    obtain ⟨k1, k2, k3, k4⟩ := k.le (A := A) (τ := t)
    have o := (look_one (U := upOf A Q t) (by rw [k2, k3]; exact k1) _).1 i rfl
    rw [k2, k3, k4] at o
    exact ⟨leaf_reg k hk _ o, id⟩
  | .cross Q lo hi, d, e, h, P, hP => by
    obtain ⟨k, hk⟩ := (Tree.Ok.keys hG).2 h
    obtain ⟨r, f, x, y, a, a'⟩ := h
    have y1 := y.1
    obtain ⟨k1, k2, k3, k4⟩ := k.le (A := A) (τ := t)
    have hh := k.cross hk
    have ap := fun j => reg_apart (n := W.n) (h := Q.key) (d := d) (e := e) (j := j)
    rw [hh] at ap
    have oQ : ∀ j σ, (upOf A Q t).look j σ → One W.n true Q.key j := fun j σ w => by have := ((unit_look k j σ).1 w).1; simpa [hk] using this
    rcases List.mem_cons.1 hP with rfl | hP
    · have o := (look_one (U := upOf A P t) (by rw [k2, k3]; exact k1) _).1 i rfl
      rw [k2, k3, k4] at o
      have o' : One W.n true P.key ((upOf A P t).name i) := by simpa [hk] using o
      refine ⟨o.reg (by omega) (by omega) fun _ => by omega, fun w => w.elim id fun w => w.elim (fun w => ((ap _).1 o' (look_reg hG a _ _ w)).elim) fun w => ((ap _).2.1 o' (look_reg hG a' _ _ w)).elim⟩
    · rcases List.mem_append.1 hP with hP | hP
      · obtain ⟨g1, g2⟩ := look_unit hG a P hP
        exact ⟨g1.mono le_rfl (by omega), fun w => w.elim (fun w => ((ap _).1 (oQ _ _ w) g1).elim) fun w => w.elim g2 fun w => ((ap _).2.2 g1 (look_reg hG a' _ _ w)).elim⟩
      · obtain ⟨g1, g2⟩ := look_unit hG a' P hP
        exact ⟨g1.mono (by omega) le_rfl, fun w => w.elim (fun w => ((ap _).2.1 (oQ _ _ w) g1).elim) fun w => w.elim (fun w => ((ap _).2.2 (look_reg hG a _ _ w) g1).elim) g2⟩

theorem mem_look {j : ℕ} {σ : TermView} : ∀ {T : Tree}, ∀ P ∈ T.parts, (upOf A P t).look j σ → (upT A t T).look j σ
  | .leaf Q, P, hP, w => by rw [List.mem_singleton.1 hP] at w; exact w
  | .cross Q lo hi, P, hP, w => by
    rcases List.mem_cons.1 hP with rfl | hP
    · exact Or.inl w
    · rcases List.mem_append.1 hP with hP | hP
      · exact Or.inr (Or.inl (mem_look P hP w))
      · exact Or.inr (Or.inr (mem_look P hP w))

theorem unit_key (hG : Real W G) : ∀ {T : Tree} {d e : ℤ}, T.Ok u W G τ D fin d e → ∀ P ∈ T.parts, (upOf A P t).key ≤ (upOf A P t).G.sd.n
  | .leaf Q, d, e, h, P, hP => by
    rw [List.mem_singleton.1 hP]
    obtain ⟨k1, k2, k3, -⟩ := ((Tree.Ok.keys hG).1 h).1.le (A := A) (τ := t)
    rw [k2, k3]; exact k1
  | .cross Q lo hi, d, e, h, P, hP => by
    rcases List.mem_cons.1 hP with rfl | hP
    · obtain ⟨k1, k2, k3, -⟩ := ((Tree.Ok.keys hG).2 h).1.le (A := A) (τ := t)
      rw [k2, k3]; exact k1
    · rcases List.mem_append.1 hP with hP | hP
      · exact unit_key hG h.2.2.2.2.1 P hP
      · exact unit_key hG h.2.2.2.2.2 P hP

/-- **The term with a name of the unit `P` is the term of `P`.** -/
theorem group_term (hG : Real W G) (h : T.Ok u W G τ D fin d e) (hP : P ∈ T.parts) (i : ℕ) : ((upT A t T).termT W.n ((upOf A P t).name i)).val = ((upOf A P t).view.term i).val := by
  refine Option.ext fun σ => ?_
  have k := unit_key (A := A) (t := t) hG h P hP
  rw [term_look hG h]
  constructor
  · intro w
    obtain ⟨i', e, q⟩ := (look_unit hG h P hP).2 w
    rw [name_inj k e]; exact q
  · exact fun q => mem_look P hP ⟨i, rfl, q⟩

/-- A sum over a list of the group. -/
theorem gather_sum (F : ℕ → ℕ) (f : GView → Steps (List ℕ)) (g : Part → ℕ) : ∀ (T : Tree) (acc : List ℕ), (∀ P ∈ T.parts, ((f (upOf A P t).view).val.map fun i => F ((upOf A P t).name i)).sum ≤ g P) →
    (((upT A t T).gatherT (fun _ => true) f acc).val.map F).sum ≤ T.sum g + (acc.map F).sum
  | .leaf P, acc, h => by
    unfold upT UTree.gatherT
    rw [val_bind, ite_eq_left rfl, val_bind, namesT_val, Tree.sum_leaf, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse, List.map_map]
    exact Nat.add_le_add_right (h P (List.mem_singleton_self _)) _
  | .cross P lo hi, acc, h => by
    unfold upT UTree.gatherT
    rw [val_bind, ite_eq_left rfl, Tree.sum_cross]
    simp only [val_bind, namesT_val]
    have h1 := gather_sum F f g lo (((f (upOf A P t).view).val.map (upOf A P t).name).reverse ++ acc) fun V hV => h V (List.mem_cons_of_mem _ (List.mem_append_left _ hV))
    have h2 := gather_sum F f g hi (((upT A t lo).gatherT (fun _ => true) f (((f (upOf A P t).view).val.map (upOf A P t).name).reverse ++ acc)).val) fun V hV => h V (List.mem_cons_of_mem _ (List.mem_append_right _ hV))
    rw [List.map_append, List.sum_append, List.map_reverse, List.sum_reverse, List.map_map] at h1
    have h0 := h P List.mem_cons_self
    change ((f (upOf A P t).view).val.map (F ∘ (upOf A P t).name)).sum ≤ g P at h0
    omega

end RangeLIS.Short.Clock
