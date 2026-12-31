import RangeLIS.Short.UnitSave

/-!
# Short proof, units, part 11: *Save*, lines 5 to 8

**`renew_walk`**: suspended units are replaced (a leaf unit by a new small tree), the others go on; a unit without an event stays as it is.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

variable {b u t τ D ω K : ℕ} {W : Truth} {G : Given} {A : Makers} {P : Part} {d e : ℤ}

/-- The names of a suspended unit are odd. -/
theorem odd_names {n : ℕ} (k : KeyOk n P d e) {f : Fix} (hs : P.sus = some f) {j : ℕ} {σ : TermView} (h : (upOf A P τ).look j σ) : One n (decide (P.kind = .cross)) P.key j ∧ j % 2 = 1 := by
  obtain ⟨k1, k2, k3, k4⟩ := k.le (A := A) (τ := τ)
  have ko : (upOf A P τ).key ≤ (upOf A P τ).G.sd.n := by rw [k2, k3]; exact k1
  have o := (look_one ko j).2 σ h
  rw [k2, k3, k4] at o
  obtain ⟨i, rfl, -⟩ := h
  refine ⟨o, ?_⟩
  rw [show (upOf A P τ).name i % 2 = _ from (name_parts ko).2.2.1, (upOf_same (A := A) (P := P) (τ := τ)).2.2.2.1, hs]; rfl

theorem renew_walk (hW : W.Ok b) (hu : 1 ≤ u) (hG : Real W G) (h1 : D ≤ W.es.length) (hω : 1 ≤ ω) (hK : 1 ≤ K) : ∀ {T : Tree} {d e : ℤ} (acc : List ℕ), T.Ok u W G τ D True d e → (∀ P ∈ (T.renew D G).parts, Fine A W P D D ω K) →
    ∃ js, ((upT A τ T).renewT D G acc).val = (upT A D (T.renew D G), js ++ acc) ∧ Names (New W G.I D False) (Reg W.n d e) (upT A τ T).look (upT A D (T.renew D G)).look js := by
  have go : ∀ {P : Part} {d e : ℤ}, Fit u W G τ D True P → KeyOk W.n P d e → P.k ≠ 0 → P.sus = none → Fine A W (P.renew D) D D ω K → ∃ js', (∀ acc, ((upOf A (P.renew D) D).namesT ((upOf A P τ).renewT D).val.2 acc).val = js' ++ acc) ∧
      Names (New W G.I D False) (One W.n (decide (P.kind = .cross)) P.key) (upOf A P τ).look (upOf A (P.renew D) D).look js' ∧ ((upOf A P τ).renewT D).val.1 = upOf A (P.renew D) D := by
    intro P d e f k q hs F
    obtain ⟨js, n1, n2⟩ := unit_walk hW (renew_turn hW f hs q F) (P.renew_keep (D := D)).1 (f.renew hs) F hω hK k
    exact ⟨js, n1, n2, renew_val f hs q⟩
  have sus : ∀ P : Part, (upOf A P τ).sus = P.sus.isSome := fun P => (upOf_same (A := A) (P := P) (τ := τ)).2.2.2.1
  intro T
  induction T with
  | leaf P =>
    intro d e acc h H
    obtain ⟨k, hk⟩ := (Tree.Ok.keys hG).1 h
    have ok' := h.renew hW hu hG h1
    by_cases q : P.k = 0
    · rw [renew_same (τ := τ) (A := A) h (h.calm (List.length_eq_zero_iff.1 (by rw [← own_unit h.2.1 h.1]; exact q)))]
      refine ⟨[], ?_, Names.same (look_reg hG h)⟩
      unfold upT UTree.renewT
      rw [val_bind, ite_eq_left (by rw [up_k]; exact q)]; rfl
    · cases hs : P.sus with
      | none =>
        have e1 : (Tree.leaf P).renew D G = .leaf (P.renew D) := by unfold Tree.renew; rw [hs]
        rw [e1] at H ⊢
        obtain ⟨js, n1, n2, n3⟩ := go h.2.1 k q hs (H _ (List.mem_singleton_self _))
        refine ⟨js, ?_, n2.wider (leaf_reg k hk)⟩
        unfold upT UTree.renewT
        rw [val_bind, ite_eq_right (by rw [up_k]; exact q), ite_eq_right (by rw [sus, hs]; simp)]
        simp only [val_bind, val_pure, n3, n1]
      | some f =>
        have e1 : (Tree.leaf P).renew D G = build G D (P.G.I.e - P.G.I.d).toNat P.G.I.d P.G.I.e f.points := by unfold Tree.renew; rw [hs]
        rw [e1] at H ⊢
        have ft := h.2.1
        have o := (ft.old f hs).2
        have h0 := ft.birth.1.trans (ft.birth.2.1.trans ft.birth.2.2)
        have i := ft.inside
        have hZ : f.points = ptsOf W (part G.I P.G.I.d P.G.I.e) D := by
          rw [o.points hW]; unfold ptsOf Place.pop Place.file part; rw [ft.same.2.2.1, ft.same.2.2.2.1, ft.same.2.2.2.2]
        obtain ⟨js, m1, m2, m3⟩ := build_walk hW hu hG h0 h1 hω hK (P.G.I.e - P.G.I.d).toNat acc i.1 i.2.1 i.2.2 (by omega) hZ H
        refine ⟨js, ?_, ?_⟩
        · show ((UTree.leaf (upOf A P τ)).renewT D G acc).val = _
          unfold UTree.renewT
          rw [val_bind, ite_eq_right (by rw [up_k]; exact q), ite_eq_left (by rw [sus, hs]; rfl), val_bind, points_val hW ft hs, (upOf_same (A := A) (P := P) (τ := τ)).1]
          exact m1
        · rw [h.1.1, h.1.2] at m2 ⊢
          refine m2.over fun j σ w => ?_
          obtain ⟨w1, w2⟩ := odd_names k hs w
          exact ⟨leaf_reg k hk j w1, fun m => by have := m3 j m; omega⟩
  | cross P lo hi ih ih' =>
    intro d e acc h H
    obtain ⟨k, hk⟩ := (Tree.Ok.keys hG).2 h
    have ok' := h.renew hW hu hG h1
    by_cases q : P.k = 0
    · rw [renew_same (τ := τ) (A := A) h (h.calm (List.length_eq_zero_iff.1 (by rw [← own_unit h.2.1 h.1]; exact q)))]
      refine ⟨[], ?_, Names.same (look_reg hG h)⟩
      unfold upT UTree.renewT
      rw [val_bind, ite_eq_left (by rw [up_k]; exact q)]; rfl
    · obtain ⟨r, ft, x, y, a, a'⟩ := h
      have below : ∀ (acc : List ℕ), ∃ js₁ js₂, ((upT A τ lo).renewT D G acc).val = (upT A D (lo.renew D G), js₁ ++ acc) ∧ ((upT A τ hi).renewT D G (js₁ ++ acc)).val = (upT A D (hi.renew D G), js₂ ++ (js₁ ++ acc)) ∧
          Names (New W G.I D False) (Reg W.n d ((d + e + 1) / 2 - 1)) (upT A τ lo).look (upT A D (lo.renew D G)).look js₁ ∧ Names (New W G.I D False) (Reg W.n ((d + e + 1) / 2) e) (upT A τ hi).look (upT A D (hi.renew D G)).look js₂ := fun acc => by
        obtain ⟨js₁, m1, m2⟩ := ih acc a fun V hV => H V (List.mem_cons_of_mem _ (List.mem_append_left _ hV))
        obtain ⟨js₂, l1, l2⟩ := ih' (js₁ ++ acc) a' fun V hV => H V (List.mem_cons_of_mem _ (List.mem_append_right _ hV))
        exact ⟨js₁, js₂, m1, l1, m2, l2⟩
      cases hs : P.sus with
      | none =>
        have e1 : (Tree.cross P lo hi).renew D G = .cross (P.renew D) (lo.renew D G) (hi.renew D G) := by show Tree.cross (Tree.recross D G P) _ _ = _; unfold Tree.recross; rw [hs]
        rw [e1] at H ⊢
        obtain ⟨js, n1, n2, n3⟩ := go ft k q hs (H _ List.mem_cons_self)
        obtain ⟨js₁, js₂, m1, l1, m2, l2⟩ := below (js ++ acc)
        refine ⟨js₂ ++ (js₁ ++ js), ?_, cross_names k hk y.1 n2 m2 l2⟩
        unfold upT UTree.renewT
        rw [val_bind, ite_eq_right (by rw [up_k]; exact q), ite_eq_right (by rw [sus, hs]; simp)]
        simp only [val_bind, val_pure, n3, n1, m1, l1, List.append_assoc]
      | some f =>
        obtain ⟨V, hV⟩ : ∃ V, V = treePart G D .cross P.G.I.d P.G.I.e (sizeOf G.N.S f.points.length) P.G.mid f.points := ⟨_, rfl⟩
        have e1 : (Tree.cross P lo hi).renew D G = .cross V (lo.renew D G) (hi.renew D G) := by rw [hV]; show Tree.cross (Tree.recross D G P) _ _ = _; unfold Tree.recross; rw [hs]
        rw [e1] at H ok' ⊢
        have kV := ((Tree.Ok.keys hG).2 ok').1
        have fV := ok'.2.1
        have kk : V.kind = P.kind ∧ V.key = P.key := by rw [hV, hk]; unfold Part.key; rw [hk]; exact ⟨rfl, rfl⟩
        have FV := H _ List.mem_cons_self
        rw [hV] at fV kV FV
        obtain ⟨js, m1, m2, m3⟩ := born_walk hW fV rfl hω hK FV kV
        have m1' : (newT (A := A) .cross (treePart G D .cross P.G.I.d P.G.I.e (sizeOf G.N.S f.points.length) P.G.mid f.points).G acc).val = (upOf A V D, js ++ acc) := by rw [hV]; exact m1 acc
        have m2' : Names (New W G.I D False) (One W.n (decide (P.kind = .cross)) P.key) Nothing (upOf A V D).look js := by
          rw [← kk.1, ← kk.2, hV]; exact m2
        obtain ⟨js₁, js₂, n1, l1, n2, l2⟩ := below (js ++ acc)
        refine ⟨js₂ ++ (js₁ ++ js), ?_, cross_names k hk y.1 (m2'.over fun j σ w => ?_) n2 l2⟩
        · unfold upT UTree.renewT
          obtain ⟨g1, -⟩ := upOf_same (A := A) (P := P) (τ := τ)
          rw [val_bind, ite_eq_right (by rw [up_k]; exact q), ite_eq_left (by rw [sus, hs]; rfl), val_bind, points_val hW ft hs, val_bind, show (lenL f.points).val = f.points.length from val_lenL _, g1]
          simp only [val_bind, val_pure, m1', n1, l1, List.append_assoc]
        · obtain ⟨w1, w2⟩ := odd_names k hs w
          exact ⟨w1, fun m => by have := m3 j m; omega⟩

end RangeLIS.Short.Clock
