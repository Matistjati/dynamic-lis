import RangeLIS.Short.UnitWalk

/-!
# Short proof, units, part 10: *Save* in the height tree

**`finish_walk`** (lines 1 to 4), **`renew_walk`** (lines 5 to 8), **`build_walk`** (*Build*).  The walks stop at a unit without an event in the period: below it nothing has happened either (`Tree.Ok.calm`).
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

variable {b u t τ D D' ω K : ℕ} {W : Truth} {G : Given} {A : Makers} {P P' : Part} {fin : Prop} {v : Ev} {d e : ℤ} {T : Tree}

/-! ### Nothing has happened -/

theorem own_none {d' e' : ℤ} (hd : d ≤ d') (he : e' ≤ e) (h1 : τ ≤ D) (h : (part G.I d e).own W τ D = []) : (part G.I d' e').own W τ D = [] := by
  rw [← own_flat h1] at h ⊢
  rw [dated_part (G := { G with I := part G.I d e }) (J := part G.I d' e') ⟨rfl, rfl, rfl⟩ ⟨hd, he⟩, h]; rfl

theorem own_unit (h : Fit u W G τ D fin P) (r : P.G.I.d = d ∧ P.G.I.e = e) : P.k = ((part G.I d e).own W τ D).length := by
  rw [h.k]; unfold Place.own part; rw [h.same.2.2.1, h.same.2.2.2.1, h.same.2.2.2.2, r.1, r.2]

theorem Tree.Ok.calm : ∀ {T : Tree} {d e : ℤ}, T.Ok u W G τ D fin d e → (part G.I d e).own W τ D = [] → ∀ P ∈ T.parts, P.k = 0
  | .leaf P, d, e, h, q, V, hV => by rw [List.mem_singleton.1 hV, own_unit h.2.1 h.1, q]; rfl
  | .cross P lo hi, d, e, ⟨r, f, _, y, a, a'⟩, q, V, hV => by
    rcases List.mem_cons.1 hV with rfl | hV
    · rw [own_unit f r, q]; rfl
    · rcases List.mem_append.1 hV with hV | hV
      · exact a.calm (own_none le_rfl (by have := y.1; omega) f.birth.2.2 q) V hV
      · exact a'.calm (own_none (by have := y.1; omega) le_rfl f.birth.2.2 q) V hV

theorem calm_none (h : Fit u W G τ D fin P) (hk : P.k = 0) : P.sus = none := by
  cases hs : P.sus with
  | none => rfl
  | some f =>
    obtain ⟨-, o⟩ := h.old f hs
    have := h.k; rw [hk, Place.own_split o.stop.1 o.stop.2, List.length_append] at this
    have := o.pos; omega

theorem finish_same (R : Rule) : ∀ {T : Tree}, (∀ P ∈ T.parts, P.finish R τ D = P) → T.finish R τ D = T
  | .leaf P, h => by unfold Tree.finish; rw [h P (List.mem_singleton_self _)]
  | .cross P lo hi, h => by
    unfold Tree.finish
    rw [h P List.mem_cons_self, finish_same R (T := lo) fun V hV => h V (List.mem_cons_of_mem _ (List.mem_append_left _ hV)), finish_same R (T := hi) fun V hV => h V (List.mem_cons_of_mem _ (List.mem_append_right _ hV))]

theorem renew_same : ∀ {T : Tree} {d e : ℤ}, T.Ok u W G τ D True d e → (∀ P ∈ T.parts, P.k = 0) → upT A D (T.renew D G) = upT A τ T
  | .leaf P, d, e, h, q => by
    have k := q P (List.mem_singleton_self _)
    have s := calm_none h.2.1 k
    unfold Tree.renew; rw [s]; unfold upT; rw [calm_val h.2.1 s k]
  | .cross P lo hi, d, e, ⟨r, f, x, y, a, a'⟩, q => by
    have k := q P List.mem_cons_self
    have s := calm_none f k
    unfold Tree.renew Tree.recross; rw [s]; unfold upT
    rw [calm_val f s k, renew_same a fun V hV => q V (List.mem_cons_of_mem _ (List.mem_append_left _ hV)), renew_same a' fun V hV => q V (List.mem_cons_of_mem _ (List.mem_append_right _ hV))]

theorem up_k (P : Part) (τ : ℕ) : (upOf A P τ).k = P.k := (upOf_same (A := A) (P := P) (τ := τ)).2.2.1

/-- **Save, lines 1 to 4.** -/
theorem finish_walk (hW : W.Ok b) (hG : Real W G) (hω : 1 ≤ ω) (hK : 1 ≤ K) : ∀ {T : Tree} {d e : ℤ} (acc : List ℕ), T.Ok u W G τ D False d e → (∀ P ∈ (T.finish (paper u) τ D).parts, Fine A W P τ D ω K) →
    ∃ js, ((upT A τ T).finishT (paper u) τ D acc).val = (upT A τ (T.finish (paper u) τ D), js ++ acc) ∧ Names (New W G.I τ False) (Reg W.n d e) (upT A τ T).look (upT A τ (T.finish (paper u) τ D)).look js := by
  have unit : ∀ {P : Part} {d e : ℤ}, Fit u W G τ D False P → KeyOk W.n P d e → P.k ≠ 0 → Fine A W (P.finish (paper u) τ D) τ D ω K → ∃ js', (∀ acc, ((upOf A (P.finish (paper u) τ D) τ).namesT ((upOf A P τ).finishT (paper u) τ D).val.2 acc).val = js' ++ acc) ∧
      Names (New W G.I τ False) (One W.n (decide (P.kind = .cross)) P.key) (upOf A P τ).look (upOf A (P.finish (paper u) τ D) τ).look js' ∧ ((upOf A P τ).finishT (paper u) τ D).val.1 = upOf A (P.finish (paper u) τ D) τ := by
    intro P d e f k q F
    obtain ⟨js, n1, n2⟩ := unit_walk hW (finish_turn hW f q F) (keep_finish _ _).1 (f.finish hW) F hω hK k
    exact ⟨js, n1, n2, finish_val hW f q⟩
  have calm : ∀ {T : Tree} {d e : ℤ}, T.Ok u W G τ D False d e → (part G.I d e).own W τ D = [] → T.finish (paper u) τ D = T := fun {T d e} h q =>
    finish_same _ fun V hV => by
      have fit := (h.good V hV).1
      exact finish_calm fit (h.calm q V hV)
  intro T
  induction T with
  | leaf P =>
    intro d e acc h H
    obtain ⟨k, hk⟩ := (Tree.Ok.keys hG).1 h
    by_cases q : P.k = 0
    · rw [calm h (List.length_eq_zero_iff.1 (by rw [← own_unit h.2.1 h.1]; exact q))]
      refine ⟨[], ?_, Names.same (look_reg hG h)⟩
      unfold upT UTree.finishT
      rw [val_bind, ite_eq_left (by rw [up_k]; exact q)]; rfl
    · unfold Tree.finish at H ⊢
      obtain ⟨js, n1, n2, n3⟩ := unit h.2.1 k q (H _ (List.mem_singleton_self _))
      refine ⟨js, ?_, n2.wider (leaf_reg k hk)⟩
      unfold upT UTree.finishT
      rw [val_bind, ite_eq_right (by rw [up_k]; exact q)]
      simp only [val_bind, val_pure, n3, n1]
  | cross P lo hi ih ih' =>
    intro d e acc h H
    obtain ⟨k, hk⟩ := (Tree.Ok.keys hG).2 h
    by_cases q : P.k = 0
    · rw [calm h (List.length_eq_zero_iff.1 (by rw [← own_unit h.2.1 h.1]; exact q))]
      refine ⟨[], ?_, Names.same (look_reg hG h)⟩
      unfold upT UTree.finishT
      rw [val_bind, ite_eq_left (by rw [up_k]; exact q)]; rfl
    · obtain ⟨r, f, x, y, a, a'⟩ := h
      unfold Tree.finish at H ⊢
      obtain ⟨js, n1, n2, n3⟩ := unit f k q (H _ List.mem_cons_self)
      obtain ⟨js₁, m1, m2⟩ := ih (js ++ acc) a fun V hV => H V (List.mem_cons_of_mem _ (List.mem_append_left _ hV))
      obtain ⟨js₂, l1, l2⟩ := ih' (js₁ ++ (js ++ acc)) a' fun V hV => H V (List.mem_cons_of_mem _ (List.mem_append_right _ hV))
      refine ⟨js₂ ++ (js₁ ++ js), ?_, cross_names k hk y.1 n2 m2 l2⟩
      unfold upT UTree.finishT
      rw [val_bind, ite_eq_right (by rw [up_k]; exact q)]
      simp only [val_bind, val_pure, n3, n1, m1, l1, List.append_assoc]

/-! ### New units -/

def Nothing : ℕ → TermView → Prop := fun _ _ => False

/-- One new unit. -/
theorem born_walk (hW : W.Ok b) {κ : Kind} {H : Given} (h : Fit u W G D D False ⟨κ, H, [], 0, none⟩) (hD : H.I.D₀ = D) (hω : 1 ≤ ω) (hK : 1 ≤ K) (F : Fine A W ⟨κ, H, [], 0, none⟩ D D ω K) (k : KeyOk W.n ⟨κ, H, [], 0, none⟩ d e) :
    ∃ js, (∀ acc, (newT (A := A) κ H acc).val = (upOf A ⟨κ, H, [], 0, none⟩ D, js ++ acc)) ∧ Names (New W G.I D False) (One W.n (decide (κ = .cross)) (Part.key ⟨κ, H, [], 0, none⟩)) Nothing (upOf A ⟨κ, H, [], 0, none⟩ D).look js ∧ ∀ j ∈ js, j % 2 = 0 := by
  obtain ⟨n1, n2⟩ := born_names hW h hD hω hK F
  obtain ⟨k1, k2, k3, k4⟩ := k.le (A := A) (τ := D)
  have V := unit_view hW h F.served hω hK
  have s0 : (upOf A ⟨κ, H, [], 0, none⟩ D).sus = false := rfl
  obtain ⟨U, hU⟩ : ∃ U, U = upOf A ⟨κ, H, [], 0, none⟩ D := ⟨_, rfl⟩
  rw [← hU] at n1 n2 k2 k3 k4 V s0 ⊢
  have ko : U.key ≤ U.G.sd.n := by rw [k2, k3]; exact k1
  have o := fun j => look_one ko j
  rw [k2, k3, k4] at o
  refine ⟨(U.view.all.val.map U.name).reverse, fun acc => ?_, ⟨names_nodup ko n1, ⟨fun j m => ?_, fun _ _ q => q.elim, fun j => (o j).2⟩, ?_⟩, fun j m => ?_⟩
  · unfold newT
    have e : (UPart.birthT A κ H).val = U := by rw [hU]; rfl
    simp only [val_bind, val_pure, e, namesT_val]
  · obtain ⟨i, -, e⟩ := List.mem_map.1 (List.mem_reverse.1 m)
    exact (o j).1 i e.symm
  · rintro j σ ⟨i, rfl, q⟩
    obtain ⟨m, w⟩ := n2 i σ q
    rw [ite_eq_left (List.mem_reverse.2 (List.mem_map_of_mem m))]
    refine ⟨⟨w.1.widen h.sub ((V.term i).2.2 σ q).box.1 ?_, w.2⟩, fun _ q => q⟩
    have g := (V.term i).2.2 σ q
    have k := g.kind
    split_ifs at k
    · exact k.2.le
    · exact k.le.trans g.box.2
  · obtain ⟨i, -, e⟩ := List.mem_map.1 (List.mem_reverse.1 m)
    rw [← e, show U.name i % 2 = _ from (name_parts ko).2.2.1, s0]; rfl

/-- **Build.** -/
theorem build_walk (hW : W.Ok b) (hu : 1 ≤ u) (hG : Real W G) (h0 : G.I.D₀ ≤ D) (h1 : D ≤ W.es.length) (hω : 1 ≤ ω) (hK : 1 ≤ K) : ∀ (f : ℕ) {d e : ℤ} {Z : List PaperText.Below.Pt} (acc : List ℕ), G.I.d ≤ d → d ≤ e → e ≤ G.I.e → e - d ≤ f → Z = ptsOf W (part G.I d e) D →
    (∀ P ∈ (build G D f d e Z).parts, Fine A W P D D ω K) →
    ∃ js, (buildT (A := A) G D f d e Z acc).val = (upT A D (build G D f d e Z), js ++ acc) ∧ Names (New W G.I D False) (Reg W.n d e) Nothing (upT A D (build G D f d e Z)).look js ∧ ∀ j ∈ js, j % 2 = 0 := by
  have leaf : ∀ {d e : ℤ} {Z : List PaperText.Below.Pt} (acc : List ℕ), (Tree.leaf (treePart G D .leaf d e 1 0 Z)).Ok u W G D D False d e → Fine A W (treePart G D .leaf d e 1 0 Z) D D ω K →
      ∃ js, (newT (A := A) .leaf (treePart G D .leaf d e 1 0 Z).G acc).val = (upOf A (treePart G D .leaf d e 1 0 Z) D, js ++ acc) ∧ Names (New W G.I D False) (Reg W.n d e) Nothing (upT A D (.leaf (treePart G D .leaf d e 1 0 Z))).look js ∧ ∀ j ∈ js, j % 2 = 0 := by
    intro d e Z acc ok F
    obtain ⟨k, hk⟩ := (Tree.Ok.keys hG).1 ok
    obtain ⟨js, m1, m2, m3⟩ := born_walk hW ok.2.1 rfl hω hK F k
    exact ⟨js, m1 acc, m2.wider (leaf_reg k hk), m3⟩
  intro f
  induction f with
  | zero =>
    intro d e Z acc hd hde he hf hZ H
    have ok := build_ok hW hu hG h0 h1 0 hd hde he hf hZ
    unfold build at ok H ⊢
    obtain ⟨js, m1, m2, m3⟩ := leaf acc ok (H _ (List.mem_singleton_self _))
    refine ⟨js, ?_, m2, m3⟩
    unfold buildT
    simp only [val_bind, val_pure, m1]; rfl
  | succ f ih =>
    intro d e Z acc hd hde he hf hZ H
    have ok := build_ok hW hu hG h0 h1 (f + 1) hd hde he hf hZ
    unfold build at ok H ⊢
    unfold buildT
    rw [val_bind, show (lenL Z).val = Z.length from val_lenL Z]
    by_cases hc : Z.length ≤ G.N.S ^ 2 ∨ e ≤ d + 1
    · rw [ite_eq_left hc] at ok H ⊢
      rw [ite_eq_left hc]
      obtain ⟨js, m1, m2, m3⟩ := leaf acc ok (H _ (List.mem_singleton_self _))
      refine ⟨js, ?_, m2, m3⟩
      simp only [val_bind, val_pure, m1]; rfl
    · rw [ite_eq_right hc] at ok H ⊢
      rw [ite_eq_right hc]
      dsimp only at ok H ⊢
      obtain ⟨k, hk⟩ := (Tree.Ok.keys hG).2 ok
      obtain ⟨r, ft, x, y, a, a'⟩ := ok
      obtain ⟨js, m1, m2, m3⟩ := born_walk hW ft rfl hω hK (H _ List.mem_cons_self) k
      push_cast at hf
      have y1 := y.1
      obtain ⟨js₁, n1, n2, n3⟩ := ih (js ++ acc) hd (by omega) (by omega) (by omega) (by rw [hZ]; exact pts_sub (J := part G.I d e) hW le_rfl (by show _ ≤ e; omega) _) fun V hV => H V (List.mem_cons_of_mem _ (List.mem_append_left _ hV))
      obtain ⟨js₂, l1, l2, l3⟩ := ih (js₁ ++ (js ++ acc)) (by omega) (by omega) he (by omega) (by rw [hZ]; exact pts_sub (J := part G.I d e) hW (by show d ≤ _; omega) le_rfl _) fun V hV => H V (List.mem_cons_of_mem _ (List.mem_append_right _ hV))
      refine ⟨js₂ ++ (js₁ ++ js), ?_, (cross_names k hk y.1 m2 n2 l2).iff (fun j σ => by unfold Nothing; simp) fun j σ => Iff.rfl, fun j m => ?_⟩
      · have m1' : (newT (A := A) .cross (treePart G D .cross d e (sizeOf G.N.S Z.length) ((d + e + 1) / 2) Z).G acc).val = (upOf A (treePart G D .cross d e (sizeOf G.N.S Z.length) ((d + e + 1) / 2) Z) D, js ++ acc) := m1 acc
        simp only [val_bind, val_pure, val_filterL, m1', n1, l1, List.append_assoc]; rfl
      · rcases List.mem_append.1 m with m | m
        · exact l3 j m
        · rcases List.mem_append.1 m with m | m
          · exact n3 j m
          · exact m3 j m

end RangeLIS.Short.Clock
