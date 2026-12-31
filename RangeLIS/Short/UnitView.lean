import RangeLIS.Short.UnitReads

/-!
# Short proof, units, part 15: **the view of the group is right**

**Paper:** `lem:units` (b), (c); `sec:sizes`: "the pairs `x ≤ z` of the range are divided into terms".

**`group_view`**: if every unit of the height tree offers right terms, and the starting unit right legs, then the group offers what `GView.Good` says, with a larger `ω`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open Steps
open RangeLIS.Curve.Ind (Place Truth)
open Pass (Term Placed)

variable {b u t τ D ω Ω κ φ ρ : ℕ} {W : Truth} {G : Given} {A : Makers} {P : Part} {fin : Prop} {d e : ℤ} {T : Tree}

/-- A leaf unit has the divider 0. -/
def Tree.Flat (T : Tree) : Prop := ∀ P ∈ T.parts, P.kind = .leaf → P.G.mid = 0

theorem Tree.Flat.sub {lo hi : Tree} (h : (Tree.cross P lo hi).Flat) : lo.Flat ∧ hi.Flat :=
  ⟨fun V hV => h V (List.mem_cons_of_mem _ (List.mem_append_left _ hV)), fun V hV => h V (List.mem_cons_of_mem _ (List.mem_append_right _ hV))⟩

/-- **Each pair has one term.** -/
theorem pairs_tree (hG : Real W G) : ∀ {T : Tree} {d e : ℤ}, T.Ok u W G τ D fin d e → T.Flat → Offers A W t τ D ω κ φ ρ fin T → ∀ x z, d ≤ x → x ≤ z → z ≤ e → ∃! j, ∃ σ, (upT A t T).look j σ ∧ σ.box.Site x ∧ σ.box.End z
  | .leaf P, d, e, h, F, H, x, z, h1, h2, h3 => by
    obtain ⟨k, hk⟩ := (Tree.Ok.keys hG).1 h
    have m0 := F P (List.mem_singleton_self _) hk
    have dm : domOf P.G x z := by
      unfold domOf; rw [ite_eq_left (by rw [m0, h.1.1]; exact k.range.1)]
      unfold Pairs; rw [h.1.1, h.1.2]; exact ⟨h1, h2, h3⟩
    obtain ⟨i, ⟨σ, w, s⟩, un⟩ := H.leaf.part x z dm
    refine ⟨(upOf A P t).name i, ⟨σ, ⟨i, rfl, w⟩, s⟩, ?_⟩
    rintro j ⟨σ', ⟨i', rfl, w'⟩, s'⟩
    rw [un i' ⟨σ', w', s'⟩]
  | .cross P lo hi, d, e, h, F, H, x, z, h1, h2, h3 => by
    obtain ⟨k, hk⟩ := (Tree.Ok.keys hG).2 h
    obtain ⟨r, ft, xx, y, a, a'⟩ := h
    have y1 := y.1
    obtain ⟨H0, H1, H2⟩ := H.cross
    have dm : domOf P.G x z ↔ (d ≤ x ∧ x < (d + e + 1) / 2) ∧ (d + e + 1) / 2 ≤ z ∧ z ≤ e := by
      unfold domOf; rw [ite_eq_right (by rw [xx.2.2.2, r.1]; omega)]
      unfold Crosses; rw [r.1, r.2, xx.2.2.2]
    have nU : ∀ {j σ}, (upOf A P t).look j σ → σ.box.Site x → σ.box.End z → x < (d + e + 1) / 2 ∧ (d + e + 1) / 2 ≤ z := by
      rintro j σ ⟨i, -, w⟩ s s'
      have := dm.1 (H0.only i σ w x z s s' h2); omega
    have box : ∀ {T' : Tree} {d' e' : ℤ}, T'.Ok u W G τ D fin d' e' → Offers A W t τ D ω κ φ ρ fin T' → ∀ {j σ}, (upT A t T').look j σ → σ.box.Site x → σ.box.End z → d' ≤ x ∧ z ≤ e' := by
      intro T' d' e' o O j σ w s s'
      obtain ⟨V, m, i, -, q⟩ := look_mem w
      have b := (((O V m).term i).2.2 σ q).box.1
      have r' := (at_shut 0 o).2 V m
      have := b.x₀; have := b.c₁; have := s.1; have := s'.2; omega
    by_cases c1 : z < (d + e + 1) / 2
    · obtain ⟨j, ⟨σ, w, s⟩, un⟩ := pairs_tree hG a F.sub.1 H1 x z h1 h2 (by omega)
      refine ⟨j, ⟨σ, Or.inr (Or.inl w), s⟩, ?_⟩
      rintro j' ⟨σ', w' | w' | w', s1, s2⟩
      · have := nU w' s1 s2; omega
      · exact un j' ⟨σ', w', s1, s2⟩
      · have := box a' H2 w' s1 s2; omega
    by_cases c2 : (d + e + 1) / 2 ≤ x
    · obtain ⟨j, ⟨σ, w, s⟩, un⟩ := pairs_tree hG a' F.sub.2 H2 x z c2 h2 h3
      refine ⟨j, ⟨σ, Or.inr (Or.inr w), s⟩, ?_⟩
      rintro j' ⟨σ', w' | w' | w', s1, s2⟩
      · have := nU w' s1 s2; omega
      · have := box a H1 w' s1 s2; omega
      · exact un j' ⟨σ', w', s1, s2⟩
    · obtain ⟨i, ⟨σ, w, s⟩, un⟩ := H0.part x z (dm.2 (by omega))
      refine ⟨(upOf A P t).name i, ⟨σ, Or.inl ⟨i, rfl, w⟩, s⟩, ?_⟩
      rintro j' ⟨σ', w' | w' | w', s1, s2⟩
      · obtain ⟨i', rfl, w'⟩ := w'
        rw [un i' ⟨σ', w', s1, s2⟩]
      · have := box a H1 w' s1 s2; omega
      · have := box a' H2 w' s1 s2; omega

/-- A unit has a term. -/
theorem some_term (hG : Real W G) : ∀ {T : Tree} {d e : ℤ}, T.Ok u W G τ D fin d e → T.Flat → Offers A W t τ D ω κ φ ρ fin T → ∀ P ∈ T.parts, 1 ≤ (upOf A P t).view.all.val.length := by
  have one : ∀ {P : Part}, (upOf A P t).view.Good W P.G.I τ D ω κ φ ρ fin (domOf P.G) [] P.G.i₀ → (∃ x z, domOf P.G x z) → 1 ≤ (upOf A P t).view.all.val.length := by
    rintro P H ⟨x, z, q⟩
    obtain ⟨i, ⟨σ, w, -⟩, -⟩ := H.part x z q
    exact List.length_pos_of_mem ((H.term i).2.1.2 (by rw [w]; simp))
  intro T
  induction T with
  | leaf P =>
    intro d e h F H V hV
    rw [List.mem_singleton.1 hV]
    obtain ⟨k, hk⟩ := (Tree.Ok.keys hG).1 h
    refine one H.leaf ⟨d, d, ?_⟩
    unfold domOf; rw [ite_eq_left (by rw [F P (List.mem_singleton_self _) hk, h.1.1]; exact k.range.1)]
    unfold Pairs; rw [h.1.1, h.1.2]; exact ⟨le_rfl, le_rfl, k.range.2.1⟩
  | cross P lo hi ih ih' =>
    intro d e h F H V hV
    obtain ⟨r, ft, x, y, a, a'⟩ := h
    obtain ⟨H0, H1, H2⟩ := H.cross
    rcases List.mem_cons.1 hV with rfl | hV
    · refine one H0 ⟨d, e, ?_⟩
      have y1 := y.1
      unfold domOf; rw [ite_eq_right (by rw [x.2.2.2, r.1]; omega)]
      unfold Crosses; rw [r.1, r.2, x.2.2.2]; omega
    · rcases List.mem_append.1 hV with hV | hV
      · exact ih a F.sub.1 H1 V hV
      · exact ih' a' F.sub.2 H2 V hV

theorem sum_le {f g : Part → ℕ} : ∀ {T : Tree}, (∀ P ∈ T.parts, f P ≤ g P) → T.sum f ≤ T.sum g := fun {T} h => by
  unfold Tree.sum; exact List.sum_le_sum h

theorem sum_mul (c : ℕ) (g : Part → ℕ) : ∀ T : Tree, T.sum (fun P => c * g P) = c * T.sum g
  | .leaf P => by rw [Tree.sum_leaf, Tree.sum_leaf]
  | .cross P lo hi => by rw [Tree.sum_cross, Tree.sum_cross, sum_mul c g lo, sum_mul c g hi]; ring

/-- **What the group offers.**  `f`: the depth of the height tree. -/
theorem group_view (hW : W.Ok b) (hG : Real W G) (h : T.Ok u W G τ D fin G.I.d G.I.e) (F : T.Flat) (H : Offers A W t τ D ω κ φ ρ fin T) {f : ℕ} (hf : G.I.e - G.I.d < 2 ^ f) (hD : τ ≤ D) (hω : 1 ≤ ω)
    (hΩ : (f + 1) * (ω * ω + 2 * ω + 3) + ω ≤ Ω) {s : UState A} (e1 : s.G = G) (e2 : s.tree = upT A t T)
    (L : s.view.legs.Good (legShape G.I G.src G.i₀) (legsAt W G.I G.src G.i₀ τ) (legsAt W G.I G.src G.i₀ D) (G.I.own W τ D).length ω κ (φ * (G.I.own W τ D).length) (ρ * (G.I.own W τ D).length) fin) :
    s.view.Good W G.I τ D Ω κ φ ρ fin (Pairs G.I) G.src G.i₀ := by
  have hsd : G.sd.n = W.n := by rw [hG.seed]; rfl
  have ex : (f + 1) * (ω * ω + 2 * ω + 3) = f * (ω * ω + 2 * ω + 3) + (ω * ω + 2 * ω + 3) := by ring
  have fx : f ≤ f * (ω * ω + 2 * ω + 3) := Nat.le_mul_of_pos_right _ (by omega)
  have ωΩ : ω ≤ Ω := by omega
  have term : ∀ j σ, (s.view.term j).val = some σ ↔ (upT A t T).look j σ := fun j σ => by
    show (s.tree.termT s.G.sd.n j).val = _ ↔ _
    rw [e1, e2, hsd]; exact term_look hG h j σ
  have unit : ∀ {j σ}, (upT A t T).look j σ → ∃ P ∈ T.parts, ∃ i, ((upOf A P t).view.term i).val = some σ ∧ σ.Good W P.G.I τ D ω κ φ ρ fin := fun {j σ} w => by
    obtain ⟨P, m, i, -, q⟩ := look_mem w
    exact ⟨P, m, i, q, ((H P m).term i).2.2 σ q⟩
  have sub : ∀ P ∈ T.parts, Sub P.G.I G.I := fun P m => (h.good P m).1.sub
  -- the four lists
  have hall := gather_val (A := A) (t := t) hG (fun _ => true) (fun _ => True) (fun _ => by simp) GView.all (fun _ => True) (T := T) [] h (by
      have : ∀ T : Tree, T.Shut fun _ => True := fun T => by
        induction T with
        | leaf P => trivial
        | cross P lo hi i1 i2 => exact ⟨fun n => (n trivial).elim, i1, i2⟩
      exact this T) (fun P m _ => ⟨(H P m).all.1, fun i => by
        rw [((H P m).term i).2.1, Option.ne_none_iff_exists']; simp⟩) fun P _ n => (n trivial).elim
  have hends := fun z => gather_val (A := A) (t := t) hG (fun U => decide (U.G.I.d ≤ z ∧ z ≤ U.G.I.e)) (At z) (fun P => by rw [(upOf_same (A := A) (P := P) (τ := t)).1]; unfold At; simp) (fun V => V.ends z) (fun σ => σ.box.End z) (T := T) [] h (at_shut z h).1
    (fun P m q => ((H P m).ends z q.1 q.2).2) fun P m n i σ w q => n (by have b := (((H P m).term i).2.2 σ w).box.1; exact ⟨b.c₀.trans q.1, q.2.trans b.c₁⟩)
  have hsites := fun z => gather_val (A := A) (t := t) hG (fun U => decide (U.G.I.d ≤ z ∧ z ≤ U.G.I.e)) (At z) (fun P => by rw [(upOf_same (A := A) (P := P) (τ := t)).1]; unfold At; simp) (fun V => V.sites z) (fun σ => σ.box.Site z) (T := T) [] h (at_shut z h).1
    (fun P m q => ((H P m).sites z q.1 q.2).2) fun P m n i σ w q => n (by have b := (((H P m).term i).2.2 σ w).box.1; exact ⟨b.x₀.trans q.1, q.2.trans b.x₁⟩)
  have seen_eq : ∀ P ∈ T.parts, ∀ {i σ}, ((upOf A P t).view.term i).val = some σ → seen W P.G.I τ D σ.box.X₀ σ.box.C₁ = seen W G.I τ D σ.box.X₀ σ.box.C₁ := fun P m {i σ} w => by
    have b := (((H P m).term i).2.2 σ w).box.1
    exact (sub P m).seen_ b.x₀ b.c₁
  have hk : ∀ P ∈ T.parts, P.k = (P.G.I.own W τ D).length := fun P m => (h.good P m).1.k
  have hmark := gather_val (A := A) (t := t) hG (fun U => decide (0 < U.k)) Hit (fun P => by rw [up_k]; unfold Hit; simp) GView.marked (fun σ => 0 < seen W G.I τ D σ.box.X₀ σ.box.C₁) (T := T) [] h (hit_shut h)
    (fun P m _ => ⟨(H P m).marked.2.1, fun i => ((H P m).marked.2.2 i).trans (exists_congr fun σ => and_congr_right fun w => by rw [seen_eq P m w])⟩) fun P m n i σ w q => n (by
      rw [← seen_eq P m w] at q
      unfold Hit; rw [hk P m]
      exact q.trans_le (List.length_filter_le _ _))
  obtain ⟨la, a1, a2, a3⟩ := hall
  have all_eq : s.view.all.val = la := by show (s.tree.gatherT _ _ _).val = _; rw [e2, a1, List.append_nil]
  obtain ⟨Pl, g, bx⟩ := forest hG f h hf H
  refine ⟨?_, fun j => ⟨?_, ?_, fun σ w => ?_⟩, fun x z q => ?_, fun j σ w x z a b c => ?_, ?_, fun z z1 z2 => ⟨?_, ?_, fun j => ?_⟩, fun z z1 z2 => ⟨?_, ?_, fun j => ?_⟩, ⟨?_, ?_, fun j => ?_⟩, L.larger ωΩ le_rfl le_rfl le_rfl⟩
  · refine ⟨by rw [all_eq]; exact a2, ?_⟩
    have len := gather_len (t := t) (A := A) GView.all T []
    rw [a1, List.append_nil, List.length_nil, Nat.add_zero] at len
    rw [all_eq, len]
    show (s.tree.gatherT _ _ _).cost ≤ _
    rw [e2, gather_cost (fun _ => true) (fun _ => True) (fun _ => by simp), load_all]
    refine (sum_le (g := fun P => (2 * ω + 3) * (upOf A P t).view.all.val.length) fun P m => ?_).trans ?_
    · have c := (H P m).all.2
      have l := some_term hG h F H P m
      generalize (upOf A P t).view.all.val.length = m at c l ⊢
      have m1 : ω * 1 ≤ ω * m := Nat.mul_le_mul_left _ l
      have m2 : (2 * ω + 3) * m = 2 * (ω * m) + 3 * m := by ring
      rw [Nat.mul_add] at c; rw [m2]; omega
    · rw [sum_mul]
      exact (Nat.mul_le_mul_right _ (by omega : 2 * ω + 3 ≤ Ω)).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  · show (s.tree.termT s.G.sd.n j).cost ≤ _
    unfold UTree.termT
    rw [cost_bind, e2]
    have c := find_cost (A := A) (t := t) (decide (j / 2 % 2 = 1)) (j / 4 % (s.G.sd.n + 1)) f h hf
    have c2 : ∀ U : Option (UPart A), (∀ V, U = some V → ∃ P ∈ T.parts, V = upOf A P t) → (match U with | some U => if U.sus = decide (j % 2 = 1) then U.view.term (j / 4 / (s.G.sd.n + 1)) else pure none | none => pure none : Steps (Option TermView)).cost ≤ ω := fun U hU => by
      cases U with
      | none => exact Nat.zero_le _
      | some V =>
        obtain ⟨P, m, rfl⟩ := hU V rfl
        dsimp only
        split_ifs
        · exact ((H P m).term _).1
        · exact Nat.zero_le _
    have mem : ∀ (T : Tree) c' h' V, ((upT A t T).findT c' h').val = some V → ∃ P ∈ T.parts, V = upOf A P t := by
      intro T
      induction T with
      | leaf P =>
        intro c' h' V q
        change (if _ then some (upOf A P t) else none) = some V at q
        split_ifs at q
        exact ⟨P, List.mem_singleton_self _, (Option.some.inj q).symm⟩
      | cross P lo hi i1 i2 =>
        intro c' h' V q
        change (UTree.findT _ _ (UTree.cross (upOf A P t) (upT A t lo) (upT A t hi))).val = _ at q
        rw [UTree.findT, val_bind] at q
        split_ifs at q
        · exact ⟨P, List.mem_cons_self, (Option.some.inj q).symm⟩
        · obtain ⟨Q, m, z⟩ := i1 _ _ _ q; exact ⟨Q, List.mem_cons_of_mem _ (List.mem_append_left _ m), z⟩
        · obtain ⟨Q, m, z⟩ := i2 _ _ _ q; exact ⟨Q, List.mem_cons_of_mem _ (List.mem_append_right _ m), z⟩
    exact (Nat.add_le_add c (c2 _ fun V hV => mem T _ _ V hV)).trans (by omega)
  · rw [all_eq, a3, Option.ne_none_iff_exists']
    exact exists_congr fun σ => by rw [term]; simp
  · obtain ⟨P, m, i, q, gd⟩ := unit ((term j σ).1 w)
    exact gd.widen hW (sub P m) ωΩ le_rfl le_rfl le_rfl
  · obtain ⟨j, ⟨σ, w, y⟩, un⟩ := pairs_tree hG h F H x z q.1 q.2.1 q.2.2
    exact ⟨j, ⟨σ, (term j σ).2 w, y⟩, fun j' ⟨σ', w', y'⟩ => un j' ⟨σ', (term j' σ').1 w', y'⟩⟩
  · obtain ⟨P, m, i, q, gd⟩ := unit ((term j σ).1 w)
    have b' := gd.box.1; have s' := sub P m
    exact ⟨(s'.2.1.trans b'.x₀).trans a.1, c, (b.2.trans b'.c₁).trans s'.2.2⟩
  · refine ⟨fun j => Pl j.1, ?_, fun j σ w => bx j.1 σ ((term j.1 σ).1 w)⟩
    have T' := (g.tree (js := s.view.all.val) fun j hj => by rw [all_eq] at hj; obtain ⟨σ, w, -⟩ := (a3 j).1 hj; exact ⟨σ, w⟩)
    exact ⟨T'.inside, fun t => (T'.depth t).trans_le (by have : (f + 1) * ω ≤ (f + 1) * (ω * ω + 2 * ω + 3) := Nat.mul_le_mul_left _ (by omega); omega), T'.disjoint, fun s => (T'.few s).trans ωΩ⟩
  · show (s.tree.gatherT _ _ _).cost ≤ _
    rw [e2, gather_cost _ (At z) (fun P => by rw [(upOf_same (A := A) (P := P) (τ := t)).1]; unfold At; simp)]
    refine (load_path z (B := ω + (ω * ω + 1)) f h hf fun P m q => Nat.add_le_add ((H P m).ends z q.1 q.2).1 (Nat.add_le_add_right (view_few (H P m) q.1 q.2).1 1)).1.trans ?_
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) ((Nat.le_add_right _ _).trans hΩ)
  · obtain ⟨js, b1, b2, b3⟩ := hends z
    show (s.tree.gatherT _ _ _).val.Nodup
    rw [e2, b1, List.append_nil]; exact b2
  · obtain ⟨js, b1, b2, b3⟩ := hends z
    show j ∈ (s.tree.gatherT _ _ _).val ↔ _
    rw [e2, b1, List.append_nil, b3]; exact exists_congr fun σ => by rw [term]
  · show (s.tree.gatherT _ _ _).cost ≤ _
    rw [e2, gather_cost _ (At z) (fun P => by rw [(upOf_same (A := A) (P := P) (τ := t)).1]; unfold At; simp)]
    refine (load_path z (B := ω + (ω * ω + 1)) f h hf fun P m q => Nat.add_le_add ((H P m).sites z q.1 q.2).1 (Nat.add_le_add_right (view_few (H P m) q.1 q.2).2 1)).1.trans ?_
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) ((Nat.le_add_right _ _).trans hΩ)
  · obtain ⟨js, b1, b2, b3⟩ := hsites z
    show (s.tree.gatherT _ _ _).val.Nodup
    rw [e2, b1, List.append_nil]; exact b2
  · obtain ⟨js, b1, b2, b3⟩ := hsites z
    show j ∈ (s.tree.gatherT _ _ _).val ↔ _
    rw [e2, b1, List.append_nil, b3]; exact exists_congr fun σ => by rw [term]
  · show (s.tree.gatherT _ _ _).cost ≤ _
    rw [e2, gather_cost _ Hit (fun P => by rw [up_k]; unfold Hit; simp)]
    refine (load_hit (B := ω * ω + 2 * ω + 1) f h hf fun P m q => ?_).trans ?_
    · have c := (H P m).marked.1
      have l := marked_few (H P m)
      rw [← hk P m] at c l
      unfold Hit at q
      generalize P.k = k at *
      have m1 : ω * 1 ≤ ω * k := Nat.mul_le_mul_left _ q
      have m2 : (ω * ω + 2 * ω + 1) * k = k * (ω * ω) + 2 * (ω * k) + k := by ring
      rw [Nat.mul_add] at c; rw [m2]; omega
    · show 1 + (f + 1) * (ω * ω + 2 * ω + 3) * (G.I.own W τ D).length ≤ _
      have := Nat.mul_le_mul_right (G.I.own W τ D).length ((Nat.le_add_right _ _).trans hΩ)
      rw [Nat.mul_add Ω, Nat.mul_one]; exact Nat.add_le_add (hω.trans ωΩ) this
  · obtain ⟨js, b1, b2, b3⟩ := hmark
    show (s.tree.gatherT _ _ _).val.Nodup
    rw [e2, b1, List.append_nil]; exact b2
  · obtain ⟨js, b1, b2, b3⟩ := hmark
    show j ∈ (s.tree.gatherT _ _ _).val ↔ _
    rw [e2, b1, List.append_nil, b3]; exact exists_congr fun σ => by rw [term]

end RangeLIS.Short.Clock
