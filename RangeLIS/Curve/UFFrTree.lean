import RangeLIS.Curve.UFFrKinds

/-!
# The tree of H for the high cells of a group

**Paper:** `lem:regions`.

`node_one`: at one date all high cells at one node belong to one generation.  `node_few`: there are `≲ 1` of them.  `kinds_of`: all of `Kinds`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Comp

open RangeLIS.PaperText.Below (Ev bits NN)

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker} {W : Truth} {r : Script (composeMake T B N A A')} {S κ₀ K w k D s : ℕ} {g : Gen}

/-- The node of a cell in the tree over the labels of the group. -/
abbrev nodeAt (W : Truth) (I : Place) (C : Term) : ℕ × ℤ × ℤ := nodeOf C.dom (bits W.n) 0 I.d I.e

/-- A cell of a cut is in its region. -/
theorem cut_within (h : g.Cut w) {C : Term} (hC : C ∈ g.terms) : C.dom.Within g.dom := by
  have p := h.proper C hC
  have a := h.sub C hC C.dom.r₁ C.dom.c₁ ⟨by unfold Box.Has; unfold Box.Proper at p; omega, p.2.1⟩
  have b := h.sub C hC C.dom.r₂ C.dom.c₂ ⟨by unfold Box.Has; unfold Box.Proper at p; omega, p.2.2⟩
  unfold Box.Owns Box.Has at a b
  unfold Box.Within; omega

theorem span_bits {I : Place} (hI : I.Ok W) : I.e - I.d < 2 ^ bits W.n := by
  have h : NN W.n ≤ 2 ^ bits W.n := Nat.le_pow_clog (by norm_num) _
  unfold NN at h
  have := hI.labels
  have h' : ((W.n : ℕ) : ℤ) < ((2 ^ bits W.n : ℕ) : ℤ) := by exact_mod_cast (by omega : W.n < 2 ^ bits W.n)
  push_cast at h'; omega

/-- **All cells at one node belong to one generation.** -/
theorem node_one {I : Place} (hI : I.Ok W) {M : Meaning} (hd : M.G.d = I.d ∧ M.G.e = I.e) (hG : M.G.Good w) {g' : Gen} (hg : g ∈ M.G.V s) (hg' : g' ∈ M.G.V s) {C C' : Term} (hC : C ∈ g.terms) (hC' : C' ∈ g'.terms)
    (a : C.dom.r₂ ≤ C.dom.c₁) (a' : C'.dom.r₂ ≤ C'.dom.c₁) (e : nodeAt W I C = nodeAt W I C') : g = g' := by
  have fact : ∀ (g : Gen) (C : Term), g ∈ M.G.V s → C ∈ g.terms → C.dom.Proper ∧ C.dom.Within g.dom ∧ I.d ≤ C.dom.r₁ ∧ C.dom.c₂ ≤ I.e := fun g C hg hC => by
    have x := cut_within (hG.cut s g hg) hC
    have y := (hG.proper hg).2
    refine ⟨(hG.cut s g hg).proper C hC, x, ?_⟩
    rw [hd.1, hd.2] at y
    unfold Box.Within tri at y; unfold Box.Within at x; dsimp only at y; omega
  obtain ⟨p1, p2, p3⟩ := fact g C hg hC
  obtain ⟨q1, q2, q3⟩ := fact g' C' hg' hC'
  have P := hG.parts s
  rw [hd.1, hd.2] at P
  obtain ⟨x, j, h1, h2⟩ := node_common (b := C.dom) (b' := C'.dom) ⟨p1.1.1, a, p1.1.2⟩ ⟨q1.1.1, a', q1.1.2⟩ p2 q2 P (List.mem_map_of_mem hg) (List.mem_map_of_mem hg') p3 q3 (span_bits hI) e
  exact hG.same hg hg' h1 h2

/-- In a list of rows where only the row `a` has marked entries. -/
theorem filter_flat {α β : Type} (f : α → List β) (q : β → Bool) (a : α) : ∀ {L : List α}, L.Nodup → (∀ x ∈ L, x ≠ a → ∀ y ∈ f x, q y = false) → ((L.flatMap f).filter q).length ≤ ((f a).filter q).length
  | [], _, _ => Nat.zero_le _
  | x :: L, nd, h => by
    rw [List.nodup_cons] at nd
    rw [List.flatMap_cons, List.filter_append, List.length_append]
    by_cases e : x = a
    · subst e
      have z : (L.flatMap f).filter q = [] := List.filter_eq_nil_iff.2 fun y hy => by
        obtain ⟨x', h1, h2⟩ := List.mem_flatMap.1 hy
        rw [h x' (List.mem_cons_of_mem _ h1) (fun e => nd.1 (e ▸ h1)) y h2]; exact Bool.false_ne_true
      rw [z]; exact le_rfl
    · have z : (f x).filter q = [] := List.filter_eq_nil_iff.2 fun y hy => by rw [h x List.mem_cons_self e y hy]; exact Bool.false_ne_true
      rw [z, List.length_nil, Nat.zero_add]
      exact filter_flat f q a nd.2 fun x' h1 => h x' (List.mem_cons_of_mem _ h1)

/-- The state of a small triangle at its birth. -/
theorem small_birth (X : SmallTool) (I : Place) (q : Plot) : (X.at W I q q.D false).val.2 = (X.build q).val.2.map Prod.snd := by
  unfold SmallTool.at
  rw [lifeT_eq, Place.dated_birth]; rfl

/-- **At most `K` high cells of one generation at one node.** -/
theorem node_few (hc : CutOk B T.cut) (hS : SmallOk B T.small) : ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K₁ K w : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A') (W : Truth) (r : Script (composeMake T B st.N A A')),
    Big B b p st κ₀ K₁ K → Setting B p st κ₀ ((sense T B).of st.N Z Z') W r → Lived W r → (meaning W r).G.Good w →
    ∀ k D, r.Upto k D → ∀ s ≤ r.I.loc W D, ∀ g ∈ (meaning W r).G.V s, ∀ C ∈ g.terms, let kit := GroupSt.terms (r.play W.seed k)
      ((g.terms.filter kit.high).filter fun C' => decide (nodeAt W r.I C' = nodeAt W r.I C)).length ≤ K := by
  obtain ⟨b₁, hc⟩ := few_of hc
  obtain ⟨b₂, hS⟩ := hS
  refine ⟨b₁ + b₂, fun p st κ₀ K₁ K w A A' Z Z' W r hB hs L hG k D hk s hs' g hg C hC => ?_⟩
  by_cases hsm : g.dom.Small
  swap
  · exact ((List.length_filter_le _ _).trans (List.length_filter_le _ _)).trans (hc p st κ₀ K₁ K w A A' Z Z' W r (hB.lower (by omega)) hs L hG s g hg hsm).1
  obtain ⟨P, u, v, shut, h⟩ := L.at_ k D hk s hs' g hg
  obtain ⟨t1, t2, t3⟩ := h.small (h.dom ▸ hsm)
  have q := ((hS p st κ₀ K₁ K W r.I (meaning W r) g _ D v shut (hB.lower (by omega)) hs.truth.1 hs.truth.2 h.living hsm h.dom t1 fun C hC => zero_of L hg hC hsm).1 t2)
  set Lb := (T.small.build (plotOf (fxNow st.N W r.I) P u)).val.2 with hLb
  -- the terms with their kinds are the boxes with their states
  have e : g.terms.map (fun C => (C.dom, (GroupSt.terms (r.play W.seed k)).high C)) = Lb.map fun b => (b.1, b.2.isLeft) := by
    refine List.ext_getElem? fun i => ?_
    have ei := congrArg (fun l => l[i]?) t2
    simp only [List.getElem?_map] at ei ⊢
    cases hi : g.terms[i]? with
    | none => rw [hi] at ei; rw [Option.map_none] at ei ⊢; symm at ei ⊢; rw [Option.map_eq_none_iff] at ei ⊢; exact ei
    | some C =>
      rw [hi, Option.map_some] at ei
      obtain ⟨b, hb, eb⟩ := Option.map_eq_some_iff.1 ei.symm
      obtain ⟨c, c1, c2⟩ := t3 i C hi
      obtain ⟨-, x⟩ := q.2.2 i C c hi c1
      obtain ⟨c', d1, d2, -⟩ := x u le_rfl h.living.dates.1.2
      have sb : (T.small.at W r.I (plotOf (fxNow st.N W r.I) P u) u false).val.2 = Lb.map Prod.snd := small_birth T.small r.I (plotOf (fxNow st.N W r.I) P u)
      replace d1 : (T.small.at W r.I (plotOf (fxNow st.N W r.I) P u) u false).val.2[i]? = some c' := d1
      rw [sb, List.getElem?_map] at d1
      have hb' : Lb[i]? = some b := hb
      rw [hb', Option.map_some] at d1 ⊢
      obtain rfl := Option.some.inj d1
      obtain ⟨⟨m1, -⟩, -⟩ := small_kit (r.play W.seed k) c c2
      simp only [h.fx.1] at m1
      replace m1 : (GroupSt.terms (r.play W.seed k)).high C = (T.small.one c W.n (bits W.n)).high C := m1
      have hl : ∀ c : T.small.High ⊕ T.small.Flat, (T.small.one c W.n (bits W.n)).high C = c.isLeft := fun c => by cases c <;> rfl
      rw [Option.map_some, m1, ← d2, hl, eb]
  obtain ⟨i, hi, eC⟩ := List.getElem_of_mem hC
  have len := congrArg List.length e
  rw [List.length_map, List.length_map] at len
  have hi' : i < Lb.length := len ▸ hi
  have ei := congrArg (fun l => l[i]?) e
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.map_some, eC] at ei
  have ed : C.dom = (Lb[i]).1 := congrArg Prod.fst (Option.some.inj ei)
  refine le_trans (le_of_eq ?_) (q.2.1 _ (List.getElem_mem hi'))
  rw [List.filter_filter, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  have f : ∀ x : Box × Bool, (x.2 && decide (nodeOf x.1 (bits W.n) 0 r.I.d r.I.e = nodeOf C.dom (bits W.n) 0 r.I.d r.I.e)) = (fun x : Box × Bool => x.2 && decide (nodeOf x.1 (bits W.n) 0 r.I.d r.I.e = nodeOf C.dom (bits W.n) 0 r.I.d r.I.e)) x := fun _ => rfl
  have cm := congrArg (List.countP fun x : Box × Bool => x.2 && decide (nodeOf x.1 (bits W.n) 0 r.I.d r.I.e = nodeOf C.dom (bits W.n) 0 r.I.d r.I.e)) e
  rw [List.countP_map, List.countP_map] at cm
  rw [← ed]
  refine Eq.trans ?_ cm
  exact List.countP_congr fun x _ => by simp only [Function.comp, Bool.and_comm]

/-- **The kinds in a state**, for the generations born so far. -/
theorem kinds_of (hc : CutOk B T.cut) (hS : SmallOk B T.small) (hH : HighOk B T.high) (hO : LowOk B T.low) : ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K₀ K₁ K w : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A') (W : Truth)
    (r : Script (composeMake T B st.N A A')) (mk : ℕ → List Gen), Big B b p st κ₀ K₁ K → K₀ ≤ K₁ → Kids B p st κ₀ K₀ Z Z' → Setting B p st κ₀ ((sense T B).of st.N Z Z') W r → Lived W r → Logged W r K₁ mk → Told W r K mk →
    ∀ k D, r.Upto k D → Kinds K (meaning W r) (GroupSt.terms (r.play W.seed k)) (r.I.loc W D) := by
  obtain ⟨b₁, hN⟩ := node_few hc hS
  obtain ⟨b₂, hT⟩ := two_of hS hH hO
  refine ⟨b₁ + b₂ + 1, fun p st κ₀ K₀ K₁ K w A A' Z Z' W r mk hB hK kids hs L hL hT' k D hk => ?_⟩
  have hr : Script.Right (A := composeMake T B st.N A A') r ((sense T B).of st.N Z Z') W p.S κ₀ := hs.right
  have hG := hT'.good
  have two := hT p st κ₀ K₀ K₁ K K A A' Z Z' W r (hB.lower (by omega)) hK kids hs L hG k k D D hk hk le_rfl
  have few := hN p st κ₀ K₁ K K A A' Z Z' W r (hB.lower (by omega)) hs L hG k D hk
  refine ⟨fun s hs' g hg C hC hsm => large_of L hr hk hs' hg hC hsm, fun s g hg C hC hsm => zero_of L hg hC hsm, fun s g hg C hC g' hg' C' hC' γ γ' h => tags_of hG hg hC hg' hC' h, fun s g hg => row_of hL hT' hg,
    ⟨fun C => (nodeAt W r.I C).1, fun C => (nodeAt W r.I C).2.1, fun C => (nodeAt W r.I C).2.2⟩, fun s hs' => ?_⟩
  -- a high cell in use
  have fact : ∀ C, C ∈ ((meaning W r).G.V s).flatMap (fun g => g.terms.filter (GroupSt.terms (r.play W.seed k)).high) → ∃ g ∈ (meaning W r).G.V s, C ∈ g.terms ∧ C.dom.r₂ ≤ C.dom.c₁ ∧ C.dom.Proper ∧ r.I.d ≤ C.dom.r₁ ∧ C.dom.c₂ ≤ r.I.e := fun C h => by
    obtain ⟨g, hg, h'⟩ := List.mem_flatMap.1 h
    obtain ⟨hC, hh⟩ := List.mem_filter.1 h'
    refine ⟨g, hg, hC, ?_, (hG.cut s g hg).proper C hC, ?_⟩
    · rcases two s hs' g hg C hC with ⟨-, -, x, -⟩ | ⟨x, -⟩
      · exact x.apart
      · exact absurd (hh.symm.trans x) (by decide)
    · have x := cut_within (hG.cut s g hg) hC
      have y : g.dom.Within (tri r.I.d r.I.e) := (hG.proper hg).2
      unfold Box.Within tri at y; unfold Box.Within at x; dsimp only at y; omega
  intro Lh C hCL
  obtain ⟨g, hg, hC, a, pr, i⟩ := fact C hCL
  have n1 := node_in C.dom (bits W.n) 0 r.I.d r.I.e i.1 i.2
  have hb : bits W.n < K := by
    have h1 := hB.read.1.trans hB.read.2
    have h2 := (hB.lower (show 1 ≤ b₁ + b₂ + 1 by omega)).up
    have h3 := (hB.lower (show 1 ≤ b₁ + b₂ + 1 by omega)).read
    rw [pow_one, pow_one, ← hs.truth.2] at h2
    rw [pow_one, ← hs.truth.2] at h3
    have := one_le_bits W.n
    nlinarith [h3.1.trans h3.2]
  unfold Box.Proper at pr
  obtain ⟨⟨-, n2⟩, ⟨n3, n4⟩, -⟩ := n1
  refine ⟨⟨lt_of_le_of_lt n2 (by omega), ⟨n3, pr.2.2.trans n4⟩, n3.trans pr.2.1, n4⟩, fun C' hCL' e => ?_, ?_⟩
  · obtain ⟨g', hg', hC', a', pr', i'⟩ := fact C' hCL'
    rcases node_apart C.dom C'.dom (bits W.n) 0 r.I.d r.I.e i i' e with x | x | x
    · exact .inl ⟨congrArg (fun o => o.2.1) x, congrArg (fun o => o.2.2) x⟩
    · exact .inr (.inl x)
    · exact .inr (.inr x)
  · have ne : ∀ C', decide ((nodeAt W r.I C').1 = (nodeAt W r.I C).1 ∧ (nodeAt W r.I C').2.1 = (nodeAt W r.I C).2.1 ∧ (nodeAt W r.I C').2.2 = (nodeAt W r.I C).2.2) = decide (nodeAt W r.I C' = nodeAt W r.I C) := fun C' =>
      decide_eq_decide.2 ⟨fun h => Prod.ext h.1 (Prod.ext h.2.1 h.2.2), fun h => by rw [h]; exact ⟨rfl, rfl, rfl⟩⟩
    simp only [ne]
    refine (filter_flat _ _ g (hG.nodup s) fun g' hg' hne C' hC' => ?_).trans (few s hs' g hg C hC)
    refine decide_eq_false fun e => hne ?_
    obtain ⟨g'', hg'', hC'', a', -⟩ := fact C' (List.mem_flatMap.2 ⟨g', hg', hC'⟩)
    exact node_one hs.right.place (M := meaning W r) ⟨rfl, rfl⟩ hG hg' hg (List.mem_filter.1 hC').1 hC a' a e

end RangeLIS.Curve.Ind.Comp
