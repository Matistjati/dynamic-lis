import RangeLIS.Short.GroupHighEdge

/-!
# Short proof: one high term, **`highT_spec`**

**Paper:** `lem:group-points`: "If it is high, then most layers are used and hit `(x,z)`, and they give the value, `x` and the first contact. … The layers whose value and site are these report their pivot."
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Short.Pass
open OldRow (Old Req)

/-- **The best answer of all layers.** -/
theorem best_iff {δ : Type} {c : δ → Option (ℤ × ℤ × ℤ)} : ∀ {X : List δ}, (X.foldr (fun x r => bestF (c x) r) none = none ↔ ∀ x ∈ X, c x = none) ∧
    ∀ s, X.foldr (fun x r => bestF (c x) r) none = some s → (∃ x ∈ X, ∃ u, c x = some u ∧ (u.1, u.2.1) = s) ∧ ∀ x ∈ X, ∀ u, c x = some u → u.1 < s.1 ∨ (u.1 = s.1 ∧ s.2 ≤ u.2.1)
  | [] => by simp
  | x :: X => by
    obtain ⟨h1, h2⟩ := best_iff (c := c) (X := X)
    rw [List.foldr_cons]
    cases ex : c x with
    | none =>
      have e : ∀ r : Option (ℤ × ℤ), bestF none r = r := fun r => rfl
      rw [e]
      simp only [List.mem_cons, forall_eq_or_imp, ex, true_and, h1, exists_eq_or_imp, reduceCtorEq, false_and, exists_false, false_or, false_implies, implies_true]
      exact h2
    | some u =>
      cases er : X.foldr (fun x r => bestF (c x) r) none with
      | none =>
        have no := h1.1 er
        simp only [bestF, List.mem_cons, forall_eq_or_imp, ex, reduceCtorEq, false_and, false_iff, not_false_eq_true, true_and, Option.some.injEq]
        rintro s rfl
        exact ⟨⟨x, Or.inl rfl, u, ex, rfl⟩, fun v hv => by subst hv; simp, fun y hy v hv => by rw [no y hy] at hv; cases hv⟩
      | some s =>
        obtain ⟨⟨y, hy, v, hv, e⟩, h3⟩ := h2 s er
        simp only [bestF, List.mem_cons, forall_eq_or_imp, ex, reduceCtorEq, false_and, iff_false]
        refine ⟨by split_ifs <;> simp, fun s' hs => ?_⟩
        split_ifs at hs with k <;> obtain rfl := Option.some.inj hs
        · refine ⟨⟨x, Or.inl rfl, u, ex, rfl⟩, fun v hv => by obtain rfl := Option.some.inj hv; simp, fun y hy v hv => ?_⟩
          have := h3 y hy v hv
          simp only; omega
        · exact ⟨⟨y, Or.inr hy, v, hv, e⟩, fun v hv => by obtain rfl := Option.some.inj hv; omega, fun y hy v hv => h3 y hy v hv⟩

theorem rep_fold {δ : Type} (c : δ → Option (ℤ × ℤ × ℤ)) (s : Option (ℤ × ℤ)) : ∀ X : List δ, X.foldr (fun x r => repF (c x) r) (s, []) = (s, X.map fun x => told (c x) s)
  | [] => rfl
  | x :: X => by rw [List.foldr_cons, rep_fold c s X]; rfl

/-- **What a term says of a pair is right.**  `Use q`: the layer `q` is used; for an ordinary term `Q = 0`. -/
structure AnsOk (G : Group) (t : Term) {Q : ℕ} (l : Fin Q → Layer) (i z : ℤ) (Use : Fin Q → Prop) (r : TAns) : Prop where
  len : r.2.length = Q
  /-- "No value is larger than `F^f_i(z)`", and a site with this value is at least `x` -/
  le : ∀ s, r.1 = some s → t.Site s.2 ∧ ∀ x, G.SiteOf i z x → s.1 ≤ G.val i z ∧ (s.1 = G.val i z → x ≤ s.2)
  /-- the term of the pair: value, site, and exactly the layers that are used and hit report, their first contact -/
  hit : ∀ x, G.SiteOf i z x → t.Site x → (∃ q, Use q ∧ (l q).Hits G.T x z) → r.1 = some (G.val i z, x) ∧
    ∀ q : Fin Q, ((∃ p, r.2[q.1]? = some (some p)) ↔ Use q ∧ (l q).Hits G.T x z) ∧ ∀ p, r.2[q.1]? = some (some p) → (l q).First G.T x z p

section
variable {τ : Type} {Q : ℕ} {K : Fin Q → LayDesk τ} {t : Term} {Go G : Group} {a b : ℤ} {nF nT : ℕ} {lo l : Fin Q → Layer} {κ φ ρ w M : ℕ} {First : ℕ → ℤ → ℤ → ℤ → Prop}

/-- From the layers to the term. -/
theorem ans_of_layers (H : HighSit K t Go G a b nF nT lo l κ φ ρ w M) {v : Visit} (g : v.Ok t Go G a b First) {Use : Fin Q → Prop} {u : Fin Q → Option (ℤ × ℤ × ℤ)}
    (h : ∀ q, (∀ y, u q = some y → (∃ pm pp, 1 ≤ (l q).W ∧ EdgeLow (l q) t G.T (v.lo.map trip) pm ∧ EdgeHigh (l q) t G.T (v.up.map trip) pp) ∧ LayRight t G.F (l q) v.i v.z y) ∧ (u q ≠ none ↔ 1 ≤ (l q).W ∧ Use q)) :
    let s := (List.finRange Q).foldr (fun q r => bestF (u q) r) none
    AnsOk G t l v.i v.z Use (s, (List.finRange Q).map fun q => told (u q) s) := by
  intro s
  have F : ∀ q y, u q = some y → ∀ x, G.SiteOf v.i v.z x → (y.1 ≤ G.val v.i v.z ∧ (y.1 = G.val v.i v.z → x ≤ y.2.1) ∧ (y.1 = G.val v.i v.z ∧ y.2.1 = x ↔ t.Site x ∧ (l q).Hits G.T x v.z) ∧ (y.1 = G.val v.i v.z ∧ y.2.1 = x → (l q).First G.T x v.z y.2.2)) := fun q y hy x hx => by
    obtain ⟨⟨pm, pp, W1, e1, e2⟩, r⟩ := (h q).1 y hy
    exact lay_facts H.ok H.inn (H.lay q).okN W1 ⟨H.names.1, H.names.2.2⟩ g e1 e2 r hx
  obtain ⟨b1, b2⟩ := best_iff (c := u) (X := List.finRange Q)
  refine ⟨by simp, fun s' hs => ?_, fun x hx sx ⟨q₀, k1, k2⟩ => ?_⟩
  · obtain ⟨⟨q, -, y, hy, e⟩, -⟩ := b2 s' hs
    subst e
    exact ⟨((h q).1 y hy).2.2.1.1, fun x hx => ⟨(F q y hy x hx).1, (F q y hy x hx).2.1⟩⟩
  · have W0 : 1 ≤ (l q₀).W := by obtain ⟨p, hp⟩ := k2; have := hp.1; omega
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 ((h q₀).2.2 ⟨W0, k1⟩)
    have f0 := (F q₀ y hy x hx).2.2.1.2 ⟨sx, k2⟩
    have es : s = some (G.val v.i v.z, x) := by
      cases hs : s with
      | none => have := b1.1 hs q₀ (List.mem_finRange _); rw [hy] at this; cases this
      | some s' =>
        obtain ⟨⟨q, -, y', hy', e⟩, h3⟩ := b2 s' hs
        have c := h3 q₀ (List.mem_finRange _) y hy
        subst e
        have f := F q y' hy' x hx
        have f1 := f.1; have f2 := f.2.1
        simp only at c
        have e1 : y'.1 = G.val v.i v.z := by omega
        have := f2 e1
        congr 1
        exact Prod.ext e1 (by simp only; omega)
    refine ⟨es, fun q => ?_⟩
    have get : ((List.finRange Q).map fun q => told (u q) s)[q.1]? = some (told (u q) s) := by simp
    simp only [get, Option.some.injEq]
    simp only [es]
    cases hq : u q with
    | none =>
      simp only [told, reduceCtorEq, exists_false, false_iff, false_implies, implies_true, and_true]
      rintro ⟨c1, p, hp⟩
      exact (h q).2.2 ⟨by have := hp.1; omega, c1⟩ hq
    | some y' =>
      have f := F q y' hq x hx
      have us := (h q).2.1 (by rw [hq]; simp)
      simp only [told]
      split_ifs with c
      · simp only [Option.some.injEq, exists_eq', true_iff, forall_eq']
        exact ⟨⟨us.2, (f.2.2.1.1 c).2⟩, f.2.2.2 c⟩
      · simp only [reduceCtorEq, exists_false, false_iff, false_implies, implies_true, and_true]
        exact fun c' => c (f.2.2.1.2 ⟨sx, c'.2⟩)

/-- The questions to one layer are right, and they are asked if the layer is used. -/
theorem mkReq_spec (H : HighSit K t Go G a b nF nT lo l κ φ ρ w M) (hF : ∀ (q : Fin Q) x z p, First q x z p → (l q).First G.T x z p) {v : Visit} (g : v.Ok t Go G a b First) (q : Fin Q) {m0 m1 : Option ℤ} {c0 c1 : Option (ℤ × ℤ)}
    (h0 : ∀ p, hitF c0 m0 = some p ↔ (l q).First G.T v.xl t.C₀ p) (h1 : ∀ p, hitF c1 m1 = some p ↔ (l q).First G.T v.xh t.C₁ p) :
    (∀ r, mkReq t (K q) (v, m0, m1) (c0, c1) = some r → (1 ≤ (l q).W ∧ EdgeLow (l q) t G.T (v.lo.map trip) r.pm ∧ EdgeHigh (l q) t G.T (v.up.map trip) r.pp) ∧ r.Ok t a b Go.F G.F (l q) ∧ r.i = v.i ∧ r.z = v.z ∧ r.lo = v.xl ∧ r.hi = v.xh ∧ r.runs = v.runs) ∧
      (mkReq t (K q) (v, m0, m1) (c0, c1) ≠ none ↔ 1 ≤ (l q).W ∧ loU (l q) G.T t v q ∧ upU (l q) G.T t v q) := by
  obtain ⟨a1, a2⟩ := edgeLo_spec H hF g q h0
  obtain ⟨b1, b2⟩ := edgeHi_spec H hF g q h1
  have eW := (H.lay q).W.2
  unfold mkReq
  rw [H.num q, eW]
  by_cases W : (l q).W < 1
  · rw [if_pos W]; simp; omega
  · rw [if_neg W, ← a2, ← b2]
    have W1 : 1 ≤ (l q).W := by omega
    cases e1 : edgeLo t v q m0 c0 with
    | none => simp
    | some pm =>
      cases e2 : edgeHi t (l q).W v q m1 c1 with
      | none => simp
      | some pp =>
        refine ⟨fun r hr => ?_, by simp [W1]⟩
        obtain rfl := Option.some.inj hr
        have i1 := a1 pm e1; have i2 := b1 pp e2
        have hi : G.i₀ ≤ v.i ∧ v.i ≤ G.i₁ := ⟨H.names.1.trans g.name.1, g.name.2.trans H.names.2.2⟩
        have ok := (H.lay q).okN
        obtain ⟨c1, c2, c3, -⟩ := contacts_le H.ok ok g.fin g.lo g.up W1 i1 i2
        obtain ⟨s, hs⟩ := g.meets
        have cs := cut_iff.2 hs
        refine ⟨⟨W1, i1, i2⟩, ⟨g.name, g.fin, ?_, ⟨c2, c1, c3⟩, g.runs, fun p p1 p2 y hy => ?_, fun p hp => contacts_pivot H.ok H.inn ok hi.1 hi.2 g.fin g.lo g.up g.meets i1 i2 hp⟩, rfl, rfl, rfl, rfl, rfl⟩
        · simp only [g.cut.1, g.cut.2]
          exact ⟨(cut_iff.1 ⟨le_rfl, cs.1.trans cs.2⟩).1.1, cs.1.trans cs.2, (cut_iff.1 ⟨cs.1.trans cs.2, le_rfl⟩).1.2⟩
        · simp only [g.cut.1, g.cut.2]
          exact cut_iff.2 ⟨hy.1, contacts_site H.ok H.inn ok hi.1 hi.2 g.fin g.lo g.up g.meets i1 i2 (c2.trans p1) (p2.trans c3) p1 p2 hy⟩

/-- Two pairs in order. -/
theorem visits_before (hG : G.Ok) {l : Layer} (ok : l.Ok t G.T) {v v' : Visit} (g : v.Ok t Go G a b First) (g' : v'.Ok t Go G a b First) (h : v.Before v') :
    v.xh ≤ v'.xl ∧ ∀ pp pm, EdgeHigh l t G.T (v.up.map trip) pp → EdgeLow l t G.T (v'.lo.map trip) pm → pp ≤ pm := by
  obtain ⟨-, -, r, hr, r', hr', e1, e2⟩ := h
  have hr : v.up = some r := hr
  have hr' : v'.lo = some r' := hr'
  have u := g.up; have lo := g'.lo; have m := g.meets; have m' := g'.meets
  rw [g.cut.2, g'.cut.1]
  rw [hr] at u m ⊢; rw [hr'] at lo m' ⊢
  simp only [Option.map_some] at u m lo m' ⊢
  obtain ⟨s1, s2, s3⟩ := u _ rfl
  obtain ⟨t1, t2, t3⟩ := lo _ rfl
  obtain ⟨x, x1, x2⟩ := m
  obtain ⟨y, y1, y2⟩ := m'
  have B : Pass.Between G (trip r) (trip r') := ⟨s1, t1, e1, e2⟩
  have M1 : ∃ a, t.Site a ∧ a ≤ (trip r).2.2 := ⟨x, x1, x2.2 _ rfl⟩
  have M2 : ∃ a, t.Site a ∧ (trip r').2.2 ≤ a := ⟨y, y1, y2.1 _ rfl⟩
  exact ⟨((rows_ordered hG B).2 M1 M2).1, fun pp pm hp hm => pivots_ordered hG ok B g.fin g'.fin s3 t3 M1 M2 hp hm⟩

end

end RangeLIS.Short.Grp
