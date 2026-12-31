import RangeLIS.Short.GroupBoxLayer
import RangeLIS.Short.GroupKeys

/-!
# Short proof: lem:group-boxes, one layer for a list of boxes

"All helpers are asked for ordered lists."  `layB_spec`: for each box the work of the layer, if it has reported at both corners; the jobs without an answer of a helper are at most the flags of this helper.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Box Ordered full)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Short.Pass
open OldRow (Old)

theorem boxIn {b : Box} {i₀ i₁ c d : ℤ} (ne : b.r₁ ≤ b.r₂ ∧ b.c₁ ≤ b.c₂) (h1 : i₀ ≤ b.r₁ ∧ b.r₂ ≤ i₁) (h2 : c ≤ b.c₁ ∧ b.c₂ ≤ d) : b.In (full i₀ i₁ c d) :=
  ⟨ne, fun p j h => RangeLIS.Curve.feas_full.2 ⟨⟨h1.1.trans h.1.1, h.1.2.trans h1.2⟩, h2.1.trans h.2.1, h.2.2.trans h2.2⟩⟩

theorem three {α β : Type} {R S : α → Option ℤ → Prop} {T : α → β → Prop} {g : α × Option ℤ × Option ℤ → β} {pA pC : β → Bool} (h : ∀ e a c, R e a → S e c → T e (g (e, a, c)) ∧ (pA (g (e, a, c)) = true → a.isNone = true) ∧ (pC (g (e, a, c)) = true → c.isNone = true)) {E : List α} {A : List (Option ℤ)} (hA : List.Forall₂ R E A) :
    ∀ {C : List (Option ℤ)}, List.Forall₂ S E C → let O := (List.zipWith Prod.mk E (List.zipWith Prod.mk A C)).map g
      List.Forall₂ T E O ∧ O.countP pA ≤ A.countP Option.isNone ∧ O.countP pC ≤ C.countP Option.isNone := by
  induction hA with
  | nil => intro C hC; cases hC; simp
  | @cons e a E A ha _ ih =>
    intro C hC
    cases hC with
    | @cons _ c _ C hc hC =>
      obtain ⟨i1, i2, i3⟩ := ih hC
      obtain ⟨h1, h2, h3⟩ := h e a c ha hc
      simp only [List.zipWith_cons_cons, List.map_cons, List.countP_cons]
      refine ⟨List.Forall₂.cons h1 i1, Nat.add_le_add i2 ?_, Nat.add_le_add i3 ?_⟩
      · by_cases k : pA (g (e, a, c)) = true
        · rw [if_pos k, if_pos (h2 k)]
        · rw [if_neg k]; exact Nat.zero_le _
      · by_cases k : pC (g (e, a, c)) = true
        · rw [if_pos k, if_pos (h3 k)]
        · rw [if_neg k]; exact Nat.zero_le _

theorem three_all {α : Type} {R S : α → Option ℤ → Prop} {Q : α × Option ℤ × Option ℤ → Prop} (h : ∀ e a c, R e a → S e c → Q (e, a, c)) {E : List α} {A : List (Option ℤ)} (hA : List.Forall₂ R E A) :
    ∀ {C : List (Option ℤ)}, List.Forall₂ S E C → ∀ x ∈ List.zipWith Prod.mk E (List.zipWith Prod.mk A C), Q x := by
  induction hA with
  | nil => intro C hC; cases hC; simp
  | @cons e a E A ha _ ih =>
    intro C hC
    cases hC with
    | @cons _ c _ C hc hC =>
      intro x hx
      simp only [List.zipWith_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h e a c ha hc
      · exact ih hC x hx

theorem back_count {α β : Type} (p : β → Bool) : ∀ (U : List (Option α)) (B : List β), (backT U B).val.countP (fun o => o.any p) ≤ B.countP p
  | [], B => by simp [backT]
  | none :: U, B => by
    simp only [backT, val_bind, val_pure, List.countP_cons]
    simpa using back_count p U B
  | some _ :: U, [] => by simp [backT]
  | some _ :: U, b :: B => by
    simp only [backT, val_bind, val_pure, List.countP_cons, Option.any_some]
    exact Nat.add_le_add_right (back_count p U B) _

theorem opt_count {α β : Type} (p : β → Bool) (f : List α → Steps (List β)) (U : List (Option α)) {m : ℕ} (h : there U ≠ [] → (f (there U)).val.countP p ≤ m) : (optT f U).val.countP (fun o => o.any p) ≤ m := by
  unfold optT
  simp only [val_bind, (someT_spec U).1]
  cases e : there U with
  | nil => simp only [val_mapL]; rw [List.countP_map]; exact (List.countP_eq_zero.2 fun x _ => by simp).le.trans (Nat.zero_le _)
  | cons x X =>
    simp only [val_bind]
    rw [← e]
    exact (back_count p U _).trans (h (by rw [e]; simp))

section
variable {τ : Type} {K : LayDesk τ} {t : Term} {Go G : Group} {nF nT : ℕ} {lo l : Layer} {κ φ ρ : ℕ} {a₀ b₀ : ℤ}

/-- **The work of one layer for one box is right.** -/
def JobOk (K : LayDesk τ) (t : Term) (Go G : Group) (lo l : Layer) (e : Pre × ℤ × ℤ) (o : Job × Option ℤ) : Prop :=
  o.1.Good t Go.F G.T lo l e.1.q.B e.1.q.fst.x e.1.q.lst.x ∧ o.2 = o.1.ret t Go.F G.F lo l e.1.q.B e.1.q.fst.x e.1.q.lst.x e.1.q.ξ₁

/-- A box for one layer that has reported at both corners. -/
def Two' (t : Term) (Go G : Group) (l : Layer) (a₀ b₀ : ℤ) (e : Pre × ℤ × ℤ) : Prop :=
  PreOk Go G t e.1 ∧ (a₀ ≤ e.1.q.B.r₁ ∧ e.1.q.B.r₂ ≤ b₀) ∧ l.First G.T e.1.q.fst.x e.1.q.B.c₁ e.2.1 ∧ l.First G.T e.1.q.lst.x e.1.q.B.c₂ e.2.2

/-- The order of two boxes. -/
def After (p p' : Pre) : Prop := p.q.B.r₂ ≤ p'.q.B.r₁ ∧ p.q.B.c₂ ≤ p'.q.B.c₁

theorem pre_le {p : Pre} (h : PreOk Go G t p) : p.q.fst.x ≤ p.q.lst.x := by
  obtain ⟨U, -, -⟩ := h
  exact lbest_mono U.ok'.famF U.ok'.ordT U.names.1 U.ne.1 U.names.2 (U.term.c₀.trans U.ends.1) U.ne.2 (U.ends.2.trans U.term.c₁) U.site₁ U.site₂

theorem pre_after {p p' : Pre} (h : PreOk Go G t p) (h' : PreOk Go G t p') (o : After p p') : p.q.lst.x ≤ p'.q.fst.x := by
  obtain ⟨U, -, -⟩ := h
  obtain ⟨U', -, -⟩ := h'
  exact lbest_mono U.ok'.famF U.ok'.ordT (U.names.1.trans U.ne.1) o.1 (U'.ne.1.trans U'.names.2) (U.term.c₀.trans (U.ends.1.trans U.ne.2)) o.2 (U'.ne.2.trans (U'.ends.2.trans U'.term.c₁)) U.site₂ U'.site₁

theorem coreT_spec (S : LaySit K t a₀ b₀ nF nT Go.F G.F Go.T G.T lo l κ φ ρ) {E : List (Pre × ℤ × ℤ)} (h : ∀ e ∈ E, Two' t Go G l a₀ b₀ e) (o : E.Pairwise fun e e' => After e.1 e'.1) :
    let r := coreT K E
    List.Forall₂ (JobOk K t Go G lo l) E r.val ∧ r.val.countP (fun o => o.1.ansA.isNone) ≤ φ ∧ r.val.countP (fun o => o.1.ansC.isNone) ≤ φ ∧ r.cost ≤ 14 * κ * (E.length + 1) + 2 * ρ + 5 * E.length + 5 := by
  have oA : Ordered (E.map fun e => (⟨e.1.q.fst.x, e.1.q.lst.x, e.2.1, e.2.2⟩ : Box)) := List.pairwise_map.2 (o.imp_of_mem fun {e e'} he he' ho => by
    obtain ⟨h1, -, -, h4⟩ := h e he
    obtain ⟨h1', -, h3', -⟩ := h e' he'
    have x := pre_after h1 h1' ho
    exact ⟨x, contact_order S.okN h1.1.inX.2 h1'.1.inX.1 x ⟨h1.1.ends.1.trans h1.1.ne.2, h1.1.ends.2⟩ ⟨h1'.1.ends.1, h1'.1.ne.2.trans h1'.1.ends.2⟩ ho.2 h4 h3'⟩)
  have pp : ∀ e ∈ E, e.2.1 ≤ e.2.2 := fun e he => by
    obtain ⟨h1, -, h3, h4⟩ := h e he
    exact contact_order S.okN h1.1.inX.1 h1.1.inX.2 (pre_le h1) ⟨h1.1.ends.1, h1.1.ne.2.trans h1.1.ends.2⟩ ⟨h1.1.ends.1.trans h1.1.ne.2, h1.1.ends.2⟩ h1.1.ne.2 h3 h4
  have oC : Ordered (E.map fun e => (⟨e.2.1, e.2.2, e.1.q.B.c₁, e.1.q.B.c₂⟩ : Box)) := List.pairwise_map.2 ((List.pairwise_map.1 oA).imp₂ (fun _ _ x y => ⟨x.2, y.2⟩) o)
  have iA : ∀ c ∈ E.map (fun e => (⟨e.1.q.fst.x, e.1.q.lst.x, e.2.1, e.2.2⟩ : Box)), c.In (full t.X₀ t.X₁ 1 l.W) := fun c hc => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
    obtain ⟨h1, -, h3, h4⟩ := h e he
    exact boxIn ⟨pre_le h1, pp e he⟩ ⟨h1.1.inX.1.1, h1.1.inX.2.2⟩ ⟨h3.1.1.1, h4.1.1.2⟩
  have iC : ∀ c ∈ E.map (fun e => (⟨e.2.1, e.2.2, e.1.q.B.c₁, e.1.q.B.c₂⟩ : Box)), c.In (full 1 l.W t.C₀ t.C₁) := fun c hc => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
    obtain ⟨h1, -, h3, h4⟩ := h e he
    exact boxIn ⟨pp e he, h1.1.ne.2⟩ ⟨h3.1.1.1, h4.1.1.2⟩ h1.1.ends
  obtain ⟨a1, a2, a3⟩ := S.qa.test _ iA oA
  obtain ⟨c1, c2, c3⟩ := S.qc.test _ iC oC
  rw [List.length_map] at a3 c3
  intro r
  have a1' := List.forall₂_map_left_iff.1 a1
  have c1' := List.forall₂_map_left_iff.1 c1
  have mem : ∀ {α β : Type} {R : α → β → Prop} {L : List α} {B : List β}, List.Forall₂ R L B → List.Forall₂ (fun x y => x ∈ L ∧ R x y) L B := fun {_ _ R L B} hh => forall_imp_mem hh fun x hx _ hr => ⟨hx, hr⟩
  obtain ⟨t1, t2, t3⟩ := three (T := fun e o => JobOk K t Go G lo l e o) (g := fun x => (finT K x).val) (pA := fun o => o.1.ansA.isNone) (pC := fun o => o.1.ansC.isNone) (fun e a c ⟨he, ha⟩ ⟨_, hc⟩ => by
    obtain ⟨h1, h2, h3, h4⟩ := h e he
    obtain ⟨f1, ⟨f2, f3⟩, f4, -⟩ := finT_spec S h1 h2 h3 h4 (a := a) (c := c) (fun v hv x p hx hp => ha v hv x p ⟨hx, hp⟩) (fun v hv p z hp hz => hc v hv p z ⟨hp, hz⟩)
    exact ⟨⟨f1, f4⟩, fun k => by rw [← f2]; exact k, fun k => by rw [← f3]; exact k⟩) (mem a1') (mem c1')
  have cost1 : ∀ x ∈ List.zipWith Prod.mk E (List.zipWith Prod.mk (K.qa.test (E.map fun e => (⟨e.1.q.fst.x, e.1.q.lst.x, e.2.1, e.2.2⟩ : Box))).val (K.qc.test (E.map fun e => (⟨e.2.1, e.2.2, e.1.q.B.c₁, e.1.q.B.c₂⟩ : Box))).val), (finT K x).cost ≤ 12 * κ := three_all (fun e a c ⟨he, ha⟩ ⟨_, hc⟩ => by
      obtain ⟨h1, h2, h3, h4⟩ := h e he
      exact (finT_spec S h1 h2 h3 h4 (a := a) (c := c) (fun v hv x p hx hp => ha v hv x p ⟨hx, hp⟩) (fun v hv p z hp hz => hc v hv p z ⟨hp, hz⟩)).2.2.2) (mem a1') (mem c1')
  have co := cost_traverseL_le _ _ _ cost1
  obtain ⟨z1, z2⟩ := zipT_spec Prod.mk (K.qa.test (E.map fun e => (⟨e.1.q.fst.x, e.1.q.lst.x, e.2.1, e.2.2⟩ : Box))).val (K.qc.test (E.map fun e => (⟨e.2.1, e.2.2, e.1.q.B.c₁, e.1.q.B.c₂⟩ : Box))).val
  obtain ⟨y1, y2⟩ := zipT_spec Prod.mk E (zipT Prod.mk (K.qa.test (E.map fun e => (⟨e.1.q.fst.x, e.1.q.lst.x, e.2.1, e.2.2⟩ : Box))).val (K.qc.test (E.map fun e => (⟨e.2.1, e.2.2, e.1.q.B.c₁, e.1.q.B.c₂⟩ : Box))).val).val
  rw [z1] at y1 y2
  have hr : r = coreT K E := rfl
  unfold coreT at hr
  rw [hr]
  simp only [val_bind, cost_bind, val_mapL, cost_mapL, val_traverseL, y1, z1]
  refine ⟨t1, t2.trans a2, t3.trans c2, ?_⟩
  skip
  have la : (K.qa.test (E.map fun e => (⟨e.1.q.fst.x, e.1.q.lst.x, e.2.1, e.2.2⟩ : Box))).val.length = E.length := by rw [← a1.length_eq, List.length_map]
  rw [la] at z2
  have lz : (List.zipWith Prod.mk E (List.zipWith Prod.mk (K.qa.test (E.map fun e => (⟨e.1.q.fst.x, e.1.q.lst.x, e.2.1, e.2.2⟩ : Box))).val (K.qc.test (E.map fun e => (⟨e.2.1, e.2.2, e.1.q.B.c₁, e.1.q.B.c₂⟩ : Box))).val)).length ≤ E.length := by rw [List.length_zipWith]; exact min_le_left _ _
  have lz' := Nat.mul_le_mul_left (12 * κ + 1) lz
  have e1 : (12 * κ + 1) * E.length = 12 * (κ * E.length) + E.length := by ring
  have e2 : κ * (E.length + 1) = κ * E.length + κ := by ring
  have e3 : 14 * κ * (E.length + 1) = 14 * (κ * E.length) + 14 * κ := by ring
  rw [e2] at a3 c3
  omega

end

end RangeLIS.Short.Grp
