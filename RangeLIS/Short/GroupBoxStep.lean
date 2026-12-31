import RangeLIS.Short.GroupTerm
import RangeLIS.Short.VoteBoxes
import RangeLIS.Short.KindBase

/-!
# Short proof: lem:group-boxes, the situation `At` as a `GroupStep`

* `stepOf`: the group at the save and now, with its marked terms and their layers; `m = ηQ` for the `Q` layers of a term.
* `step_ok`, `step_changes`: the hypotheses of `lem_group_boxes`.
* `step_marked`: where `T_f` has changed, the pair is in a marked term.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot Path Box)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Short.Pass

/-- The marked terms. -/
abbrev Mk (G : GView) := {j : ℕ // j ∈ G.marked.val}

instance : Inhabited TermView := ⟨⟨⟨0, 0, 0, 0⟩, true, .high [], [], 0, 0⟩⟩

def tvOf (G : GView) (j : ℕ) : TermView := (G.term j).val.getD default

/-- The layers of a term; none for an ordinary one. -/
def lays (t : TermView) : List LayerView := match t.body with
  | .ord _ => []
  | .high ls => ls

def High (G : GView) (t : Mk G) : Prop := ∃ ls, (tvOf G t.1).body = .high ls

theorem high_lays {t : TermView} {ls : List LayerView} (h : t.body = .high ls) : t.body = .high (lays t) ∧ lays t = ls := by
  have : lays t = ls := by unfold lays; rw [h]
  exact ⟨by rw [this, h], this⟩

theorem tree_comp {ι ι' : Type} [Fintype ι] [Fintype ι'] {P : ι → Placed} {δ c : ℕ} (T : Tree P δ c) (g : ι' → ι) (hg : Function.Injective g) : Tree (fun x => P (g x)) δ c := by
  classical
  refine ⟨fun t => T.inside _, fun t => T.depth _, fun s t => T.disjoint _ _, fun s => ?_⟩
  refine le_trans ?_ (T.few (g s))
  rw [← Finset.card_image_of_injective _ hg]
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
  simpa using ht

/-- **Without an event between `x` and `z` the entry `(x,z)` stays.** -/
theorem trans_calm {b : ℕ} {W : Truth} (hW : W.Ok b) {I : Place} {u D : ℕ} (h : u ≤ D) {x z : ℤ} (hx : I.d ≤ x) (hz : z ≤ I.e) (no : seen W I u D x z = 0) : transAt W I D x z = transAt W I u x z := by
  set J : Place := ⟨I.g, I.a, I.b, x, z, I.D₀⟩ with hJ
  have mem : ∀ D c, c ∈ J.pop W D ↔ c ∈ I.pop W D ∧ x < c.2 ∧ c.2 ≤ z := fun D c => by
    rw [Curve.Ind.Logs.mem_pop, Curve.Ind.Logs.mem_pop]
    change (c ∈ I.file W D ∧ (I.a < c.1 ∧ c.1 ≤ I.b) ∧ x < c.2 ∧ c.2 ≤ z) ↔ _
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨⟨a, b, by omega, by omega⟩, c⟩
    · rintro ⟨⟨a, b, -⟩, c⟩; exact ⟨a, b, c⟩
  have span : ∀ D, transAt W J D x z = transAt W I D x z := fun D => by
    unfold transAt transfer
    congr 1
    rw [score_self' hW _ _ (I := I)]
    refine score_pop hW (Curve.Ind.Tall.pop_single hW I D) fun c c1 c2 => ?_
    rw [mem]
    exact and_iff_left ⟨c1.2, c2.2⟩
  have own : J.own W u D = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun v hv => ?_
    unfold Place.own at hv
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hv
    obtain ⟨b1, b2, a1, a2⟩ := of_decide_eq_true h2
    change x < v.c.2 at a1; change v.c.2 ≤ z at a2
    have m : v ∈ I.own W u D := by
      unfold Place.own; exact List.mem_filter.2 ⟨h1, decide_eq_true ⟨b1, b2, by omega, by omega⟩⟩
    unfold seen at no
    exact List.filter_eq_nil_iff.1 (List.length_eq_zero_iff.1 no) v m (decide_eq_true ⟨a1, a2⟩)
  have dt := dates_own (I := J) hW h
  rw [own] at dt
  have e : ptsOf W J u = ptsOf W J D := by
    revert dt
    generalize ptsOf W J u = Z
    generalize ptsOf W J D = Z'
    intro dt; cases dt; rfl
  rw [← span D, ← span u]
  unfold transAt; rw [e]

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ}

/-- **The group at its two dates.** -/
noncomputable def stepOf (C : Calc) (W : Truth) (G : GView) (u D f : ℕ) (P : Mk G → Placed) : GroupStep (Mk G) fun t => Fin (lays (tvOf G t.1)).length where
  Go := gAt C W f u
  G := gAt C W f D
  P := P
  lo t γ := (lays (tvOf G t.1))[γ].at_ W (C.slab C.I f) u
  l t γ := (lays (tvOf G t.1))[γ].at_ W (C.slab C.I f) D
  m t := (lays (tvOf G t.1)).length / L W.n ^ 3

theorem mk_term (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {j : ℕ} (hj : j ∈ (X.group f).marked.val) :
    ((X.group f).term j).val = some (tvOf (X.group f) j) ∧ 0 < seen W (C.slab C.I f) u D (tvOf (X.group f) j).box.X₀ (tvOf (X.group f) j).box.C₁ := by
  obtain ⟨t, h1, h2⟩ := ((A.parts.group f hf.1 hf.2).marked.2.2 j).1 hj
  have : tvOf (X.group f) j = t := by unfold tvOf; rw [h1]; rfl
  rw [this]; exact ⟨h1, h2⟩

/-- The places of the marked terms. -/
theorem mk_places (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) : ∃ P : Mk (X.group f) → Placed, Tree P ω ω ∧ ∀ t, (P t).toTerm = (tvOf (X.group f) t.1).box := by
  have V := A.parts.group f hf.1 hf.2
  obtain ⟨P, T, h⟩ := V.tree
  have mem : ∀ t : Mk (X.group f), t.1 ∈ (X.group f).all.val := fun t => (V.term t.1).2.1.2 (by rw [(mk_term A hf t.2).1]; simp)
  refine ⟨fun t => P ⟨t.1, mem t⟩, tree_comp T (fun t => ⟨t.1, mem t⟩) fun s t e => Subtype.ext (by have := congrArg Subtype.val e; exact this), fun t => h ⟨t.1, mem t⟩ _ (mk_term A hf t.2).1⟩

theorem dense_card {ls : List LayerView} {I : Place} {t : Term} {D : ℕ} (h : Dense W I ls t D) : Pass.Dense t (transAt W I D) (fun q : Fin ls.length => ls[q].at_ W I D) (ls.length / L W.n ^ 3) := by
  classical
  intro x z hx hz
  have a := h x z hx hz
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by have := Curve.Text.six_le W.n; omega)), Nat.mul_comm]
  refine le_trans (Nat.mul_le_mul_left _ (le_of_eq ?_)) a
  rw [List.countP_eq_length_filter]
  convert count_get ls (fun l => ¬ (l.at_ W I D).Hits (transAt W I D) x z) using 2
  · ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  · exact List.filter_congr fun _ _ => decide_eq_decide.2 Iff.rfl

variable {P : Mk (X.group f) → Placed}

theorem step_ok (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (hP : ∀ t, (P t).toTerm = (tvOf (X.group f) t.1).box) : (stepOf C W (X.group f) u D f P).Ok (High (X.group f)) := by
  have lay : ∀ t : Mk (X.group f), ∀ γ : Fin (lays (tvOf (X.group f) t.1)).length, High (X.group f) t → ((lays (tvOf (X.group f) t.1))[γ].at_ W (C.slab C.I f) u).Ok (P t).toTerm (transAt W (C.slab C.I f) u) ∧
      ((lays (tvOf (X.group f) t.1))[γ].at_ W (C.slab C.I f) D).Ok (P t).toTerm (transAt W (C.slab C.I f) D) := fun t γ ⟨ls, hb⟩ => by
    have h := (mk_term A hf t.2).1
    have g := term_good A hf h
    obtain ⟨g1, -, -, g4, -, -⟩ := g.high _ (high_lays hb).1
    have sep : (tvOf (X.group f) t.1).box.X₁ < (tvOf (X.group f) t.1).box.C₀ := by have := g.kind; rw [g1] at this; simpa using this
    rw [hP t]
    exact layer_ok A hf (g4 _ (List.getElem_mem γ.2)) g.box.1 sep
  have den := fun t (h : High (X.group f) t) => (term_good A hf (mk_term A hf t.2).1).high _ (high_lays h.choose_spec).1
  refine ⟨gAt_ok A hf A.dates.1 A.dates.2, gAt_ok A hf (A.dates.1.trans A.dates.2) le_rfl, ⟨rfl, rfl, rfl, rfl⟩, (range_ok A).2.1, fun t _ => ?_, fun t γ h => (lay t γ h).1, fun t γ h => (lay t γ h).2, fun t γ _ => rfl, fun t h => ?_, fun t h => ?_⟩
  · show (P t).toTerm.In C.I.d C.I.e
    rw [hP t]; exact box_in A hf (mk_term A hf t.2).1
  · show Pass.Dense (P t).toTerm _ _ _
    rw [hP t]; exact dense_card (den t h).2.2.2.2.1
  · show Pass.Dense (P t).toTerm _ _ _
    rw [hP t]; exact dense_card (den t h).2.2.2.2.2

theorem trans_path (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) : Path (full C.I.d C.I.e C.I.d C.I.e) (C.evts W u D f) (transAt W (C.slab C.I f) u) (transAt W (C.slab C.I f) D) := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have so := (slab_ok A hf).slab.2.1
  exact (steep_a_path (Ω := Om W.n) (dates_own (I := C.slab C.I (g + 1)) A.truth.1 A.dates.2) (by have := (Om_big W.n).2; omega) C.I.d C.I.e C.I.d C.I.e so (marks_ends so C.I.d C.I.e)).1

variable {Pt : ℕ → ℤ → ℤ → Prop}

/-- **What the events have changed.** -/
theorem step_changes (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (H : Chain C W u D f Pt) (T : Tree P ω ω) (hP : ∀ t, (P t).toTerm = (tvOf (X.group f) t.1).box) :
    ∃ M, (stepOf C W (X.group f) u D f P).Changes (High (X.group f)) (3 * (C.I.own W u D).length) (C.evts W u D f) (C.evts W u D f) ω ω (ω * ω) M Pt fun v t => con C W u D f (P t) v := by
  classical
  obtain ⟨M, h, h0, h1⟩ := H
  have cd : ∀ t, (Finset.univ.filter fun v => con C W u D f (P t) v).card = seen W (C.slab C.I f) u D (tvOf (X.group f) t.1).box.X₀ (tvOf (X.group f) t.1).box.C₁ := fun t => by rw [← hP t]; exact con_card hf.1 (P t)
  have legs := fun (t : Mk (X.group f)) (h : High (X.group f) t) => ((term_good A hf (mk_term A hf t.2).1).high _ (high_lays h.choose_spec).1).2.2.2.1
  refine ⟨M, h, h0, h1, trans_path A hf, T, fun t => ?_, fun v => ?_, fun t γ ht => ?_, fun t γ ht => ?_⟩
  · have : 0 < (Finset.univ.filter fun v => con C W u D f (P t) v).card := by rw [cd t]; exact (mk_term A hf t.2).2
    obtain ⟨v, hv⟩ := Finset.card_pos.1 this
    exact ⟨v, by simpa using hv⟩
  · convert con_few (C := C) (W := W) (u := u) (D := D) (f := f) T v
  · have g := (legs t ht _ (List.getElem_mem γ.2)).fst.path
    have := near_path (fun _ _ _ _ _ => le_rfl) g (mk_term A hf t.2).2
    rw [← cd t] at this
    show Path (full (P t).toTerm.X₀ (P t).toTerm.X₁ 1 _) _ _ _
    rw [hP t]
    convert this using 1 <;> first | rfl | exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
  · have g := (legs t ht _ (List.getElem_mem γ.2)).snd.path
    have := near_path (fun _ _ _ _ _ => le_rfl) g (mk_term A hf t.2).2
    rw [← cd t] at this
    show Path (full 1 _ (P t).toTerm.C₀ (P t).toTerm.C₁) _ _ _
    rw [hP t]
    convert this using 1 <;> first | rfl | exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)

/-- **Where `T_f` has changed, the pair is in a marked term**; also for `x > z`, where it never changes. -/
theorem step_marked (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {x z : ℤ} (hx : C.I.d ≤ x ∧ x ≤ C.I.e) (hz : C.I.d ≤ z ∧ z ≤ C.I.e) (ne : transAt W (C.slab C.I f) D x z ≠ transAt W (C.slab C.I f) u x z) :
    ∃ j ∈ (X.group f).marked.val, ∃ t, ((X.group f).term j).val = some t ∧ t.box.Site x ∧ t.box.End z := by
  have s0 : 0 < seen W (C.slab C.I f) u D x z := by
    by_contra c
    have e : seen W (C.slab C.I f) u D x z = 0 := by omega
    exact ne (trans_calm (I := C.slab C.I f) A.truth.1 A.dates.2 hx.1 hz.2 e)
  have V := A.parts.group f hf.1 hf.2
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.1 s0)
  obtain ⟨v1, v2⟩ := List.mem_filter.1 hv
  have v2 := of_decide_eq_true v2
  obtain ⟨j, ⟨t, h1, h2, h3⟩, -⟩ := V.part x z ⟨hx.1, by omega, hz.2⟩
  refine ⟨j, (V.marked.2.2 j).2 ⟨t, h1, List.length_pos_iff.2 (List.ne_nil_of_mem (List.mem_filter.2 ⟨v1, decide_eq_true ?_⟩))⟩, t, h1, h2, h3⟩
  have := h2.1; have := h3.2; omega

end

end RangeLIS.Short.Grp
