import RangeLIS.Short.UnitForest

/-!
# Short proof, units, part 14: what it costs to read the group

One path of the height tree for the terms with an end or a site; the units with an event for the marked terms; all units for all terms.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open Steps
open RangeLIS.Curve.Ind (Place Truth)
open Pass (Term Placed)

variable {b u t τ D ω K : ℕ} {W : Truth} {G : Given} {A : Makers} {P : Part} {fin : Prop} {d e : ℤ} {T : Tree}

theorem namesT_cost (U : UPart A) : ∀ (l acc : List ℕ), (U.namesT l acc).cost = l.length + 1
  | [], acc => rfl
  | j :: l, acc => by
    unfold UPart.namesT
    rw [cost_bind, namesT_cost U l]; show 1 + _ = _; rw [List.length_cons]; omega

/-- The price of a walk through the units with `p`. -/
def Tree.load (p : Part → Prop) [DecidablePred p] (g : Part → ℕ) : Tree → ℕ
  | .leaf P => 1 + if p P then g P else 0
  | .cross P lo hi => 1 + if p P then g P + (load p g lo + load p g hi) else 0

theorem gather_cost (p : UPart A → Bool) (p' : Part → Prop) [DecidablePred p'] (hp : ∀ P, p (upOf A P t) = true ↔ p' P) (f : GView → Steps (List ℕ)) : ∀ (T : Tree) (acc : List ℕ),
    ((upT A t T).gatherT p f acc).cost = T.load p' fun P => (f (upOf A P t).view).cost + ((f (upOf A P t).view).val.length + 1)
  | .leaf P, acc => by
    unfold upT UTree.gatherT Tree.load
    by_cases q : p' P
    · rw [cost_bind, ite_eq_left ((hp P).2 q), ite_eq_left q, cost_bind, namesT_cost]; rfl
    · rw [cost_bind, ite_eq_right fun w => q ((hp P).1 w), ite_eq_right q]; rfl
  | .cross P lo hi, acc => by
    unfold upT UTree.gatherT Tree.load
    by_cases q : p' P
    · rw [cost_bind, ite_eq_left ((hp P).2 q), ite_eq_left q]
      simp only [cost_bind, namesT_cost, gather_cost p p' hp f lo, gather_cost p p' hp f hi]
      show 1 + _ = _; omega
    · rw [cost_bind, ite_eq_right fun w => q ((hp P).1 w), ite_eq_right q]; rfl

/-! ### One path -/

def At (z : ℤ) (P : Part) : Prop := P.G.I.d ≤ z ∧ z ≤ P.G.I.e
instance (z : ℤ) : DecidablePred (At z) := fun P => by unfold At; infer_instance

theorem at_shut (z : ℤ) : ∀ {T : Tree} {d e : ℤ}, T.Ok u W G τ D fin d e → T.Shut (At z) ∧ ∀ V ∈ T.parts, d ≤ V.G.I.d ∧ V.G.I.e ≤ e
  | .leaf P, d, e, h => ⟨trivial, fun V hV => by rw [List.mem_singleton.1 hV]; exact ⟨h.1.1.ge, h.1.2.le⟩⟩
  | .cross P lo hi, d, e, ⟨r, f, x, y, a, a'⟩ => by
    obtain ⟨s1, m1⟩ := at_shut z a
    obtain ⟨s2, m2⟩ := at_shut z a'
    have y1 := y.1
    have all : ∀ V ∈ lo.parts ++ hi.parts, d ≤ V.G.I.d ∧ V.G.I.e ≤ e := fun V hV => by
      rcases List.mem_append.1 hV with hV | hV
      · have := m1 V hV; omega
      · have := m2 V hV; omega
    refine ⟨⟨fun n V hV q => n ?_, s1, s2⟩, fun V hV => ?_⟩
    · have := all V hV; unfold At at q ⊢; rw [r.1, r.2]; omega
    · rcases List.mem_cons.1 hV with rfl | hV
      · exact ⟨r.1.ge, r.2.le⟩
      · exact all V hV

theorem load_path (z : ℤ) {g : Part → ℕ} {B : ℕ} : ∀ {T : Tree} (f : ℕ) {d e : ℤ}, T.Ok u W G τ D fin d e → e - d < 2 ^ f → (∀ P ∈ T.parts, At z P → g P ≤ B) →
    T.load (At z) g ≤ (f + 1) * (B + 2) ∧ (¬ (d ≤ z ∧ z ≤ e) → T.load (At z) g = 1)
  | .leaf P, f, d, e, h, _, H => by
    have le : 1 * (B + 2) ≤ (f + 1) * (B + 2) := Nat.mul_le_mul_right _ (by omega)
    unfold Tree.load
    refine ⟨?_, fun q => by rw [ite_eq_right (by unfold At; rw [h.1.1, h.1.2]; exact q)]⟩
    split_ifs with q
    · have := H P (List.mem_singleton_self _) q; omega
    · omega
  | .cross P lo hi, f, d, e, ⟨r, ft, x, y, a, a'⟩, hf, H => by
    have y1 := y.1
    cases f with
    | zero => simp at hf; omega
    | succ f =>
    have two : (2 : ℤ) ^ (f + 1) = 2 * 2 ^ f := by ring
    rw [two] at hf
    obtain ⟨l1, l2⟩ := load_path z f a (by omega) fun V hV => H V (List.mem_cons_of_mem _ (List.mem_append_left _ hV))
    obtain ⟨h1, h2⟩ := load_path z f a' (by omega) fun V hV => H V (List.mem_cons_of_mem _ (List.mem_append_right _ hV))
    have e1 : (f + 1 + 1) * (B + 2) = (f + 1) * (B + 2) + (B + 2) := by ring
    unfold Tree.load
    refine ⟨?_, fun q => by rw [ite_eq_right (by unfold At; rw [r.1, r.2]; exact q)]⟩
    split_ifs with q
    · have b1 := H P List.mem_cons_self q
      by_cases c : z < (d + e + 1) / 2
      · rw [h2 (by omega)]; omega
      · rw [l2 (by omega)]; omega
    · omega

/-! ### The units with an event -/

/-- Events of the period with heights in `(d, e]`. -/
noncomputable def news (W : Truth) (I : Place) (τ D : ℕ) (d e : ℤ) : ℕ := ((part I d e).own W τ D).length

theorem news_split (h : τ ≤ D) {μ : ℤ} (h1 : d < μ) (h2 : μ ≤ e) : news W G.I τ D d (μ - 1) + news W G.I τ D μ e ≤ news W G.I τ D d e := by
  unfold news
  rw [← Place.dated_len h, ← Place.dated_len h, ← Place.dated_len h]
  rw [dated_part (G := { G with I := part G.I d e }) (J := part G.I d (μ - 1)) ⟨rfl, rfl, rfl⟩ ⟨le_rfl, by show μ - 1 ≤ e; omega⟩, dated_part (G := { G with I := part G.I d e }) (J := part G.I μ e) ⟨rfl, rfl, rfl⟩ ⟨by show d ≤ μ; omega, le_rfl⟩]
  show List.length (((part G.I d e).dated W τ D).filter fun v => decide (d < v.2.c.2 ∧ v.2.c.2 ≤ μ - 1)) + List.length (((part G.I d e).dated W τ D).filter fun v => decide (μ < v.2.c.2 ∧ v.2.c.2 ≤ e)) ≤ _
  generalize (part G.I d e).dated W τ D = l
  induction l with
  | nil => exact le_rfl
  | cons v l ih =>
    rw [List.filter_cons, List.filter_cons]
    by_cases c1 : d < v.2.c.2 ∧ v.2.c.2 ≤ μ - 1
    · have c2 : ¬ (μ < v.2.c.2 ∧ v.2.c.2 ≤ e) := by omega
      simp only [c1, c2, and_self, decide_true, decide_false, if_true, List.length_cons, Bool.false_eq_true, if_false]; omega
    · simp only [c1, decide_false, Bool.false_eq_true, if_false]
      split_ifs <;> simp only [List.length_cons] <;> omega

def Hit (P : Part) : Prop := 0 < P.k
instance : DecidablePred Hit := fun P => by unfold Hit; infer_instance

theorem hit_shut : ∀ {T : Tree} {d e : ℤ}, T.Ok u W G τ D fin d e → T.Shut Hit
  | .leaf P, d, e, h => trivial
  | .cross P lo hi, d, e, h => by
    refine ⟨fun n V hV q => ?_, hit_shut h.2.2.2.2.1, hit_shut h.2.2.2.2.2⟩
    have k : P.k = 0 := by unfold Hit at n; omega
    have := h.calm (List.length_eq_zero_iff.1 (by rw [← own_unit h.2.1 h.1]; exact k)) V (List.mem_cons_of_mem _ hV)
    unfold Hit at q; omega

theorem load_hit {g : Part → ℕ} {B : ℕ} : ∀ {T : Tree} (f : ℕ) {d e : ℤ}, T.Ok u W G τ D fin d e → e - d < 2 ^ f → (∀ P ∈ T.parts, Hit P → g P ≤ B * P.k) →
    T.load Hit g ≤ 1 + (f + 1) * (B + 2) * news W G.I τ D d e
  | .leaf P, f, d, e, h, _, H => by
    have k : P.k = news W G.I τ D d e := own_unit h.2.1 h.1
    unfold Tree.load
    split_ifs with q
    · have := H P (List.mem_singleton_self _) q
      rw [k] at this
      have le : B * news W G.I τ D d e ≤ (f + 1) * (B + 2) * news W G.I τ D d e := Nat.mul_le_mul_right _ (by nlinarith)
      omega
    · omega
  | .cross P lo hi, f, d, e, ⟨r, ft, x, y, a, a'⟩, hf, H => by
    have y1 := y.1
    cases f with
    | zero => simp at hf; omega
    | succ f =>
    have two : (2 : ℤ) ^ (f + 1) = 2 * 2 ^ f := by ring
    rw [two] at hf
    have l1 := load_hit f a (by omega) fun V hV => H V (List.mem_cons_of_mem _ (List.mem_append_left _ hV))
    have h1 := load_hit f a' (by omega) fun V hV => H V (List.mem_cons_of_mem _ (List.mem_append_right _ hV))
    have k : P.k = news W G.I τ D d e := own_unit ft r
    have sp := news_split (W := W) (G := G) (d := d) (e := e) ft.birth.2.2 (μ := (d + e + 1) / 2) (by omega) (by omega)
    unfold Tree.load
    split_ifs with q
    · have b1 := H P List.mem_cons_self q
      unfold Hit at q
      rw [k] at b1 q
      generalize news W G.I τ D d e = m at *
      generalize news W G.I τ D d ((d + e + 1) / 2 - 1) = m₁ at *
      generalize news W G.I τ D ((d + e + 1) / 2) e = m₂ at *
      have s := Nat.mul_le_mul_left ((f + 1) * (B + 2)) sp
      have e1 : (f + 1 + 1) * (B + 2) * m = (f + 1) * (B + 2) * m + (B * m + 2 * m) := by ring
      rw [Nat.mul_add] at s
      omega
    · omega

/-! ### All units -/

theorem load_all {g : Part → ℕ} : ∀ T : Tree, T.load (fun _ => True) g = T.sum fun P => 1 + g P
  | .leaf P => by unfold Tree.load; rw [Tree.sum_leaf, ite_eq_left trivial]
  | .cross P lo hi => by unfold Tree.load; rw [Tree.sum_cross, ite_eq_left trivial, load_all lo, load_all hi]; omega

theorem gather_len (f : GView → Steps (List ℕ)) : ∀ (T : Tree) (acc : List ℕ), ((upT A t T).gatherT (fun _ => true) f acc).val.length = T.sum (fun P => (f (upOf A P t).view).val.length) + acc.length
  | .leaf P, acc => by
    unfold upT UTree.gatherT
    rw [val_bind, ite_eq_left rfl, val_bind, namesT_val, Tree.sum_leaf]; simp
  | .cross P lo hi, acc => by
    unfold upT UTree.gatherT
    rw [val_bind, ite_eq_left rfl, Tree.sum_cross]
    simp only [val_bind, gather_len f hi, gather_len f lo, namesT_val, List.length_append, List.length_reverse, List.length_map]; omega

/-! ### Terms at one height -/

theorem Grove.through {S : ℕ → Prop} {Pl : ℕ → Placed} {δ c : ℕ} (h : Grove S Pl δ c d e) (z : ℤ) {l : List ℕ} (nd : l.Nodup) (hl : ∀ t ∈ l, S t ∧ (Pl t).n₀ ≤ z ∧ z ≤ (Pl t).n₁) : l.length ≤ δ * c := by
  classical
  rw [← List.toFinset_card_of_nodup nd]
  have sub : l.toFinset ⊆ (Finset.range δ).biUnion fun a => l.toFinset.filter fun t => (Pl t).d = a := fun t ht =>
    Finset.mem_biUnion.2 ⟨_, Finset.mem_range.2 (h.depth t (hl t (List.mem_toFinset.1 ht)).1), Finset.mem_filter.2 ⟨ht, rfl⟩⟩
  refine (Finset.card_le_card sub).trans ((Finset.card_biUnion_le_card_mul _ _ c fun a _ => ?_).trans (by rw [Finset.card_range]))
  rcases Finset.eq_empty_or_nonempty (l.toFinset.filter fun t => (Pl t).d = a) with q | ⟨s, hs⟩
  · rw [q]; simp
  · obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
    obtain ⟨s3, s4, s5⟩ := hl s (List.mem_toFinset.1 s1)
    have := h.few s s3 (l.filter fun t => decide ((Pl t).d = a)) (nd.filter _) fun t ht => by
      obtain ⟨t1, t2⟩ := List.mem_filter.1 ht
      obtain ⟨t3, t4, t5⟩ := hl t t1
      have t2 := of_decide_eq_true t2
      have := h.disjoint t s t3 s3 (by rw [t2, s2])
      exact ⟨t3, by rw [t2, s2], by omega⟩
    refine le_trans (le_of_eq ?_) this
    rw [← List.toFinset_card_of_nodup (nd.filter _)]
    congr 1
    ext x; simp

/-- At most `ω²` terms of a unit have a given end; a given site. -/
theorem view_few {V : GView} {I : Place} {κ φ ρ : ℕ} {Dom : ℤ → ℤ → Prop} {src : List PaperText.Below.Pt} {i₀ z : ℤ} (h : V.Good W I τ D ω κ φ ρ fin Dom src i₀) (h1 : I.d ≤ z) (h2 : z ≤ I.e) :
    (V.ends z).val.length ≤ ω * ω ∧ (V.sites z).val.length ≤ ω * ω := by
  obtain ⟨Pl, g, bx⟩ := grove_view h
  obtain ⟨-, a1, a2⟩ := h.ends z h1 h2
  obtain ⟨-, b1, b2⟩ := h.sites z h1 h2
  constructor
  · refine g.through z a1 fun i hi => ?_
    obtain ⟨σ, w, q⟩ := (a2 i).1 hi
    have := g.inside i ⟨σ, w⟩
    have bx := bx i σ w
    refine ⟨⟨σ, w⟩, ?_⟩
    rw [bx] at this; unfold Term.End at q; omega
  · refine g.through z b1 fun i hi => ?_
    obtain ⟨σ, w, q⟩ := (b2 i).1 hi
    have := g.inside i ⟨σ, w⟩
    have bx := bx i σ w
    refine ⟨⟨σ, w⟩, ?_⟩
    rw [bx] at this; unfold Term.Site at q; omega

/-- A walk for one name. -/
theorem find_cost (c : Bool) (h : ℕ) : ∀ {T : Tree} (f : ℕ) {d e : ℤ}, T.Ok u W G τ D fin d e → e - d < 2 ^ f → ((upT A t T).findT c h).cost ≤ f + 1
  | .leaf P, f, d, e, _, _ => by
    show (1 : ℕ) + 0 ≤ _; omega
  | .cross P lo hi, f, d, e, ⟨r, ft, x, y, a, a'⟩, hf => by
    have y1 := y.1
    cases f with
    | zero => simp at hf; omega
    | succ f =>
    have two : (2 : ℤ) ^ (f + 1) = 2 * 2 ^ f := by ring
    rw [two] at hf
    have l1 := find_cost c h f a (by omega)
    have h1 := find_cost c h f a' (by omega)
    unfold upT UTree.findT
    rw [cost_bind]
    show 1 + _ ≤ _
    split_ifs
    · show 1 + 0 ≤ _; omega
    · omega
    · omega

end RangeLIS.Short.Clock
