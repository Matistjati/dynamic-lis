module

public import RangeLIS.Corridor.ValAnswerGain

/-!
# Halving the intervals of starts

* `PartOK`, `PLe`: an interval of starts of a box, and the order of two of them.
* `part_step`: what `partVal` answers at one depth is right.
* `profGo_spec`: if every interval has at most `2^(fuel - 1)` starts, `profGo` answers the runs of `dg` on each of them.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V6

open Steps

variable {C : Type}

/-- An interval of starts of a box that a procedure may be given. -/
def PartOK (n : ℕ) (b : Block C) (rev : Bool) (p : Part) : Prop :=
  ReqOK n p.job.toReq ∧ p.job = (mkJob (b.selD rev) p.job.toReq).val ∧ p.job.box.x0 ≤ p.lo ∧ p.lo ≤ p.hi ∧ p.hi ≤ p.job.box.x1

/-- The same request and later starts, or a later box. -/
def PLe (p p' : Part) : Prop := (p.job.toReq = p'.job.toReq ∧ p.hi ≤ p'.lo) ∨ p.job.box.Before p'.job.box

theorem forall₂_zip {α β γ : Type} {R : α → β → Prop} {R' : β → γ → Prop} {l : List α} {l' : List β} {r : List γ}
    (h : List.Forall₂ R l l') (h' : List.Forall₂ R' l' r) :
    List.Forall₂ (fun a t => R a t.1 ∧ R' t.1 t.2) l (l'.zip r) := by
  induction h generalizing r with
  | nil => cases h'; exact .nil
  | cons h0 _ ih =>
    cases h' with
    | cons h1 h' => exact .cons ⟨h0, h1⟩ (ih h')

theorem ends_ok {n : ℕ} {b : Block C} {rev : Bool} {p : Part} (h : PartOK n b rev p) :
    AskOK n b rev (ends p).1 ∧ AskOK n b rev (ends p).2 :=
  ⟨⟨h.1, h.2.2.1, h.2.2.2.1.trans h.2.2.2.2, h.2.1⟩, ⟨h.1, h.2.2.1.trans h.2.2.2.1, h.2.2.2.2, h.2.1⟩⟩

theorem ends_pairwise {n : ℕ} {b : Block C} {rev : Bool} {qs : List Part} (h : ∀ p ∈ qs, PartOK n b rev p) (hs : qs.Pairwise PLe) :
    ((qs.map ends).flatMap fun a => [a.1, a.2]).Pairwise Ask.Le := by
  rw [List.pairwise_flatMap]
  constructor
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil,
      and_true]
    exact .inl ⟨rfl, (h p hp).2.2.2.1⟩
  · rw [List.pairwise_map]
    refine hs.imp_of_mem fun {p p'} hp hp' hle a ha a' ha' => ?_
    have h1 := (h p hp).2.2.2.1
    have h2 := (h p' hp').2.2.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ha'
    rcases hle with ⟨e, hl⟩ | hl
    · refine .inl ?_
      rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;> refine ⟨e, ?_⟩ <;> simp only [ends] <;> omega
    · refine .inr ?_
      rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;> exact hl

/-- One depth: every interval gets its pane, and what `partVal` answers is right. -/
theorem part_step (h0 : FactsStmt) (h1 : CanonOptStmt) (h5 : AgreeStmt) {n : ℕ} {S : Block C → View → Prop} {V : Lvl C}
    (hV : LvlGood n S V) (hP : PathsGood n S V) {b : Block C} {v : View} (hb : S b v) (rev : Bool) {qs : List Part}
    (h : ∀ p ∈ qs, PartOK n b rev p) (hs : qs.Pairwise PLe) :
    let ps := (panes V b rev (partAsks qs).val).val
    let pv := ps.zip (agree V b rev ps).val
    qs.length = pv.length ∧ ∀ t ∈ qs.zip pv, ∀ rs, partVal t = some rs → Shows rs (dg n v rev t.1.job.toReq) t.1.lo t.1.hi := by
  intro ps pv
  have hA : ∀ a ∈ qs.map ends, AskOK n b rev a.1 ∧ AskOK n b rev a.2 := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    exact ends_ok (h p hp)
  have g := h5 C n S V hV hP b v hb rev (qs.map ends) hA (ends_pairwise h hs)
  rw [← val_partAsks] at g
  obtain ⟨g1, g2⟩ := g
  have g3 := forall₂_zip (List.forall₂_map_left_iff.1 g1) g2
  refine ⟨g3.length_eq, fun t ht rs hrs => ?_⟩
  obtain ⟨⟨n0, n1, o0, o1⟩, hc⟩ := of_mem_zip g3 ht
  obtain ⟨k1, k2, k3, k4, k5⟩ := h t.1 (List.of_mem_zip ht).1
  unfold partVal at hrs
  split_ifs at hrs with he
  · obtain rfl := Option.some.inj hrs
    refine shows_one k4 fun x hx hx' => ?_
    obtain rfl : x = t.1.lo := by omega
    rw [n0.2.2, o0.2.2]; rfl
  · obtain ⟨c, e, rfl⟩ := Option.map_eq_some_iff.1 hrs
    obtain ⟨f0, f1, c0, c1⟩ := hc c e
    exact shows_one k4 fun x hx hx' => flat_const h0 h1 (hV.frame b v hb) k1 k3 k4 k5 n0 n1 o0 o1 f0 f1 c0 c1 hx hx'

theorem partVal_none {t : Part × (Pane × Option ℤ)} (h : partVal t = none) : t.1.lo ≠ t.1.hi := by
  intro e
  simp [partVal, e] at h

/-- The halves of an interval with at least two starts. -/
theorem half_ok {n : ℕ} {b : Block C} {rev : Bool} {p : Part} {f : ℕ} (h : PartOK n b rev p) (hf : 2 * (p.hi + 1 - p.lo) ≤ 2 ^ (f + 1))
    (hne : p.lo ≠ p.hi) :
    (PartOK n b rev (halfL p) ∧ 2 * ((halfL p).hi + 1 - (halfL p).lo) ≤ 2 ^ f) ∧
      PartOK n b rev (halfR p) ∧ 2 * ((halfR p).hi + 1 - (halfR p).lo) ≤ 2 ^ f := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hlt : p.lo < p.hi := lt_of_le_of_ne h4 hne
  have hp : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [pow_succ]; ring
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := by
    cases f with
    | zero => simp at hf; omega
    | succ g => exact ⟨g, rfl⟩
  have hp' : 2 ^ (g + 1) = 2 * 2 ^ g := by rw [pow_succ]; ring
  refine ⟨⟨⟨h1, h2, h3, ?_, ?_⟩, ?_⟩, ⟨h1, h2, ?_, ?_, h5⟩, ?_⟩ <;> simp only [halfL, halfR] <;> omega

theorem halves_pairwise {n : ℕ} {b : Block C} {rev : Bool} {α : Type} {l : List (Part × α)}
    (h : ∀ t ∈ l, PartOK n b rev t.1 ∧ t.1.lo ≠ t.1.hi) (hs : l.Pairwise fun t t' => PLe t.1 t'.1) :
    (l.flatMap fun t => [halfL t.1, halfR t.1]).Pairwise PLe := by
  rw [List.pairwise_flatMap]
  constructor
  · intro t _
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil,
      and_true]
    exact .inl ⟨rfl, Nat.le_succ _⟩
  · refine hs.imp_of_mem fun {t t'} ht ht' hle a ha a' ha' => ?_
    have h1 := (h t ht).1.2.2.2.1
    have h2 := (h t' ht').1.2.2.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ha'
    rcases hle with ⟨e, hl⟩ | hl
    · refine .inl ?_
      rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;> refine ⟨e, ?_⟩ <;> simp only [halfL, halfR] <;> omega
    · refine .inr ?_
      rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;> exact hl

theorem profGo_succ (V : Lvl C) (b : Block C) (rev : Bool) (fuel : ℕ) {qs : List Part} (h : qs ≠ []) :
    let ps := (panes V b rev (partAsks qs).val).val
    let l := qs.zip (ps.zip (agree V b rev ps).val)
    (profGo V b rev (fuel + 1) qs).val = (fill2 (l.map partVal) (profGo V b rev fuel
      ((l.filter fun t => (partVal t).isNone).flatMap fun t => [halfL t.1, halfR t.1])).val).val := by
  intro ps l
  have he : qs.isEmpty = false := by cases qs <;> simp_all
  have hn : (partHalves (qs.zip (l.map partVal))).val =
      (l.filter fun t => (partVal t).isNone).flatMap fun t => [halfL t.1, halfR t.1] := by
    rw [zip_zip_map, val_partHalves, List.filter_map, List.flatMap_map]; rfl
  rw [← hn]
  simp only [profGo, val_bind, he, val_zipL, val_mapL, Bool.false_eq_true, ite_false]
  rfl

/-- The runs of the open halves complete the answers of a depth. -/
theorem glue {f : Req → ℕ → ℤ} {qs : List Part} {pv : List (Pane × Option ℤ)} {low : List (List Run)} (g1 : qs.length = pv.length)
    (g2 : ∀ t ∈ qs.zip pv, ∀ rs, partVal t = some rs → Shows rs (f t.1.job.toReq) t.1.lo t.1.hi)
    (r : List.Forall₂ (fun (p : Part) rs => Shows rs (f p.job.toReq) p.lo p.hi)
      (((qs.zip pv).filter fun t => (partVal t).isNone).flatMap fun t => [halfL t.1, halfR t.1]) low) :
    List.Forall₂ (fun (p : Part) rs => Shows rs (f p.job.toReq) p.lo p.hi) qs (fill2 ((qs.zip pv).map partVal) low).val := by
  let R : Part × (Pane × Option ℤ) → List Run → Prop := fun t rs => Shows rs (f t.1.job.toReq) t.1.lo t.1.hi
  let R' : Part → List Run → Prop := fun p rs => Shows rs (f p.job.toReq) p.lo p.hi
  have h3 : ∀ t ∈ qs.zip pv, partVal t = none → ∀ c c', R' (halfL t.1) c → R' (halfR t.1) c' → R t (c ++ c') :=
    fun t _ _ c c' hc hc' => Shows.append hc hc'
  have q := fill2_spec (R := R) (R' := R') partVal (fun t => halfL t.1) (fun t => halfR t.1) (qs.zip pv) low g2 r h3
  exact forall₂_unzip (R := R') g1 q

theorem profGo_spec (h0 : FactsStmt) (h1 : CanonOptStmt) (h5 : AgreeStmt) {n : ℕ} {S : Block C → View → Prop} {V : Lvl C}
    (hV : LvlGood n S V) (hP : PathsGood n S V) {b : Block C} {v : View} (hb : S b v) (rev : Bool) (fuel : ℕ) (qs : List Part)
    (h : ∀ p ∈ qs, PartOK n b rev p ∧ 2 * (p.hi + 1 - p.lo) ≤ 2 ^ fuel) (hs : qs.Pairwise PLe) :
    List.Forall₂ (fun p rs => Shows rs (dg n v rev p.job.toReq) p.lo p.hi) qs (profGo V b rev fuel qs).val := by
  induction fuel generalizing qs with
  | zero =>
    cases qs with
    | nil => exact .nil
    | cons p qs =>
      obtain ⟨h2, h3⟩ := h p (by simp)
      have := h2.2.2.2.1
      simp at h3; omega
  | succ fuel ih =>
    rcases eq_or_ne qs [] with rfl | hne
    · exact .nil
    obtain ⟨pv, g1, g2, g3⟩ : ∃ pv, qs.length = pv.length ∧
        (∀ t ∈ qs.zip pv, ∀ rs, partVal t = some rs → Shows rs (dg n v rev t.1.job.toReq) t.1.lo t.1.hi) ∧
        (profGo V b rev (fuel + 1) qs).val = (fill2 ((qs.zip pv).map partVal) (profGo V b rev fuel
          (((qs.zip pv).filter fun t => (partVal t).isNone).flatMap fun t => [halfL t.1, halfR t.1])).val).val := by
      obtain ⟨g1, g2⟩ := part_step h0 h1 h5 hV hP hb rev (fun p hp => (h p hp).1) hs
      exact ⟨_, g1, g2, profGo_succ V b rev fuel hne⟩
    rw [g3]
    clear g3
    have hl : (qs.zip pv).Pairwise fun t t' => PLe t.1 t'.1 := by
      rw [← List.pairwise_map, List.map_fst_zip g1.le]; exact hs
    have hm : ∀ t ∈ (qs.zip pv).filter fun t => (partVal t).isNone, (PartOK n b rev t.1 ∧ 2 * (t.1.hi + 1 - t.1.lo) ≤ 2 ^ (fuel + 1)) ∧
        t.1.lo ≠ t.1.hi := fun t ht => by
      obtain ⟨a, a'⟩ := List.mem_filter.1 ht
      exact ⟨h _ (List.of_mem_zip a).1, partVal_none (Option.isNone_iff_eq_none.1 a')⟩
    have r := ih (((qs.zip pv).filter fun t => (partVal t).isNone).flatMap fun t => [halfL t.1, halfR t.1]) ?_ ?_
    · generalize (profGo V b rev fuel _).val = low at r ⊢
      exact glue g1 g2 r
    · intro p hp
      obtain ⟨t, ht, hp⟩ := List.mem_flatMap.1 hp
      obtain ⟨⟨a, a'⟩, a''⟩ := hm t ht
      have r := half_ok a a' a''
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact r.1
      · exact r.2
    · exact halves_pairwise (fun t ht => ⟨(hm t ht).1.1, (hm t ht).2⟩) (hl.sublist List.filter_sublist)

end RangeLIS.Corridor.Alg.V6
