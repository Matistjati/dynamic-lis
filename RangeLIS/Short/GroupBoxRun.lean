import RangeLIS.Short.GroupBoxMark

/-!
# Short proof: lem:group-boxes, **`markT_spec`**: one marked term finds and decides its boxes
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot Path Box Ordered)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L lt_L six_le)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Short.Pass

theorem mem_inL {t : Term} {pr : ℕ → Pre} {l i : ℕ} : i ∈ inL t pr l ↔ i < l ∧ inT t (pr i) = true := by unfold inL; rw [List.mem_filter, List.mem_range]
theorem mem_cutL {t : Term} {pr : ℕ → Pre} {l i : ℕ} : i ∈ cutL t pr l ↔ i < l ∧ meets t (pr i) = true ∧ inT t (pr i) = false := by unfold cutL; rw [List.mem_filter, List.mem_range, Bool.and_eq_true]; simp

/-- The two parts of the boxes that are met. -/
theorem split_meets {t : Term} {pr : ℕ → Pre} {l : ℕ} (h : ∀ i < l, inT t (pr i) = true → meets t (pr i) = true) :
    ((List.range l).filter fun i => meets t (pr i)).filter (fun i => inT t (pr i)) = inL t pr l ∧ ((List.range l).filter fun i => meets t (pr i)).filter (fun i => !inT t (pr i)) = cutL t pr l ∧
      ((List.range l).filter fun i => meets t (pr i)).length = (inL t pr l).length + (cutL t pr l).length := by
  have e1 : ((List.range l).filter fun i => meets t (pr i)).filter (fun i => inT t (pr i)) = inL t pr l := by
    rw [List.filter_filter]
    refine List.filter_congr fun i hi => ?_
    have := h i (List.mem_range.1 hi)
    cases a : inT t (pr i) <;> simp_all
  have e2 : ((List.range l).filter fun i => meets t (pr i)).filter (fun i => !inT t (pr i)) = cutL t pr l := by
    rw [List.filter_filter]
    exact List.filter_congr fun i _ => Bool.and_comm _ _
  refine ⟨e1, e2, ?_⟩
  exact (List.length_eq_length_filter_add _).trans (by rw [e1, e2])

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ} {P : Mk (X.group f) → Placed}

/-- **One marked term.** -/
theorem markT_spec (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (hω : 1 ≤ ω) (hP : ∀ t, (P t).toTerm = (tvOf (X.group f) t.1).box) (t : Mk (X.group f)) {Ar : Array Pre} {pr : ℕ → Pre} (hpr : ∀ i, Ar.getD i default = pr i) {l : ℕ} (hs : Ar.size = l)
    (hl : l < 2 ^ (2 * L n)) (good : ∀ i < l, PreGood C W (X.group f) D f u (pr i)) (o : ∀ i j, i < j → j < l → After (pr i) (pr j)) :
    let r := markT (stationOf n C W K X u D f) Ar t.1
    let T := (tvOf (X.group f) t.1).box
    let H := stepOf C W (X.group f) u D f P
    (∃ wk : ℕ → Work (Mk (X.group f)) (fun t => Fin (lays (tvOf (X.group f) t.1)).length),
      TermOut C W (X.group f) u D f P t ((inL T pr l).map pr) ((inL T pr l).map fun i => (wk i).out H) (cφ * seen W (C.slab C.I f) u D T.X₀ T.C₁) ((inL T pr l).map wk) ∧
      r.val = ((inL T pr l).map fun i => (i, (wk i).out H)) ++ (cutL T pr l).map fun i => (i, none)) ∧
      r.cost ≤ 70 * ω ^ 2 * (κ * ((inL T pr l).length + 1) + cρ * seen W (C.slab C.I f) u D T.X₀ T.C₁) + (ω + 4 * L n + 8 * (inL T pr l).length + 20) := by
  have ht := (mk_term A hf t.2).1
  have g := term_good A hf ht
  have c0 := ((A.parts.group f hf.1 hf.2).term t.1).1
  intro r T H
  obtain ⟨m1, m2⟩ := range_meets A hf (t := T) hl good o
  have two := cutL_two A hf (t := T) g.box.1.x g.box.2 good o
  obtain ⟨s1, s2, s3⟩ := split_meets (t := T) (pr := pr) (l := l) fun i hi h => by
    have h2 := (good i hi).half.ends.2.2
    have h1 := pre_le' A hf (good i hi)
    obtain ⟨m1, m2⟩ := meets_iff h1 h2 g.box.1.x g.box.2
    exact m1.2 ⟨_, _, ⟨⟨le_rfl, h1⟩, le_rfl, h2⟩, m2.1 h _ _ ⟨⟨le_rfl, h1⟩, le_rfl, h2⟩⟩
  obtain ⟨⟨Ws, TO⟩, bc⟩ := boxT_spec A hf hω hP t (B := (inL T pr l).map pr) (fun p hp => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    have := mem_inL.1 hi
    exact ⟨good i this.1, this.2⟩) (List.pairwise_map.2 ((List.Pairwise.filter _ List.pairwise_lt_range).imp_of_mem fun {i j} _ hj ij => o i j ij (mem_inL.1 hj).1))
  have nd : (inL T pr l).Nodup := List.Nodup.filter _ List.nodup_range
  obtain ⟨wk, rfl⟩ := nodup_fun (workOf (X.group f) (pr 0) .low none fun _ => none) nd (B := Ws) (by have := TO.rows.length_eq; rwa [List.length_map] at this)
  have hr : r = markT (stationOf n C W K X u D f) Ar t.1 := rfl
  have e1 : (stationOf n C W K X u D f).G.term t.1 = (X.group f).term t.1 := rfl
  have e2 : (stationOf n C W K X u D f).n = n := rfl
  unfold markT at hr
  rw [e1, e2, hs] at hr
  have hpr' : (fun i => Ar.getD i default) = pr := funext hpr
  simp only [↓hpr'] at hr
  simp only [hpr] at hr
  rw [List.length_map] at bc
  have lR := congrArg List.length TO.res
  rw [List.length_map, List.length_map] at lR
  have z1 := (zipT_spec Prod.mk (inL T pr l) (boxT (stationOf n C W K X u D f) t.1 (tvOf (X.group f) t.1) ((inL T pr l).map pr)).val)
  have zz : List.zipWith Prod.mk (inL T pr l) (boxT (stationOf n C W K X u D f) t.1 (tvOf (X.group f) t.1) ((inL T pr l).map pr)).val = (inL T pr l).map fun i => (i, (wk i).out H) := by
    rw [TO.res, List.map_map]
    generalize inL T pr l = I
    induction I with
    | nil => rfl
    | cons i I ih => rw [List.map_cons, List.map_cons, List.zipWith_cons_cons, ih]; rfl
  refine ⟨⟨wk, ⟨TO.rows, by rw [List.map_map]; rfl, TO.flT, TO.flA, TO.flC⟩, ?_⟩, ?_⟩
  · rw [hr]
    simp only [val_bind, ht, (upT_spec _ _).1, val_filterL, val_mapL, val_appendL]
    rw [m1, s1, s2, z1.1, zz]
  · rw [hr]
    simp only [cost_bind, val_bind, ht, (upT_spec _ _).1, (upT_spec _ _).2, val_filterL, cost_filterL, val_mapL, cost_mapL, cost_appendL]
    have lI := congrArg List.length m1
    rw [s3, List.length_range'] at lI
    rw [m1, s1, s2, z1.1, zz, s3, lI, List.length_map]
    have z1 := z1.2
    simp only [T] at m2 bc two z1 ⊢
    omega

end

end RangeLIS.Short.Grp
