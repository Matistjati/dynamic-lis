import RangeLIS.Short.GroupPoints

/-!
# Short proof: lem:group-points, the pairs of the terms

* `Quest.Half`: a question of which fewer than half of the layers are lost.  This is all that the program needs; the contract asks for a quarter (`Quest.Ok.half`), and lem:group-intervals uses the rest for its own losses.
* `ItOk`: a pair in one term; `questT_spec`: all terms of the pair in which `[x_-,x_+]` has a site.
* `ends_few`: an end is in at most `ω²` terms.
* `key_inj`: two terms with the same lower corner are the same term.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot Path Box cutLowT cutHighT)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Short.Pass
open OldRow (Old Req)

open Classical in
/-- **A right question with half of the layers.** -/
structure Quest.Half (C : Calc) (W : Truth) (G : GView) (D f u : ℕ) (q : Quest) : Prop where
  range : (C.fst (f - 1) ≤ q.i ∧ q.i ≤ C.i₁) ∧ C.I.d ≤ q.z₁ ∧ q.z₁ ≤ q.z₂ ∧ q.z₂ ≤ C.I.e
  lo : ∀ r ∈ q.lo, RepOk C W G D f r ∧ r.i ≤ q.i ∧ r.z ≤ q.z₁
  up : ∀ r ∈ q.up, RepOk C W G D f r ∧ q.i ≤ r.i ∧ q.z₂ ≤ r.z
  runs : Splits (fun x => C.F D (f - 1) q.i x - C.F u (f - 1) q.i x) (siteHi C q.up) (siteLo C q.lo) q.runs
  most : ∀ j τ ls, (G.term j).val = some τ → τ.body = .high ls → (∃ z, q.z₁ ≤ z ∧ z ≤ q.z₂ ∧ τ.box.End z) →
    2 * (ls.zipIdx.countP fun x => decide ¬ (loUse C W D f q.lo j x.2 τ.box x.1 ∧ upUse C W D f q.up j x.2 τ.box x.1)) ≤ ls.length

theorem Quest.Ok.half {C : Calc} {W : Truth} {G : GView} {D f u : ℕ} {q : Quest} (h : q.Ok C W G D f u) : Quest.Half C W G D f u q :=
  ⟨h.range, h.lo, h.up, h.runs, fun j t ls h1 h2 h3 => by have := h.most j t ls h1 h2 h3; omega⟩

/-- **A pair in one term.** -/
structure ItOk (G : GView) (C : Calc) (W : Truth) (u D f : ℕ) (q : Quest) (x : Item) : Prop where
  term : (G.term x.j).val = some x.t
  fin : x.t.box.End q.z₁
  same : x.v.i = q.i ∧ x.v.z = q.z₁ ∧ x.v.lo = q.lo ∧ x.v.up = q.up
  cut : x.v.xl = cutLow x.t.box (q.lo.map trip) ∧ x.v.xh = cutHigh x.t.box (q.up.map trip) ∧ x.v.xl ≤ x.v.xh
  runs : Splits (fun y => C.F D (f - 1) q.i y - C.F u (f - 1) q.i y) x.v.xh x.v.xl x.v.runs ∧ x.v.runs.length ≤ q.runs.length
  rl : ∀ k p, x.v.rl.getD k none = some p ↔ ∃ s ∈ q.lo, ∃ ps, s.high = some (x.j, ps) ∧ ps[k]? = some (some p)
  ru : ∀ k p, x.v.ru.getD k none = some p ↔ ∃ s ∈ q.up, ∃ ps, s.high = some (x.j, ps) ∧ ps[k]? = some (some p)

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ}

theorem rep_len (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {r : Rep} (hr : RepOk C W (X.group f) D f r) {j : ℕ} {ps : List (Option ℤ)} (h : r.high = some (j, ps)) : ps.length ≤ ω := by
  obtain ⟨t, ls, h1, h2, -, h3, -⟩ := hr.some_ j ps h
  have := ((term_good A hf h1).high ls h2).2.2.1
  omega

/-- **The pair in the term `j`.** -/
theorem visT_spec (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {q : Quest} (hq : Quest.Half C W (X.group f) D f u q) {j : ℕ} (hj : j ∈ ((X.group f).ends q.z₁).val) :
    let r := visT (stationOf n C W K X u D f) q j
    (∀ x ∈ r.val, ItOk (X.group f) C W u D f q x ∧ x.j = j) ∧ (∀ t, ((X.group f).term j).val = some t → (∃ y, t.box.Site y ∧ Pass.Within (q.lo.map trip) (q.up.map trip) y) → ∃ x, r.val = some x) ∧ r.cost ≤ 3 * ω + 4 * q.runs.length + 6 := by
  have V := A.parts.group f hf.1 hf.2
  have hz : C.I.d ≤ q.z₁ ∧ q.z₁ ≤ C.I.e := ⟨hq.range.2.1, hq.range.2.2.1.trans hq.range.2.2.2⟩
  obtain ⟨t, ht, he⟩ := ((V.ends q.z₁ hz.1 hz.2).2.2 j).1 hj
  have c0 := (V.term j).1
  have bx := box_in A hf ht
  obtain ⟨l1, l2⟩ := repArr_spec q.lo j
  obtain ⟨u1, u2⟩ := repArr_spec q.up j
  have l3 := l2 ω fun s hs ps h => rep_len A hf (hq.lo s hs).1 h
  have u3 := u2 ω fun s hs ps h => rep_len A hf (hq.up s hs).1 h
  have e1 : siteLo C q.lo ≤ cutLow t.box (q.lo.map trip) := by
    unfold siteLo cutLow
    cases q.lo with
    | none => exact bx.x₀
    | some r => exact le_max_right _ _
  have e2 : cutHigh t.box (q.up.map trip) ≤ siteHi C q.up := by
    unfold siteHi cutHigh
    cases q.up with
    | none => exact bx.x₁
    | some r => exact min_le_right _ _
  obtain ⟨p1, p2, p3⟩ := OldRow.cut_spec (P := q.runs) hq.runs e1 e2
  intro r
  have hr : r = visT (stationOf n C W K X u D f) q j := rfl
  have hs : (stationOf n C W K X u D f).G.term j = (X.group f).term j := rfl
  unfold visT at hr
  rw [hs] at hr
  rw [hr]
  simp only [val_bind, cost_bind, ht]
  split_ifs with c
  · refine ⟨fun x hx => by simp at hx, fun t' ht' ⟨y, hy⟩ => ?_, by simp only [cost_pure]; omega⟩
    cases Option.some.inj ht'
    have := cut_iff.2 hy
    omega
  · simp only [val_bind, cost_bind, val_pure, cost_pure]
    refine ⟨fun x hx => ?_, fun t' ht' _ => ⟨_, rfl⟩, by omega⟩
    cases Option.some.inj hx
    exact ⟨⟨ht, he, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, by dsimp only; omega⟩, ⟨p1, p2⟩, l1, u1⟩, rfl⟩

/-- **An end is in few terms**: at each of `ω` depths the node of the end, and at most `ω` terms of it. -/
theorem ends_few (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {z : ℤ} (hz : C.I.d ≤ z ∧ z ≤ C.I.e) : ((X.group f).ends z).val.length ≤ ω * ω := by
  classical
  have V := A.parts.group f hf.1 hf.2
  obtain ⟨P, T, hP⟩ := V.tree
  obtain ⟨-, nd, he⟩ := V.ends z hz.1 hz.2
  have mem : ∀ j ∈ ((X.group f).ends z).val, j ∈ (X.group f).all.val := fun j hj => by
    obtain ⟨t, h1, -⟩ := (he j).1 hj
    exact (V.term j).2.1.2 (by rw [h1]; simp)
  have sub : ((X.group f).ends z).val.toFinset ⊆ (Finset.univ.filter fun t => (P t).End z).image Subtype.val := fun j hj => by
    have hj := List.mem_toFinset.1 hj
    obtain ⟨t, h1, h2⟩ := (he j).1 hj
    have := hP ⟨j, mem j hj⟩ t h1
    exact Finset.mem_image.2 ⟨⟨j, mem j hj⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [this]; exact h2, rfl⟩
  rw [← List.toFinset_card_of_nodup nd]
  refine ((Finset.card_le_card sub).trans Finset.card_image_le).trans ?_
  have sub2 : (Finset.univ.filter fun t => (P t).End z) ⊆ (Finset.range ω).biUnion fun e => Finset.univ.filter fun t => (P t).d = e ∧ (P t).End z := fun t ht => by
    exact Finset.mem_biUnion.2 ⟨_, Finset.mem_range.2 (T.depth t), by simpa using ht⟩
  refine (Finset.card_le_card sub2).trans ((Finset.card_biUnion_le_card_mul _ _ ω fun e _ => ?_).trans (by rw [Finset.card_range]))
  rcases Finset.eq_empty_or_nonempty (Finset.univ.filter fun t => (P t).d = e ∧ (P t).End z) with z' | ⟨s, hs⟩
  · rw [z']; simp
  · obtain ⟨s1, s2⟩ := (Finset.mem_filter.1 hs).2
    refine (Finset.card_le_card fun t ht => ?_).trans (T.few s)
    obtain ⟨t1, t2⟩ := (Finset.mem_filter.1 ht).2
    have i := T.inside s; have j := T.inside t
    have := T.disjoint t s (by rw [t1, s1])
    have := s2.1; have := s2.2; have := t2.1; have := t2.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rw [t1, s1], by omega⟩

/-- **All terms of a pair.** -/
theorem questT_spec (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {q : Quest} (hq : Quest.Half C W (X.group f) D f u q) :
    let r := questT (stationOf n C W K X u D f) q
    (∀ x ∈ r.val, ItOk (X.group f) C W u D f q x) ∧ (r.val.Pairwise fun x y => x.j ≠ y.j) ∧
      (∀ j t, ((X.group f).term j).val = some t → t.box.End q.z₁ → (∃ y, t.box.Site y ∧ Pass.Within (q.lo.map trip) (q.up.map trip) y) → ∃ x ∈ r.val, x.j = j ∧ x.t = t) ∧
      r.val.length ≤ ω * ω ∧ r.cost ≤ ω + (ω * ω) * (3 * ω + 4 * q.runs.length + 8) + 2 := by
  have V := A.parts.group f hf.1 hf.2
  have hz : C.I.d ≤ q.z₁ ∧ q.z₁ ≤ C.I.e := ⟨hq.range.2.1, hq.range.2.2.1.trans hq.range.2.2.2⟩
  obtain ⟨c0, nd, he⟩ := V.ends q.z₁ hz.1 hz.2
  have fe := ends_few A hf hz
  intro r
  have hr : r = questT (stationOf n C W K X u D f) q := rfl
  have hs : (stationOf n C W K X u D f).G.ends = (X.group f).ends := rfl
  unfold questT at hr
  rw [hs] at hr
  set J := ((X.group f).ends q.z₁).val with hJ
  have sp := fun j (hj : j ∈ J) => visT_spec A hf hq hj
  obtain ⟨o1, o2⟩ := someT_spec (J.map fun j => (visT (stationOf n C W K X u D f) q j).val)
  have co := cost_traverseL_le (visT (stationOf n C W K X u D f) q) J (3 * ω + 4 * q.runs.length + 6) fun j hj => (sp j hj).2.2
  rw [hr]
  simp only [val_bind, cost_bind, val_traverseL, ← hJ]
  rw [List.length_map] at o2
  have ln : (there (J.map fun j => (visT (stationOf n C W K X u D f) q j).val)).length ≤ J.length := (List.length_filterMap_le _ _).trans (by simp)
  rw [o1]
  refine ⟨fun x hx => ?_, ?_, fun j t h1 h2 h3 => ?_, ln.trans fe, ?_⟩
  · obtain ⟨j, hj, e⟩ := List.mem_map.1 (mem_there.1 hx)
    exact ((sp j hj).1 x e).1
  · unfold there
    rw [List.filterMap_map, List.pairwise_filterMap]
    refine nd.imp_of_mem fun {i j} hi hj ne x hx y hy => ?_
    rw [((sp i hi).1 x hx).2, ((sp j hj).1 y hy).2]; exact ne
  · have hj : j ∈ J := (he j).2 ⟨t, h1, h2⟩
    obtain ⟨x, hx⟩ := (sp j hj).2.1 t h1 h3
    obtain ⟨k1, k2⟩ := (sp j hj).1 x hx
    refine ⟨x, mem_there.2 (List.mem_map.2 ⟨j, hj, hx⟩), k2, ?_⟩
    have := k1.term; rw [k2, h1] at this; exact (Option.some.inj this).symm
  · have m : (3 * ω + 4 * q.runs.length + 6 + 1) * J.length + J.length ≤ (ω * ω) * (3 * ω + 4 * q.runs.length + 8) := by
      calc _ = J.length * (3 * ω + 4 * q.runs.length + 8) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ fe
    omega

/-- **Two terms with the same lower corner are the same term.** -/
theorem key_inj (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {i j : ℕ} {s t : TermView} (hs : ((X.group f).term i).val = some s) (ht : ((X.group f).term j).val = some t) (e : s.box.X₀ = t.box.X₀ ∧ s.box.C₀ = t.box.C₀) : i = j := by
  have V := A.parts.group f hf.1 hf.2
  have bs := box_in A hf hs; have bt := box_in A hf ht
  have gs := (term_good A hf hs).box.2; have gt := (term_good A hf ht).box.2
  have l := term_le A hf hs
  obtain ⟨k, -, hk⟩ := V.part s.box.X₀ s.box.C₀ ⟨bs.x₀, l, gs.trans bs.c₁⟩
  exact (hk i ⟨s, hs, ⟨le_rfl, bs.x⟩, le_rfl, gs⟩).trans (hk j ⟨t, ht, ⟨by rw [e.1], by rw [e.1]; exact bt.x⟩, by rw [e.2], by rw [e.2]; exact gt⟩).symm

end

end RangeLIS.Short.Grp
