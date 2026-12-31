import RangeLIS.Short.GroupBoxOld

/-!
# Short proof: lem:group-boxes, value and site of a corner at the save

`oldT_spec`: the terms with this end offer at most the value; the term of the pair is dense at the save, so one of its layers offers the value with the least best site.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Box full)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Short.Pass
open OldRow (Old)

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ}

/-- From offers to the best offer. -/
theorem offers_best {G : Group} {i z : ℤ} {A : List (Option (ℤ × ℤ))} (h : ∀ a ∈ A, Offers G i z a) : Offers G i z (bestT A).val ∧ ∀ x, G.SiteOf i z x → some (G.val i z, x) ∈ A → (bestT A).val = some (G.val i z, x) := by
  obtain ⟨-, h2, h3⟩ := bestT_spec A
  refine ⟨fun v hv => h _ (h3 v hv).1 v rfl, fun x hx hm => ?_⟩
  cases e : (bestT A).val with
  | none => cases h2 e _ hm
  | some r =>
    obtain ⟨k1, k2⟩ := h3 r e
    obtain ⟨o1, o2⟩ := h _ k1 r rfl
    have d := k2 _ hm
    have m : G.val i z = G.F i x + G.T x z := hx.mx
    have le := hx.le o1.1 o1.2
    dsimp only at d le
    have e1 : r.1 = G.val i z := by omega
    have e2 : r.2 = x := by
      rcases lt_trichotomy r.2 x with c | c | c
      · have := hx.2.1 r.2 o1.1 c; dsimp only at this; omega
      · exact c
      · omega
    rw [← e1, ← e2]

/-- **One term at the save.** -/
theorem oldTerm_spec (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (hω : 1 ≤ ω) {i z : ℤ} (hi : C.fst (f - 1) ≤ i ∧ i ≤ C.i₁) {j : ℕ} {t : TermView} (h : ((X.group f).term j).val = some t) (he : t.box.End z) :
    let r := oldTerm (stationOf n C W K X u D f) i z j
    Offers (gAt C W f u) i z r.val ∧ r.cost ≤ 11 * ω ^ 2 ∧ ∀ x, (gAt C W f u).SiteOf i z x → t.box.Site x → r.val = some ((gAt C W f u).val i z, x) := by
  have V := A.parts.group f hf.1 hf.2
  have c0 := (V.term j).1
  have g := term_good A hf h
  have bx := box_in A hf h
  have ds := hterm A hf hi h
  have w2 : ω ≤ ω ^ 2 := Nat.le_self_pow (by norm_num) ω
  intro r
  have hr : r = oldTerm (stationOf n C W K X u D f) i z j := rfl
  have e1 : (stationOf n C W K X u D f).G.term j = (X.group f).term j := rfl
  have e2 : (stationOf n C W K X u D f).K = K ∧ (stationOf n C W K X u D f).f = f := ⟨rfl, rfl⟩
  unfold oldTerm at hr
  rw [e1, e2.1, e2.2] at hr
  rw [hr]
  simp only [val_bind, cost_bind, h]
  unfold Desk.TermOk at ds
  cases hb : t.body with
  | ord s =>
    rw [hb] at ds
    obtain ⟨I, d⟩ := ds
    obtain ⟨p1, p2, p3⟩ := askOld_spec d bx.x hi he
    simp only [val_bind, cost_bind, val_pure, cost_pure]
    refine ⟨fun v hv => ?_, by omega, fun x hx sx => ?_⟩
    · cases Option.some.inj hv
      exact ⟨⟨bx.x₀.trans p1.1.1, p1.1.2.trans bx.x₁⟩, by rw [p2, p1.mx]; exact le_rfl⟩
    · have := hx.sub bx.x₀ bx.x₁ sx.1 sx.2
      have es := p1.unique this
      rw [← es]; exact congrArg some (Prod.ext (p2.trans (bar_val bx hx sx)) rfl)
  | high ls =>
    obtain ⟨n1, n2⟩ := numT_spec ls 0
    obtain ⟨g1, g2, g3, -, g5, -⟩ := g.high ls hb
    have lay := fun q l (hl : ls[q]? = some l) => oldLay_spec A hf hi h hb he hl
    have mem : ∀ x ∈ ls.zipIdx, ls[x.2]? = some x.1 := fun x hx => List.mem_zipIdx_iff_getElem?.1 hx
    have co := cost_traverseL_le (oldLay K f j i z) ls.zipIdx (4 * ω) fun x hx => (lay x.2 x.1 (mem x hx)).2.1
    simp only [val_bind, cost_bind, val_traverseL, n1, n2, (bestT_spec _).1, List.length_map, List.length_zipIdx]
    rw [List.length_zipIdx] at co
    obtain ⟨b1, b2⟩ := offers_best (G := gAt C W f u) (i := i) (z := z) (A := ls.zipIdx.map fun x => (oldLay K f j i z x).val) fun a ha => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      exact (lay x.2 x.1 (mem x hx)).1
    refine ⟨b1, ?_, fun x hx sx => b2 x hx ?_⟩
    · have : (4 * ω + 1) * ls.length ≤ (4 * ω + 1) * ω := Nat.mul_le_mul_left _ g3
      have e : (4 * ω + 1) * ω = 4 * ω ^ 2 + ω := by ring
      omega
    · classical
      have d := g5 x z sx he
      have : ∃ l ∈ ls, (l.at_ W (C.slab C.I f) u).Hits (transAt W (C.slab C.I f) u) x z := by
        by_contra no
        push Not at no
        have all : ls.countP (fun l => decide (¬ (l.at_ W (C.slab C.I f) u).Hits (transAt W (C.slab C.I f) u) x z)) = ls.length := List.countP_eq_length.2 fun l hl => decide_eq_true (no l hl)
        rw [all] at d
        have : 2 ^ 3 ≤ L W.n ^ 3 := Nat.pow_le_pow_left (by have := Curve.Text.six_le W.n; omega) 3
        nlinarith
      obtain ⟨l, hl, hh⟩ := this
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hl
      have hl' := List.getElem?_eq_getElem hq
      exact List.mem_map.2 ⟨(ls[q], q), List.mem_zipIdx_iff_getElem?.2 hl', (lay q _ hl').2.2 x hx sx hh⟩

/-- **Value and site at the save.** -/
theorem oldT_spec (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (hω : 1 ≤ ω) {i z : ℤ} (hi : C.fst (f - 1) ≤ i ∧ i ≤ C.i₁) (hz : C.I.d ≤ z ∧ z ≤ C.I.e) :
    let r := oldT (stationOf n C W K X u D f) i z
    r.val.1 = (gAt C W f u).val i z ∧ (gAt C W f u).SiteOf i z r.val.2 ∧ r.cost ≤ 16 * ω ^ 4 := by
  have V := A.parts.group f hf.1 hf.2
  obtain ⟨c0, -, he⟩ := V.ends z hz.1 hz.2
  have fe := ends_few A hf hz
  obtain ⟨x, hx⟩ : ∃ x, (gAt C W f u).SiteOf i z x := exists_lbest (hz.1.trans hz.2) _
  have xz := site_le A hf A.dates.1 A.dates.2 hi hz hx
  obtain ⟨j, ⟨t, ht, sx, ez⟩, -⟩ := V.part x z ⟨hx.1.1, xz, hz.2⟩
  intro r
  have hr : r = oldT (stationOf n C W K X u D f) i z := rfl
  have e1 : (stationOf n C W K X u D f).G.ends = (X.group f).ends := rfl
  unfold oldT at hr
  rw [e1] at hr
  have sp : ∀ j ∈ ((X.group f).ends z).val, Offers (gAt C W f u) i z (oldTerm (stationOf n C W K X u D f) i z j).val ∧ (oldTerm (stationOf n C W K X u D f) i z j).cost ≤ 11 * ω ^ 2 := fun j hj => by
    obtain ⟨t, h1, h2⟩ := (he j).1 hj
    have := oldTerm_spec A hf hω hi h1 h2
    exact ⟨this.1, this.2.1⟩
  have co := cost_traverseL_le (oldTerm (stationOf n C W K X u D f) i z) ((X.group f).ends z).val (11 * ω ^ 2) fun j hj => (sp j hj).2
  obtain ⟨-, b2⟩ := offers_best (G := gAt C W f u) (i := i) (z := z) (A := ((X.group f).ends z).val.map fun j => (oldTerm (stationOf n C W K X u D f) i z j).val) fun a ha => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    exact (sp j hj).1
  have key := b2 x hx (List.mem_map.2 ⟨j, (he j).2 ⟨t, ht, ez⟩, (oldTerm_spec A hf hω hi ht ez).2.2 x hx sx⟩)
  rw [hr]
  simp only [val_bind, cost_bind, val_traverseL, val_pure, cost_pure, key, Option.getD_some, (bestT_spec _).1, List.length_map]
  refine ⟨trivial, hx, ?_⟩
  have : (11 * ω ^ 2 + 1) * ((X.group f).ends z).val.length ≤ (11 * ω ^ 2 + 1) * (ω * ω) := Nat.mul_le_mul_left _ fe
  have e : (11 * ω ^ 2 + 1) * (ω * ω) = 11 * ω ^ 4 + ω ^ 2 := by ring
  have w2 : ω ^ 2 ≤ ω ^ 4 := Nat.pow_le_pow_right hω (by norm_num)
  have w1 : ω ≤ ω ^ 4 := Nat.le_self_pow (by norm_num) ω
  have w0 : ω * ω = ω ^ 2 := by ring
  omega

end

end RangeLIS.Short.Grp
