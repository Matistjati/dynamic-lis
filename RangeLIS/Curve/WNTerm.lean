import RangeLIS.Curve.WNDates
import RangeLIS.Curve.WAccounts

/-!
# The searches of one term: points, pivots, names

**Paper:** `lem:layer-solvers`.

`popIn`: the points in the span of a term.  All prices of a birth are bounded by it, by the names, and by `bulk`, the pivots of (24).
* `need_le`: a selector of a flat term is not longer than the points in its span.
* `start_le`: the birth of all terms of a generation costs `≲ S + p`: (34) and B5.
* `marks_le_S`, `terms_le_S`: `1 + N + r ≲ S`, and `≲ S` terms in a generation: what one event may cost.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind

open RangeLIS.PaperText.Below (OneEach btw ch_le_card tr)

/-! ### Points in a span -/

/-- The points of the group in the span of `b` at the date `D`. -/
def popIn (W : Truth) (I : Place) (D : ℕ) (b : Box) : ℕ := ((I.pop W D).filter fun c => b.Sees c.2).card

variable {B K : ℕ} {N : Num} {W : Truth} {I : Place} {M : Meaning} {T : TermKit} {D t : ℕ} {g : Gen} {C : Term}

theorem pts_length (h : PtsAre K W I M T D g C) (ht : I.Serving W M.G g D t) : (T.pts C t).val.length = popIn W I t C.dom := by
  obtain ⟨h1, h2, -⟩ := h t ht
  have nd : (T.pts C t).val.Nodup := h2.imp fun h e => by rw [e] at h; exact lt_irrefl _ h
  classical
  rw [← List.toFinset_card_of_nodup nd]
  unfold popIn
  congr 1
  ext c
  rw [List.mem_toFinset, h1 c, Finset.mem_filter]

/-- A chain through a crossing is not longer than the points in its span. -/
theorem score_le_pop {b : Box} (hb : I.d ≤ b.r₁ ∧ b.c₂ ≤ I.e) : (I.score W t b.r₁ b.c₂).toNat ≤ popIn W I t b := by
  have e : (I.score W t b.r₁ b.c₂).toNat = tr (I.file W t) I.a I.b b.r₁ b.c₂ := Int.toNat_natCast _
  rw [e]
  refine (ch_le_card _ _).trans (Finset.card_le_card fun c hc => ?_)
  obtain ⟨c1, c2, c3⟩ := Finset.mem_filter.1 hc
  have c2' : I.a < c.1 ∧ b.r₁ < c.2 := c2
  have c3' : c.1 ≤ I.b ∧ c.2 ≤ b.c₂ := c3
  exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨c1, ⟨c2'.1, c3'.1⟩, by omega, by omega⟩, c2'.2, c3'.2⟩

/-- The terms of a large generation are crossings. -/
theorem large_cross {G : History} {w s : ℕ} (h : G.Good w) (hg : g ∈ G.V s) (hC : C ∈ g.terms) (hs : ¬ g.dom.Small) : C.dom.r₂ ≤ C.dom.c₁ := by
  have a := in_rows h hg hC
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := (h.cut s g hg).proper C hC
  have b := (h.cut s g hg).sub C hC C.dom.r₁ C.dom.c₁ ⟨⟨⟨le_rfl, p1⟩, le_rfl, p2⟩, p3⟩
  unfold Box.Owns Box.Has at b
  rcases (h.parts s).shape (List.mem_map_of_mem hg) with ⟨l, m, -, e⟩ | ⟨l, m, -, e⟩
  · exact absurd (by rw [e]; rfl) hs
  · rw [e] at a b; unfold cross at a b; dsimp only at a b; omega

theorem need_le {G : ℕ} (hg : g ∈ M.G.V G) (hG : M.G.Good K) (he : M.G.d = I.d ∧ M.G.e = I.e) (hC : C ∈ g.terms) (h : FlatTerm K W I M T D g C) (ht : I.Serving W M.G g D t) : needP W I T C t ≤ popIn W I t C.dom + 1 := by
  obtain ⟨-, -, i2⟩ := in_group hG hg hC
  rw [he.1, he.2] at i2
  unfold needP
  split_ifs with c
  · exact Nat.add_le_add_right (score_le_pop i2) 1
  · by_cases hs : g.dom.Small
    · rw [pts_length (h.pts hs) ht]
    · exact absurd (large_cross hG hg hC hs) c

/-- **The points of all terms of a generation at its birth**: each point is in few spans, and is a record. -/
theorem pops_le (hW : W.Ok B) {s : ℕ} (hG : M.G.Good K) (hg : g ∈ M.G.V s) {R : Finset ℤ} (hR : (I.pop W t).image Prod.snd ⊆ R) : (g.terms.map fun C => popIn W I t C.dom).sum ≤ K * held R g.dom := by
  have a : (g.terms.map fun C => popIn W I t C.dom).sum = ∑ c ∈ I.pop W t, g.terms.countP fun C => decide (C.dom.Sees c.2) := by
    unfold popIn
    generalize g.terms = L
    induction L with
    | nil => simp
    | cons C L ih =>
      rw [List.map_cons, List.sum_cons, ih, Finset.card_filter, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by simp only [List.countP_cons, decide_eq_true_eq]; omega
  have b : popIn W I t g.dom ≤ held R g.dom := by
    unfold popIn held
    have inj : Set.InjOn Prod.snd (((I.pop W t).filter fun c => g.dom.Sees c.2 : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := fun c hc c' hc' e =>
      file_one hW I t c (Finset.mem_filter.1 (Finset.mem_filter.1 hc).1).1 c' (Finset.mem_filter.1 (Finset.mem_filter.1 hc').1).1 (Or.inr e)
    rw [← Finset.card_image_of_injOn inj]
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hc
    exact Finset.mem_filter.2 ⟨hR (Finset.mem_image_of_mem _ c1), c2⟩
  rw [a]
  refine (Finset.sum_le_sum fun c _ => terms_see hG hg c.2).trans ?_
  rw [← Finset.mul_sum, ← Finset.card_filter]
  exact Nat.mul_le_mul_left _ b

/-! ### Terms and pivots of one generation -/

variable {Φ : Step} {Ψ : Sense Φ} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {r : Script (Φ.make N A A')} {k s : ℕ}

theorem Body.stand_le (h : Body Ψ N K Z Z' W r) (hk : r.Upto k D) (hs : s ≤ r.I.loc W D) (hg : g ∈ (Ψ.m N Z Z' W r).G.V s) (hC : C ∈ g.terms) (hf : (r.kit W k).high C = true) : ((r.kit W k).stand C).length ≤ K := by
  have H := h.term hk hs hg hC
  rw [ite_eq_left hf] at H
  have := H.few.1; omega

/-- **(24) for one generation.** -/
theorem Body.gen_bulk (h : Body Ψ N K Z Z' W r) (hK : 1 ≤ K) (hk : r.Upto k D) (hs : s ≤ r.I.loc W D) (hg : g ∈ (Ψ.m N Z Z' W r).G.V s) :
    (g.terms.map (bulk (r.kit W k))).sum * N.S ≤ 2 * K ^ 3 * (N.S + held ((Ψ.m N Z Z' W r).recs g.birth) g.dom) := by
  have k3 : K ≤ K ^ 3 := Nat.le_self_pow (by norm_num) K
  by_cases c : g.dom.Small
  · exact (h.small.2 k D hk s hs g hg c).trans (Nat.mul_le_mul_right _ (by omega))
  · rw [sum_mul_right]
    set X := N.S + held ((Ψ.m N Z Z' W r).recs g.birth) g.dom with hX
    have each : ∀ C ∈ g.terms, bulk (r.kit W k) C * N.S ≤ 2 * K ^ 2 * X := fun C hC => by
      have k2 : 1 ≤ K ^ 2 := Nat.one_le_pow _ _ hK
      have i0 : N.S ≤ K ^ 2 * X := (by omega : N.S ≤ X).trans (Nat.le_mul_of_pos_left _ k2)
      have e : 2 * K ^ 2 * X = K ^ 2 * X + K ^ 2 * X := by ring
      unfold bulk
      split_ifs with hh
      · have H := h.term hk hs hg hC
        rw [ite_eq_left hh] at H
        rw [Nat.add_mul, one_mul, sum_mul_right]
        have i1 : (((r.kit W k).stand C).map fun a => (a.p₁ + 1 - a.p₀).toNat * N.S).sum ≤ K * (K * X) :=
          (sum_le_const _ _ _ fun l hl => (H.thin l hl).2).trans (Nat.mul_le_mul_right _ (h.stand_le hk hs hg hC hh))
        have e1 : K * (K * X) = K ^ 2 * X := by ring
        omega
      · omega
    refine (sum_le_const _ _ _ each).trans ((Nat.mul_le_mul_right _ (h.frame.few s g hg c).1).trans (le_of_eq ?_))
    ring

theorem length_le_bulk (L : List Term) : L.length ≤ (L.map (bulk T)).sum := by
  have := sum_map_le_sum_map (f := fun _ => 1) (g := bulk T) (L := L) fun C _ => by unfold bulk; omega
  rwa [sum_map_const', mul_one] at this

/-- **At most `≲ S` terms in a generation**, large or small. -/
theorem Body.terms_le (h : Body Ψ N K Z Z' W r) (hK : 1 ≤ K) (hS : 1 ≤ N.S) (hk : r.Upto k D) (hs : s ≤ r.I.loc W D) (hg : g ∈ (Ψ.m N Z Z' W r).G.V s) : g.terms.length ≤ 4 * K ^ 3 * N.S := by
  have k3 : K ≤ K ^ 3 := Nat.le_self_pow (by norm_num) K
  by_cases c : g.dom.Small
  · obtain ⟨Qs, hQ, -⟩ := h.frame.ruled
    have a := (Nat.mul_le_mul_right N.S (length_le_bulk (T := r.kit W k) g.terms)).trans (h.gen_bulk hK hk hs hg)
    have b := hQ.small s g hg c
    refine Nat.le_of_mul_le_mul_right (a.trans ?_) hS
    calc 2 * K ^ 3 * (N.S + held ((Ψ.m N Z Z' W r).recs g.birth) g.dom) ≤ 2 * K ^ 3 * (N.S * N.S + N.S ^ 2) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_mul_of_pos_left _ hS) b)
      _ = _ := by ring
  · refine (h.frame.few s g hg c).1.trans (k3.trans ?_)
    calc K ^ 3 = 1 * K ^ 3 * 1 := by ring
      _ ≤ 4 * K ^ 3 * N.S := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) hS

/-- **`r ≲ S`** for every layer. -/
theorem Body.marks_le_S (h : Body Ψ N K Z Z' W r) (hS : 1 ≤ N.S) (hV : 1 ≤ N.V) (hk : r.Upto k D) (hs : s ≤ r.I.loc W D) (hg : g ∈ (Ψ.m N Z Z' W r).G.V s) (hC : C ∈ g.terms) (hf : (r.kit W k).high C = true) {l : StandLayer} (hl : l ∈ (r.kit W k).stand C) :
    (l.p₁ + 1 - l.p₀).toNat ≤ 2 * K * N.S := by
  have H := h.term hk hs hg hC
  rw [ite_eq_left hf] at H
  obtain ⟨a, b⟩ := H.thin l hl
  by_cases c : g.dom.Small
  · obtain ⟨Qs, hQ, -⟩ := h.frame.ruled
    have d := hQ.small s g hg c
    refine Nat.le_of_mul_le_mul_right (b.trans ?_) hS
    calc K * (N.S + held ((Ψ.m N Z Z' W r).recs g.birth) g.dom) ≤ K * (N.S * N.S + N.S ^ 2) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_mul_of_pos_left _ hS) d)
      _ = _ := by ring
  · refine ((Nat.le_mul_of_pos_right _ hV).trans (a c)).trans ?_
    rw [mul_assoc]; omega

/-! ### The birth -/

/-- **One term at its birth.** -/
theorem Body.start_one (h : Body Ψ N K Z Z' W r) (hK : 1 ≤ K) (hk : r.Upto k D) (hs : s ≤ r.I.loc W D) (hg : g ∈ (Ψ.m N Z Z' W r).G.V s) (hC : C ∈ g.terms) (q : ℕ) :
    startP W r.I (r.kit W k) q (r.I.date W g.birth) C ≤ 3 * K * (popIn W r.I (r.I.date W g.birth) C.dom + (q + bulk (r.kit W k) C)) := by
  have F := h.frame
  have H := h.term hk hs hg hC
  have sv := serves_birth F.good hk.le.2.1 hs hg
  unfold startP
  split_ifs with hf
  · rw [ite_eq_left hf] at H
    obtain ⟨-, -, pt, -⟩ := H.geo
    rw [pts_length pt sv]
    have len := h.stand_le hk hs hg hC hf
    have b : bulk (r.kit W k) C = 1 + (((r.kit W k).stand C).map fun l => (l.p₁ + 1 - l.p₀).toNat).sum := by unfold bulk; rw [ite_eq_left hf]
    rw [b]
    generalize (r.kit W k).stand C = E at *
    generalize popIn W r.I (r.I.date W g.birth) C.dom = m
    have e : (E.map fun l => m + (l.p₁ + 1 - l.p₀).toNat + q + 1).sum = E.length * (m + q + 1) + (E.map fun l => (l.p₁ + 1 - l.p₀).toNat).sum := by
      rw [← sum_map_const', ← sum_map_add']; congr 1; exact List.map_congr_left fun l _ => by ring
    rw [e]
    generalize (E.map fun l => (l.p₁ + 1 - l.p₀).toNat).sum = v
    have a1 : E.length * (m + q + 1) ≤ K * (m + q + 1) := Nat.mul_le_mul_right _ len
    have a2 : v ≤ K * v := Nat.le_mul_of_pos_left _ hK
    have e2 : 3 * K * (m + (q + (1 + v))) = K * (m + q + 1) + K * v + 2 * (K * (m + q + 1 + v)) := by ring
    omega
  · rw [ite_eq_right hf] at H
    obtain ⟨⟨k1, k2⟩, -⟩ := H.kept _ sv
    have e : ((r.kit W k).last C (r.I.date W g.birth)).val = r.I.date W g.birth := le_antisymm k2 k1.1
    rw [e]
    refine (need_le hg F.good F.shows.ends hC H sv).trans ?_
    have b : 1 ≤ bulk (r.kit W k) C := by unfold bulk; omega
    calc _ ≤ 1 * (popIn W r.I (r.I.date W g.birth) C.dom + (q + bulk (r.kit W k) C)) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- **(34), B5 for the searches**: the birth of all terms of a generation, for at most `S` names. -/
theorem Body.start_all (h : Body Ψ N K Z Z' W r) (hW : W.Ok B) (hK : 1 ≤ K) (hS : 1 ≤ N.S) (hr : r.I.D₀ ≤ D ∧ D ≤ r.now) (hk : r.Upto k D) (hs : s ≤ r.I.loc W D) (hg : g ∈ (Ψ.m N Z Z' W r).G.V s) {q : ℕ} (hq : q ≤ N.S) :
    1 + g.terms.length + (g.terms.map (startP W r.I (r.kit W k) q (r.I.date W g.birth))).sum ≤ 18 * K ^ 4 * (N.S + held ((Ψ.m N Z Z' W r).recs g.birth) g.dom) := by
  have F := h.frame
  have b0 := h.gen_bulk hK hk hs hg
  have hb : g.birth ≤ r.I.loc W r.now := ((F.good.birth_le hg).trans hs).trans (Place.loc_mono hr.1 hr.2)
  have p0 := pops_le (t := r.I.date W g.birth) (I := r.I) hW F.good hg (F.hold g.birth hb)
  have s0 := sum_map_le_sum_map (L := g.terms) fun C hC => h.start_one hK hk hs hg hC q
  rw [sum_map_mul', sum_map_add', sum_map_add', sum_map_const'] at s0
  have l0 := length_le_bulk (T := r.kit W k) g.terms
  generalize (g.terms.map (startP W r.I (r.kit W k) q (r.I.date W g.birth))).sum = st at *
  generalize (g.terms.map fun C => popIn W r.I (r.I.date W g.birth) C.dom).sum = pp at *
  generalize (g.terms.map (bulk (r.kit W k))).sum = bb at *
  generalize g.terms.length = len at *
  set X := N.S + held ((Ψ.m N Z Z' W r).recs g.birth) g.dom with hX
  have c1 : bb ≤ 2 * K ^ 3 * X := (Nat.le_mul_of_pos_right _ hS).trans b0
  have c2 : len * q ≤ 2 * K ^ 3 * X := (Nat.mul_le_mul l0 hq).trans b0
  have c3 : pp ≤ K ^ 3 * X := p0.trans (Nat.mul_le_mul (Nat.le_self_pow (by norm_num) K) (by omega))
  have e2 : 2 * K ^ 3 * X = 2 * (K ^ 3 * X) := by ring
  have c4 : 3 * K * (pp + (len * q + bb)) ≤ 15 * K ^ 4 * X := (Nat.mul_le_mul_left _ (by omega : pp + (len * q + bb) ≤ 5 * (K ^ 3 * X))).trans (le_of_eq (by ring))
  have c5 : K ^ 3 * X ≤ K ^ 4 * X := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hK (by norm_num))
  have c6 : 1 ≤ K ^ 4 * X := Nat.mul_pos (Nat.pow_pos hK) (by omega)
  have e1 : 18 * K ^ 4 * X = 15 * K ^ 4 * X + 3 * (K ^ 4 * X) := by ring
  omega

end RangeLIS.Curve.Ind
