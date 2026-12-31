import RangeLIS.Curve.ACut
import RangeLIS.Curve.ANum

/-!
# B2 at one large crossing: `cutT` is right (`cut_ok`)

**Paper:** `lem:cells`, `lem:terms`.

The hypothesis `P.dom.r₂ + 1 = P.dom.c₁` of `Comp.CutOk` is needed: the crossings of D2 are `cross l h = ⟨l, half, half + 1, h⟩`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Logs

open Steps
open WaveLIS (Point Sorted)
open RangeLIS.BelowHalf (crossS entriesS Kind band strip perNode gridS)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind.Comp (CellFacts)

/-- At most one low term. -/
theorem cross_low (B S : ℕ) (a c b : ℤ) (Z₁ Z₂ : List Point) : ((crossS B S a c b Z₁ Z₂).val.filter fun t => !t.kind.isHigh).length ≤ 1 := by
  rw [RangeLIS.BelowHalf.crossS_val, (RangeLIS.BelowHalf.gridS_eq _ _ _).1, List.filter_append, List.length_append]
  have e : ∀ (J A : List RangeLIS.BelowHalf.Bin), ((A.flatMap fun s => (J.filter fun x => !(s.low && x.low)).map (RangeLIS.BelowHalf.rect s)).filter fun t => !t.kind.isHigh) = [] := fun J A => by
    rw [List.filter_eq_nil_iff]
    intro t ht
    obtain ⟨s, _, h⟩ := List.mem_flatMap.1 ht
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 h
    simp [RangeLIS.BelowHalf.rect, Kind.isHigh]
  rw [e, List.length_nil, Nat.zero_add]; exact List.length_filter_le _ _

/-- What the scans give, for a list of points in the span. -/
theorem cut_val {q : Plot} (h : ∀ z ∈ q.pts, q.dom.r₁ < z.2 ∧ z.2 ≤ q.dom.c₂) (h1 : q.dom.r₁ < q.dom.c₁) : let L := crossS (binsOf q.fx) (widthOf q.fx q.p) q.dom.r₁ q.dom.c₁ q.dom.c₂ (band q.pts q.dom.r₁ q.dom.c₁) (band q.pts q.dom.c₁ q.dom.c₂)
    (cutT q).val = L.val.map (fun t => (boxOf t, t.kind.isHigh, band q.pts t.l t.w)) ∧ (cutT q).cost ≤ L.cost + L.val.length * (q.pts.length + 3) + 2 * q.pts.length + 4 := by
  have e1 : q.pts.filter (fun z : Point => decide (z.2 ≤ q.dom.c₁)) = band q.pts q.dom.r₁ q.dom.c₁ := List.filter_congr fun z hz => decide_eq_decide.2 (by have := h z hz; omega)
  have e2 : q.pts.filter (fun z : Point => decide (q.dom.c₁ < z.2)) = band q.pts q.dom.c₁ q.dom.c₂ := List.filter_congr fun z hz => decide_eq_decide.2 (by have := h z hz; omega)
  intro L
  obtain ⟨s1, _, s3, s4⟩ := RangeLIS.BelowHalf.entriesS_spec q.pts L.val 0
  have n : (entriesS q.pts 0 L.val).val.length = L.val.length := by rw [← List.length_map (f := RangeLIS.BelowHalf.Entry.term), s1]
  constructor
  · simp only [cutT, val_bind, val_filterL, val_mapL, e1, e2]
    show List.map _ (entriesS q.pts 0 L.val).val = _
    conv_rhs => rw [← s1, List.map_map]
    exact List.map_congr_left fun e he => by simp only [Function.comp, s3 e he]
  · simp only [cutT, val_bind, cost_bind, val_filterL, cost_filterL, cost_mapL, e1, e2]
    show _ + (_ + (L.cost + ((entriesS q.pts 0 L.val).cost + ((entriesS q.pts 0 L.val).val.length + 1)))) ≤ _
    rw [s4, n]
    have : L.val.length * (q.pts.length + 3) = L.val.length * (q.pts.length + 2) + L.val.length := by ring
    omega

theorem cut_ok (B : ℕ) : Comp.CutOk B cutT := by
  refine ⟨30, fun p st κ₀ K K' W I P hB hW en hI fx _ pr hr hd he _ hS hp hl hlen => ?_⟩
  obtain ⟨f1, _, _⟩ := Big.fit hB
  rw [← en] at f1
  have L8 := eight_le W.n
  have num := hB.place.num
  have hS1 : 1 ≤ st.N.S := by rw [num.same.1]; exact hB.par.one.1
  have bV : binsOf P.fx ≤ st.N.V := by
    have a : (2 * bits p.n) ^ 30 ≤ st.N.V := num.bins
    have b := bins_le W.n
    rw [fx]; unfold binsOf
    refine b.trans (le_trans ?_ a)
    rw [← en]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have b7 : binsOf P.fx ≤ Lg W.n ^ 7 := by rw [fx]; exact bins_le W.n
  have eb : binsOf P.fx = Sample.bins W.n := by rw [fx]; rfl
  have b2 : 2 ≤ binsOf P.fx := by
    rw [fx]; show 2 ≤ 256 * bits W.n ^ 6; have := Nat.one_le_pow 6 (bits W.n) (by have := seven_le_bits W.n; omega); omega
  have eN : P.fx.N = st.N := by rw [fx]
  have w0 : 0 < widthOf P.fx P.p := Nat.succ_pos _
  set M := binsOf P.fx with hM
  set w := widthOf P.fx P.p with hw
  -- the threshold
  have t1 : st.N.V * P.p < st.N.S * (M * w) := by
    have := Nat.lt_div_mul_add (a := st.N.V * P.p) (b := st.N.S * M) (Nat.mul_pos hS1 (by omega))
    have e : st.N.S * (M * w) = st.N.V * P.p / (st.N.S * M) * (st.N.S * M) + st.N.S * M := by rw [hw]; unfold widthOf; rw [eN, ← hM]; ring
    omega
  have t2 : st.N.S * (M * w) ≤ 2 * (st.N.V * P.p) := by
    have := Nat.div_mul_le_self (st.N.V * P.p) (st.N.S * M)
    have e : st.N.S * (M * w) = st.N.V * P.p / (st.N.S * M) * (st.N.S * M) + st.N.S * M := by rw [hw]; unfold widthOf; rw [eN, ← hM]; ring
    have sp : st.N.S ≤ P.p := (Nat.le_self_pow (by norm_num) _).trans hS.le
    have := Nat.mul_le_mul bV sp
    rw [mul_comm M] at this
    omega
  have hac : P.dom.r₁ < P.dom.c₁ := by have := pr.1.1; omega
  have hcb : P.dom.c₁ ≤ P.dom.c₂ := pr.1.2
  have ins : ∀ z ∈ P.pts, (I.a < z.1 ∧ z.1 ≤ I.b) ∧ P.dom.r₁ < z.2 ∧ z.2 ≤ P.dom.c₂ := fun z hz => (mem_pop.1 ((hl.1 z).1 hz)).2
  have hZ : Sorted P.pts := hl.2
  obtain ⟨v1, v2⟩ := cut_val (fun z hz => (ins z hz).2) hac
  have C := RangeLIS.BelowHalf.crossS_spec (x₀ := I.a) (x₁ := I.b) b2 w0 hZ hI.slab.2.1 (fun z hz => (ins z hz).1) hac hcb
  obtain ⟨z1, z2⟩ := RangeLIS.BelowHalf.crossS_size (x₀ := I.a) (x₁ := I.b) (S := w) b2 w0 hZ (fun z hz => (ins z hz).1) hac hcb (N := 2 * W.n) (hlen.trans hp)
  have lw := cross_low M w P.dom.r₁ P.dom.c₁ P.dom.c₂ (band P.pts P.dom.r₁ P.dom.c₁) (band P.pts P.dom.c₁ P.dom.c₂)
  have bl : ∀ a b : ℤ, (band P.pts a b).length ≤ P.p := fun a b => (List.length_filter_le _ _).trans hlen
  have n1 := bl P.dom.r₁ P.dom.c₁
  have n2 := bl P.dom.c₁ P.dom.c₂
  rw [← hM, ← hw] at v1 v2
  set Q := crossS M w P.dom.r₁ P.dom.c₁ P.dom.c₂ (band P.pts P.dom.r₁ P.dom.c₁) (band P.pts P.dom.c₁ P.dom.c₂)
  -- the number of terms
  have l1 := lg_two W.n
  have pn : perNode M (2 * W.n) ≤ Lg W.n ^ 17 := by
    unfold perNode
    have a : (M * (DynLIS.CubeOuter.lg (2 * W.n) + 1)) ^ 2 ≤ (Lg W.n ^ 7 * Lg W.n) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul b7 l1) 2
    have b : (Lg W.n ^ 7 * Lg W.n) ^ 2 = Lg W.n ^ 16 := by ring
    have c : Lg W.n ^ 17 = Lg W.n ^ 16 * Lg W.n := pow_succ _ _
    have d : Lg W.n ^ 16 * 8 ≤ Lg W.n ^ 16 * Lg W.n := Nat.mul_le_mul_left _ L8
    have e : 1 ≤ Lg W.n ^ 16 := Nat.one_le_pow _ _ (by omega)
    omega
  have p17 : Lg W.n ^ 17 ≤ K' := (Nat.pow_le_pow_right (by omega) (by norm_num)).trans f1
  have len : (cutT P).val.length ≤ K' := by rw [v1, List.length_map]; exact z1.trans (pn.trans p17)
  have sc : ∀ t ∈ Q.val, (I.score W P.D t.l t.w = strip P.pts I.a I.b t.l t.w) ∧ I.score W P.D t.h t.v = strip P.pts I.a I.b t.h t.v := fun t ht => by
    have s := (C.shape t ht).2
    exact ⟨(score_list hW hl.2 hl.1 (by omega) (by omega)).symm, (score_list hW hl.2 hl.1 (by omega) (by omega)).symm⟩
  have nn : ∀ x j, 0 ≤ I.score W P.D x j := fun x j => Int.natCast_nonneg _
  refine ⟨⟨fun g g1 g2 => ?_, len, ?_⟩, fun c hc => ?_, ?_⟩
  · -- a partition
    rw [v1, List.map_map] at g2
    have mem : ∀ C' ∈ g.terms, ∃ t ∈ Q.val, boxOf t = C'.dom := fun C' hC => by
      have : C'.dom ∈ g.terms.map Term.dom := List.mem_map_of_mem hC
      rw [g2] at this; exact List.mem_map.1 this
    refine ⟨fun C' hC => ?_, fun C' hC x j o => ?_, fun x j o => ?_, fun y => (List.countP_le_length).trans ?_⟩
    · obtain ⟨t, ht, e⟩ := mem C' hC
      rw [← e]; have := (C.shape t ht).2; unfold Box.Proper boxOf; dsimp only; omega
    · obtain ⟨t, ht, e⟩ := mem C' hC
      rw [← e] at o; rw [g1]
      have := (C.shape t ht).2; unfold Box.Owns Box.Has boxOf at *; dsimp only at o ⊢; omega
    · rw [g1] at o
      have e : g.terms.countP (fun C => decide (C.dom.Owns x j)) = Q.val.countP fun t => decide (t.Has x j) := by
        have a : (g.terms.map Term.dom).countP (fun z => decide (z.Owns x j)) = g.terms.countP (fun C => decide (C.dom.Owns x j)) := by rw [List.countP_map]; rfl
        rw [← a, g2, List.countP_map]
        refine List.countP_congr fun t _ => ?_
        simp only [Function.comp, decide_eq_true_eq]
        unfold Box.Owns Box.Has boxOf RangeLIS.BelowHalf.Term.Has; dsimp only; omega
      rw [e]
      obtain ⟨t, ht, h⟩ := C.cover x j (by unfold Box.Owns Box.Has at o; omega) (by unfold Box.Owns Box.Has at o; omega) (by unfold Box.Owns Box.Has at o; omega) (by unfold Box.Owns Box.Has at o; omega)
      refine le_antisymm ?_ (List.countP_pos_iff.2 ⟨t, ht, decide_eq_true h⟩)
      rw [List.countP_eq_length_filter]
      by_contra q
      have pw := C.once.filter (p := fun t => decide (t.Has x j))
      have al : ∀ t ∈ Q.val.filter (fun t => decide (t.Has x j)), t.Has x j := fun t ht => of_decide_eq_true (List.mem_filter.1 ht).2
      match hq : Q.val.filter (fun t => decide (t.Has x j)) with
      | [] => rw [hq] at q; simp at q
      | [_] => rw [hq] at q; simp at q
      | t₁ :: t₂ :: l =>
        rw [hq] at pw al
        exact (List.pairwise_cons.1 pw).1 t₂ List.mem_cons_self x j ⟨al _ List.mem_cons_self, al _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · have : g.terms.length = (g.terms.map Term.dom).length := (List.length_map _).symm
      rw [this, g2, List.length_map]; exact z1.trans (pn.trans p17)
  · rw [v1, List.filter_map, List.length_map]; exact lw
  · rw [v1] at hc
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
    have s := (C.shape t ht).2
    obtain ⟨s1, s2⟩ := sc t ht
    refine ⟨⟨show t.h < t.v by omega, fun k => ?_, fun k => ?_⟩, fun z => ?_, hZ.filter _⟩
    · obtain ⟨h1, h2⟩ := C.high t ht (RangeLIS.BelowHalf.Kind.isHigh_iff.1 k)
      show _ ≤ st.N.S * (I.score W P.D t.l t.w).toNat ∧ Sample.bins W.n * (I.score W P.D t.l t.w).toNat ≤ Sample.bins W.n * (I.score W P.D t.h t.v).toNat + 2 * (I.score W P.D t.l t.w).toNat
      rw [← s1] at h1 h2; rw [← s2] at h2
      obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (nn t.l t.w)
      obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (nn t.h t.v)
      rw [ha] at h1 h2; rw [hb] at h2; rw [ha, hb, ← eb]
      simp only [Int.toNat_natCast]
      have h1' : M * w ≤ a := by exact_mod_cast h1
      refine ⟨t1.le.trans (Nat.mul_le_mul_left _ h1'), ?_⟩
      have : (M : ℤ) * a ≤ M * b + 2 * a := by linarith
      exact_mod_cast this
    · have k' : t.kind = .low := by
        have := (C.shape t ht).1
        revert k; show t.kind.isHigh = false → _
        cases e : t.kind <;> simp_all [Kind.isHigh]
      have h1 := C.low t ht k'
      show (I.score W P.D t.l t.w).toNat * st.N.S ≤ _
      rw [← s1] at h1
      obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (nn t.l t.w)
      rw [ha] at h1; rw [ha]; simp only [Int.toNat_natCast]
      have h1' : a < 2 * (M * w) := by exact_mod_cast h1
      have := Nat.mul_le_mul_left st.N.S h1'.le
      rw [mul_comm a]
      have e : st.N.S * (2 * (M * w)) = 2 * (st.N.S * (M * w)) := by ring
      omega
    · show z ∈ band P.pts t.l t.w ↔ _
      rw [RangeLIS.BelowHalf.mem_band, hl.1, mem_pop, mem_pop]
      show (_ ∈ I.file W P.D ∧ (I.a < z.1 ∧ z.1 ≤ I.b) ∧ P.dom.r₁ < z.2 ∧ z.2 ≤ P.dom.c₂) ∧ _ ↔ _ ∈ I.file W P.D ∧ (I.a < z.1 ∧ z.1 ≤ I.b) ∧ t.l < z.2 ∧ z.2 ≤ t.w
      constructor
      · rintro ⟨⟨a, b, _⟩, c⟩; exact ⟨a, b, c⟩
      · rintro ⟨a, b, c⟩; exact ⟨⟨a, b, by omega, by omega⟩, c⟩
  · -- the cost
    have p1 : 1 ≤ P.p := by omega
    have ll := (Nat.le_succ _).trans l1
    have c1 : Q.cost ≤ 27 * Lg W.n * (4 * P.p) + 2 * Lg W.n ^ 17 := by
      refine z2.trans (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ ll) (by omega)) (Nat.mul_le_mul_left _ pn))
    have c2 : Q.val.length * (P.pts.length + 3) ≤ Lg W.n ^ 17 * (4 * P.p) := Nat.mul_le_mul (z1.trans pn) (by omega)
    have g1 : Lg W.n ≤ Lg W.n ^ 17 := Nat.le_self_pow (by norm_num) _
    have g2 : 27 * Lg W.n * (4 * P.p) ≤ 108 * (Lg W.n ^ 17 * P.p) := by
      calc _ = 108 * (Lg W.n * P.p) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ g1)
    have g3 : Lg W.n ^ 17 ≤ Lg W.n ^ 17 * P.p := Nat.le_mul_of_pos_right _ p1
    have g4 : P.p ≤ Lg W.n ^ 17 * P.p := Nat.le_mul_of_pos_left _ (by have := Nat.one_le_pow 17 (Lg W.n) (by omega); omega)
    have g5 : 8 ^ 3 * (Lg W.n ^ 17 * P.p) ≤ K' * P.p := by
      calc _ ≤ Lg W.n ^ 3 * (Lg W.n ^ 17 * P.p) := Nat.mul_le_mul_right _ (const_le _ 3)
        _ = Lg W.n ^ 20 * P.p := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by omega) (by norm_num)).trans f1)
    have g6 : Lg W.n ^ 17 * (4 * P.p) = 4 * (Lg W.n ^ 17 * P.p) := by ring
    rw [Nat.mul_add]
    omega

end RangeLIS.Curve.Ind.Logs
