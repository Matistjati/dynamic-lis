import RangeLIS.Curve.ABig
import RangeLIS.CubeBlock.GridExt

/-!
# The kit of the logs at a date (T4, D2)

**Paper:** `lem:regions`, `def:group`.

`hist_eq`: the history `Comp.logG` that a state tells is `hist`; `kit_good`: `LogKit.Good` at every date with the clock reading `m`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Logs

open Steps
open RangeLIS.PaperText.Below (Ev bits)
open WaveLIS (Point)
open DynLIS.CubeOuter (lg)
open Little (listOf listOf_sorted mem_listOf)

variable {W : Truth} {I : Place} {B now S Qs K K' Λ m : ℕ} {N : Num} {st : LogSt}

/-- The clock at the present and at earlier dates. -/
theorem clock_at (hW : W.Ok B) (h : I.D₀ ≤ now) (hm : m ≤ I.loc W now) (J : Inv (12 * W.n) S Qs K ⟨N, W.seed, bits W.n, I⟩ (qW W I) (vW W I now) m st) {t : ℕ} (h1 : I.D₀ ≤ t) (h2 : I.loc W t ≤ m) :
    (clockT st t).val = I.loc W t ∧ (clockT st t).cost ≤ lg (I.loc W now) + 1 :=
  kit_clock J (fun _ _ hij hj => vW_mono hW h hij (lt_of_lt_of_le hj hm)) hm (reads_of hW h hm h1 h2)

/-- **It is the history of the invariant.** -/
theorem hist_eq (hW : W.Ok B) (h : I.D₀ ≤ now) (hm : m ≤ I.loc W now) (J : Inv (12 * W.n) S Qs K ⟨N, W.seed, bits W.n, I⟩ (qW W I) (vW W I now) m st) :
    Comp.logG (kitOf st) W I (I.date W m) = hist I (vW W I now) st (fun s => clip I (I.score W (I.date W s))) m := by
  obtain ⟨a1, a2, a3⟩ := Place.date_spec (I := I) (W := W) h hm
  unfold Comp.logG hist
  rw [a3]
  have hy : (fun s => if s = 0 then I.d else ((I.own W I.D₀ (I.date W m))[s - 1]?.map fun v => v.c.2).getD I.d) = fun s => if s ≤ m then yOf I.d (vW W I now) s else I.d := by
    funext s
    have len : (I.own W I.D₀ (I.date W m)).length = m := a3
    unfold yOf
    by_cases q : s = 0
    · rw [if_pos q, if_pos (by omega), if_pos q]
    · rw [if_neg q]
      by_cases r : s ≤ m
      · rw [if_pos r, if_neg q]
        have g := (step_at hW h (show s - 1 < I.loc W now by omega)).1
        have e : (I.own W I.D₀ now)[s - 1]? = some (vW W I now (s - 1)).2 := by rw [← dated_own h, List.getElem?_map, g]; rfl
        rw [Place.own_split a1 a2, List.getElem?_append_left (by omega)] at e
        rw [e]; rfl
      · rw [if_neg r, List.getElem?_eq_none (by omega)]; rfl
  have hV : (fun s => ((kitOf st).all (I.date W (min s m))).val) = fun s => st.V (min s m) := by
    funext s
    obtain ⟨b1, _, b3⟩ := Place.date_spec (I := I) (W := W) h ((min_le_right s m).trans hm)
    have c := (clock_at hW h hm J b1 (by rw [b3]; exact min_le_right _ _)).1
    rw [b3] at c; exact (kit_all J c).1
  rw [hy, hV]; rfl

/-- The scores of a span, with the zeros behind the diagonal. -/
theorem clip_span (hW : W.Ok B) {b : Box} (w : b.Within (tri I.d I.e)) {x j : ℤ} (hh : b.r₁ ≤ x ∧ j ≤ b.c₂) (s : ℕ) : clip I (I.score W (I.date W s)) x j = trans (ptsOf b (qW W I s)) I.a I.b x j := by
  have w1 : I.d ≤ b.r₁ := w.1.1
  have w2 : b.c₂ ≤ I.e := w.2.2
  unfold clip
  rw [if_pos ⟨w1.trans hh.1, hh.2.trans w2⟩]
  have k := score_list (b := b) (u := I.date W s) hW (ptsOf_sorted (listOf_sorted hW I (I.date W s))) (fun c => by
    rw [mem_ptsOf, mem_sub ⟨w1, w2⟩, mem_pop, mem_listOf]) hh.1 hh.2
  unfold trans
  split_ifs with q
  · exact k.symm
  · rw [← k]; exact DynLIS.CubeBlock.K1.score_zero fun h => q h.2.le

/-- The kinds of numbers of the prices. -/
theorem price_up (hΛ : 8 ≤ Λ) (hK : 1 ≤ K) (up : 512 * (Λ ^ 3 * K ^ 2) ≤ K') : 512 * (Λ * K ^ 2) ≤ K' ∧ 512 * (Λ ^ 2 * K ^ 2) ≤ K' ∧ 512 * Λ ^ 3 ≤ K' ∧ 512 * Λ ≤ K' ∧ K ≤ K' ∧ 512 * (Λ ^ 2 * K) ≤ K' ∧ Λ ≤ Λ * K ^ 2 ∧ 1 ≤ K ^ 2 ∧ K ≤ Λ * K ^ 2 := by
  have k2 : 1 ≤ K ^ 2 := Nat.one_le_pow _ _ hK
  have kk : K ≤ K ^ 2 := Nat.le_self_pow (by norm_num) _
  have a1 : Λ ≤ Λ ^ 2 := Nat.le_self_pow (by norm_num) _
  have a2 : Λ ^ 2 ≤ Λ ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have b1 : Λ * K ^ 2 ≤ Λ ^ 2 * K ^ 2 := Nat.mul_le_mul_right _ a1
  have b2 : Λ ^ 2 * K ^ 2 ≤ Λ ^ 3 * K ^ 2 := Nat.mul_le_mul_right _ a2
  have b3 : Λ ^ 3 ≤ Λ ^ 3 * K ^ 2 := Nat.le_mul_of_pos_right _ k2
  have b4 : K ^ 2 ≤ Λ * K ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have b5 : Λ ^ 2 * K ≤ Λ ^ 2 * K ^ 2 := Nat.mul_le_mul_left _ kk
  have b6 : Λ ≤ Λ * K ^ 2 := Nat.le_mul_of_pos_right _ k2
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, b6, k2, by omega⟩

/-- **T4 and D2 at the present date.** -/
theorem kit_good (hW : W.Ok B) (hI : I.Ok W) (h : I.D₀ ≤ now) (hm : m ≤ I.loc W now) (J : Inv (12 * W.n) S Qs K ⟨N, W.seed, bits W.n, I⟩ (qW W I) (vW W I now) m st) (hS : 1 ≤ S) (u : Nums W I N now Λ K K') {D : ℕ} (h1 : I.D₀ ≤ D) (h2 : D ≤ now) (hD : I.loc W D = m)
    {M : Meaning} (hV : ∀ s ≤ m, M.G.V s = (Comp.logG (kitOf st) W I (I.date W m)).V s) (hG : M.G.stop m = (Comp.logG (kitOf st) W I (I.date W m)).stop m) : (kitOf st).Good K' W I M D := by
  have L := live_of hW hI h N
  have he : I.e + 1 < 2 ^ bits W.n := by
    have a := hI.labels
    have b := lt_two_pow W.n
    have : ((W.n : ℕ) : ℤ) + 1 < 2 ^ bits W.n := by exact_mod_cast (by omega : W.n + 1 < 2 ^ bits W.n)
    omega
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := price_up u.rate.eight u.one u.up
  have eH := hist_eq hW h hm J
  rw [eH] at hV hG
  have h8 := u.rate.eight
  have uc := u.clock
  have hlev : Nat.clog 2 (I.e - I.d + 1).toNat + 1 ≤ Λ := u.rate.levels
  have hbb : bits W.n ≤ Λ := u.rate.b
  have eS : M.G.stop m = hist I (vW W I now) st (fun s => clip I (I.score W (I.date W s))) m := by
    rw [hG]
    unfold History.stop hist
    simp only [min_assoc, min_self]
    congr 1
    funext s; split_ifs <;> rfl
  have hV' : ∀ s ≤ m, M.G.V s = st.V s := fun s hs => by rw [hV s hs]; show st.V (min s m) = _; rw [min_eq_left hs]
  have clk := fun {t : ℕ} (a : I.D₀ ≤ t) (b : t ≤ D) => clock_at hW h hm J a (by rw [← hD]; exact Place.loc_mono a b)
  have lm := fun {t : ℕ} (a : I.D₀ ≤ t) (b : t ≤ D) => (show I.loc W t ≤ m by rw [← hD]; exact Place.loc_mono a b)
  have sz : st.dates.size = m := by rw [J.dates]; simp
  have lK : ∀ x : ℕ, lg x ≤ x + 2 := fun x => lg_lt Nat.lt_two_pow_self
  refine ⟨fun t a b => ⟨(clk a b).1, (clk a b).2.trans (by omega)⟩, fun s hs => ?_, fun t a b => ?_, fun t j a b c d => ?_, sz.trans hD.symm, fun s => ?_, ?_⟩
  · rw [hD] at hs
    obtain ⟨e1, e2⟩ := kit_date J hs
    refine ⟨?_, by rw [e2]; omega⟩
    rw [e1]
    split_ifs with q
    · rw [q, Place.date_birth]
    · have := (step_at hW h (show s - 1 < I.loc W now by omega)).2.1
      rw [this, Nat.sub_add_cancel (by omega)]
  · obtain ⟨e1, e2⟩ := kit_all J (clk a b).1
    rw [hV' _ (lm a b)]
    refine ⟨e1, ?_⟩
    rw [e2]
    have := (clk a b).2
    have g : K' * ((st.V (I.loc W t)).length + 1) = K' * (st.V (I.loc W t)).length + K' := by ring
    have g' : 2 * (st.V (I.loc W t)).length ≤ K' * (st.V (I.loc W t)).length := Nat.mul_le_mul_right _ (by omega)
    omega
  · obtain ⟨e1, e2⟩ := kit_near L he J (lm a b) (clk a b).1 c d
    rw [hV' _ (lm a b)]
    refine ⟨e1, e2.trans ?_⟩
    have g1 := (clk a b).2
    have g2 : 2 * bits W.n + 12 * lg (K + 1) + 25 ≤ 83 * (Λ * K) := by
      have q1 : Λ ≤ Λ * K := Nat.le_mul_of_pos_right _ u.one
      have q2 : 8 * K ≤ Λ * K := Nat.mul_le_mul_right _ h8
      have q3 := lK (K + 1)
      omega
    have g3 : (Nat.clog 2 (I.e - I.d + 1).toNat + 1) * ((2 * bits W.n + 12 * lg (K + 1) + 25) * (K + 2)) ≤ Λ * (83 * (Λ * K) * (3 * K)) := Nat.mul_le_mul hlev (Nat.mul_le_mul g2 (by have := u.one; omega))
    have g4 : Λ * (83 * (Λ * K) * (3 * K)) = 249 * (Λ ^ 2 * K ^ 2) := by ring
    have g5 : Λ ≤ Λ ^ 2 * K ^ 2 := by
      calc Λ ≤ Λ * K ^ 2 := p7
        _ ≤ Λ ^ 2 * K ^ 2 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
    simp only at g3 ⊢
    omega
  · rw [hD, eS]
    show st.ys.getD s I.d = if s ≤ m then yOf I.d (vW W I now) s else I.d
    rw [J.ys]
    by_cases q : s ≤ m
    · rw [if_pos q]
      simp [Array.getD_eq_getD_getElem?, List.getElem?_range (show s < m + 1 by omega)]
    · rw [if_neg q]
      simp [Array.getD_eq_getD_getElem?, List.getElem?_eq_none (show (List.range (m + 1)).length ≤ s by simp; omega)]
  · refine ⟨⟨(kitOf st).path, (kitOf st).stop, (kitOf st).hit, (kitOf st).index, fun _ _ _ _ => return [], fun _ _ _ _ => return []⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    rw [hD, eS]
    refine ⟨fun s => ?_, fun s t g hst hg => ?_, fun s g y hg => ?_, fun g w hw => ?_⟩
    · obtain ⟨e1, e2⟩ := kit_path J s
      constructor
      · rw [show ((kitOf st).path (s + 1)).val = _ from e1]
        show _ = (st.V (min s m)).filter fun g => decide (g.dom.Sees (if s + 1 ≤ m then yOf I.d (vW W I now) (s + 1) else I.d))
        by_cases q : s < m
        · rw [if_pos q, if_pos (by omega : s + 1 ≤ m), min_eq_left q.le]
        · rw [if_neg q, if_neg (by omega)]
          symm
          rw [List.filter_eq_nil_iff]
          intro g hg
          obtain ⟨r, r1, r2, _⟩ := J.record (min_le_right s m) hg
          have w := (J.logs _ r r1).1.dom.2.1.1
          rw [r2] at w
          rw [decide_eq_true_eq]; unfold Box.Sees
          have w' : I.d ≤ g.dom.r₁ := w
          omega
      · refine le_trans e2 ?_
        have g' : 2 * ((kitOf st).path (s + 1)).val.length ≤ K' * ((kitOf st).path (s + 1)).val.length := Nat.mul_le_mul_right _ (by omega)
        have g5 : 3 ≤ K' := by omega
        show 2 * ((kitOf st).path (s + 1)).val.length + 3 ≤ K' * (((kitOf st).path (s + 1)).val.length + 1)
        rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_le_add g' g5
    · obtain ⟨c, f1, f2⟩ := kit_stop J (min_le_right s m) hg (t := t)
      refine ⟨fun w hw => ?_, fun hn => f2 hn ((min_le_left _ _).trans hst), by rw [show ((kitOf st).stop g t).cost = 1 from c]; omega⟩
      obtain ⟨⟨a, b⟩, x, rfl, y1, y2⟩ := f1 w hw
      refine ⟨a, x, rfl, ?_, ?_⟩
      · show g ∈ st.V (min x m); rw [min_eq_left (by omega)]; exact y1
      · show g ∉ st.V (min (x + 1) m); rw [min_eq_left b]; exact y2
    · obtain ⟨e1, e2⟩ := kit_hit L he J (min_le_right s m) hg y
      refine ⟨e1, e2.trans (Nat.mul_le_mul_right _ ?_)⟩
      have h3 := lK K
      show 2 * bits W.n + 12 * lg K + 21 ≤ K'
      omega
    · obtain ⟨x, rfl, y1, y2⟩ := hw
      have y1' : g ∈ st.V (min x m) := y1
      have y2' : g ∉ st.V (min (x + 1) m) := y2
      have q : x + 1 ≤ m := by
        by_contra q
        rw [min_eq_right (by omega)] at y1' y2'; exact y2' y1'
      obtain ⟨r, r1, r2, r3⟩ := J.record (min_le_right x m) y1'
      have lg' := (J.logs _ r r1).1
      have d1 := lg'.dom
      rw [r2] at d1
      rw [min_eq_left (by omega : x ≤ m)] at y1'
      rw [min_eq_left q] at y2'
      have bir : g.birth ≤ x ∧ ∀ y < x + 1, g.birth ≤ y → g ∈ st.V y := by
        have mem := fun s (hs : s ≤ m) => J.mem_V hs r1
        rw [r2] at mem
        have r3' := (mem x (by omega)).1 y1'
        rcases (J.logs _ r r1).2 with ⟨_, _, c⟩ | ⟨w, a, c⟩
        · rw [r2] at c
          have c1 := (c x (by omega)).1 r3'
          exact ⟨c1, fun y hy hy' => (mem y (by omega)).2 ((c y (by omega)).2 hy')⟩
        · rw [r2] at c
          have c1 := (c x (by omega)).1 r3'
          exact ⟨c1.1, fun y hy hy' => (mem y (by omega)).2 ((c y (by omega)).2 ⟨hy', by omega⟩)⟩
      have gb : g ∈ st.V g.birth := bir.2 _ (by omega) le_rfl
      have ex := kit_index L hm J (show g.birth ≤ m by omega) gb q (by omega) y2' fun z hz hz' => bir.2 z hz hz'
      intro b pb wb
      obtain ⟨a1, a2, a3⟩ := ex b pb wb
      have same : ∀ s ≤ m, ∀ x' j, b.Has x' j → clip I (I.score W (I.date W s)) x' j = trans (ptsOf g.dom (qW W I s)) I.a I.b x' j := by
        intro s hs x' j hh
        have hg' := wb.has hh
        have w := d1.2
        exact clip_span hW w ⟨hg'.1.1, hg'.2.2⟩ s
      have e : ∀ x' j, b.Has x' j → (hist I (vW W I now) st (fun s => clip I (I.score W (I.date W s))) m).T (x + 1) x' j - (hist I (vW W I now) st (fun s => clip I (I.score W (I.date W s))) m).T g.birth x' j =
          trans (ptsOf g.dom (qW W I (x + 1))) I.a I.b x' j - trans (ptsOf g.dom (qW W I g.birth)) I.a I.b x' j := fun x' j hh => by
        rw [← same _ q x' j hh, ← same _ (show g.birth ≤ m by omega) x' j hh]
        show clip I (I.score W (I.date W (min (x + 1) m))) x' j - clip I (I.score W (I.date W (min g.birth m))) x' j = _
        rw [min_eq_left q, min_eq_left (show g.birth ≤ m by omega)]
      have hc := u.rate.change
      refine ⟨fun c hc x' j hh => (e x' j hh).trans (a1 c hc x' j hh), fun hn => fun ⟨c, hf⟩ => a2 hn ⟨c, fun x' j hh => (e x' j hh).symm.trans (hf x' j hh)⟩, a3.trans ?_⟩
      omega

end RangeLIS.Curve.Ind.Logs
