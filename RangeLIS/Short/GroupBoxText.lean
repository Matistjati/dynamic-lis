import RangeLIS.Short.GroupBoxMain
import RangeLIS.Short.GroupPointsClaim
import RangeLIS.Short.VoteLemma

/-!
# Short proof: **lem:group-boxes**, the program `groupB`

`groupB_spec`: result, refused boxes and time, for boxes of which at most half of the layers have not reported at both corners; **`boxes_claim`**: the statement of the contract.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot Path Box Ordered)
open RangeLIS.Curve.High (sumL joinL joinL_spec)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L lt_L six_le one_le_pow)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Short.Pass

theorem getD_map {α β : Type} (d : β) (f : α → β) {l : List α} {i : ℕ} (h : i < l.length) : (l.map f).toArray.getD i d = f l[i] := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem h]; rfl

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ}

/-- **lem:group-boxes**, with half of the layers. -/
theorem groupB_spec (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (hω : 1 ≤ ω) {qs : List Block} (hqs : ∀ q ∈ qs, Block.Half C W (X.group f) D f u q) (o : Ordered (qs.map Block.B)) (len : qs.length ≤ (n + 1) ^ 2) :
    let r := groupB (stationOf n C W K X u D f) qs
    List.Forall₂ (fun q o => ∀ c ∈ o, ∀ i z, q.B.Has i z → C.F D f i z - C.F u f i z = c) qs r.val ∧
      r.val.countP Option.isNone ≤ 120 * ω ^ 3 * ((C.I.own W u D).length + cφ * C.evts W u D f) ∧ r.cost ≤ (300 + 4 * L n) * ω ^ 5 * groupN κ cφ cρ qs.length (C.I.own W u D).length (C.evts W u D f) := by
  classical
  intro r
  set Y := stationOf n C W K X u D f with hY
  have V := A.parts.group f hf.1 hf.2
  obtain ⟨P, T, hP⟩ := mk_places A hf
  obtain ⟨Pt, hPt⟩ := exists_chain A hf.2
  obtain ⟨M, CH⟩ := step_changes A hf hPt T hP
  have OK := step_ok A hf hP
  set H := stepOf C W (X.group f) u D f P with hH
  -- the corners
  have pre := fun q hq => preT_spec A hf hω (hqs q hq)
  set Ar : Array Pre := (qs.map fun q => (preT Y q).val).toArray with hAr
  set pr : ℕ → Pre := fun i => Ar.getD i default with hpr
  have prv : ∀ i (h : i < qs.length), pr i = (preT Y qs[i]).val := fun i h => getD_map _ _ h
  have good : ∀ i < qs.length, PreGood C W (X.group f) D f u (pr i) := fun i h => by rw [prv i h]; exact (pre _ (List.getElem_mem h)).2.1
  have prq : ∀ i (h : i < qs.length), (pr i).q = qs[i] := fun i h => by rw [prv i h]; exact (pre _ (List.getElem_mem h)).1
  have oo : ∀ i j, i < j → j < qs.length → After (pr i) (pr j) := fun i j ij hj => by
    unfold After
    rw [prq i (by omega), prq j hj]
    have := List.pairwise_iff_getElem.1 (List.pairwise_map.1 o) i j (by omega) hj ij
    exact this
  have sz : Ar.size = qs.length := by rw [hAr]; simp
  have big : qs.length < 2 ^ (2 * L n) := by
    have a := lt_L n
    have : 2 ^ (2 * L n) = 2 ^ L n * 2 ^ L n := by rw [two_mul, pow_add]
    rw [this]
    have := Nat.mul_le_mul a a
    nlinarith
  -- the marked terms
  have mk := fun t => markT_spec (K := K) A hf hω hP t (pr := pr) (Ar := Ar) (fun _ => rfl) sz big good oo
  choose wk TO hval using fun t => (mk t).1
  have TO' : ∀ t, ∃ res, TermOut C W (X.group f) u D f P t ((inL (bx _ t) pr qs.length).map pr) res (cφ * seen W (C.slab C.I f) u D (bx _ t).X₀ (bx _ t).C₁) ((inL (bx _ t) pr qs.length).map (wk t)) := fun t => ⟨_, TO t⟩
  obtain ⟨c0, nd, -⟩ := V.marked
  set J := (X.group f).marked.val with hJ
  set Q := (J.map fun j => (markT Y Ar j).val).flatten with hQ
  have memQ : ∀ x, x ∈ Q ↔ ∃ t, x ∈ writes H pr qs.length wk t := fun x => by
    rw [hQ, List.mem_flatten]
    constructor
    · rintro ⟨y, hy, hx⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      exact ⟨⟨j, hj⟩, by have := hval ⟨j, hj⟩; rw [this] at hx; exact hx⟩
    · rintro ⟨t, hx⟩
      exact ⟨_, List.mem_map.2 ⟨t.1, t.2, rfl⟩, by have := hval t; rw [this]; exact hx⟩
  -- the run
  obtain ⟨j1, j2⟩ := joinL_spec (J.map fun j => (markT Y Ar j).val)
  obtain ⟨f1, f2, f3⟩ := fillT_spec Q (List.replicate qs.length (none : Option (Option ℤ))).toArray
  set Mf := (fillT Q (List.replicate qs.length (none : Option (Option ℤ))).toArray).val with hMf
  obtain ⟨u1, u2⟩ := upT_spec qs.length 0
  have hr : r = groupB Y qs := rfl
  have eJ : Y.G.marked = (X.group f).marked := rfl
  unfold groupB at hr
  rw [eJ] at hr
  have val : r.val = (List.range qs.length).map fun i => endF (pr i) (Mf.getD i none) := by
    rw [hr]
    simp only [val_bind, val_traverseL, val_toArrayL, val_lenL, val_replicateL, val_mapL, j1, u1, ← hAr, ← hJ, ← hQ, ← hMf, ← List.range_eq_range']
    rfl
  have out : ∀ i < qs.length, endF (pr i) (Mf.getD i none) = (workAt (X.group f) pr wk i).out H := fun i hi => by
    refine endF_out A hf good hi memQ ?_
    have := f3 i (by simpa using hi)
    have e : (List.replicate qs.length (none : Option (Option ℤ))).toArray.getD i none = none := by
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_replicate, if_pos hi]; rfl
    rwa [e] at this
  have val' : r.val = ((List.range qs.length).map (workAt (X.group f) pr wk)).map fun w => w.out H := by
    rw [val, List.map_map]
    exact List.map_congr_left fun i hi => out i (List.mem_range.1 hi)
  -- the lemma
  have wo := fun i hi => workAt_ok A hf hP good TO' (i := i) hi
  have hB : ((List.range qs.length).map (workAt (X.group f) pr wk)).map Work.B = qs.map Block.B := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < qs.length := by simpa using h1
    simp only [List.getElem_map, List.getElem_range]
    rw [(wo i hi).1, prq i hi]
  have card : ∀ t : Mk (X.group f), Fintype.card (Fin (lays (tvOf (X.group f) t.1)).length) ≤ ω := fun t => by
    rw [Fintype.card_fin]
    unfold lays
    cases hb : (tvOf (X.group f) t.1).body with
    | ord s => exact Nat.zero_le _
    | high ls => exact ((term_good A hf (mk_term A hf t.2).1).high ls hb).2.2.1
  obtain ⟨g1, g2⟩ := lem_group_boxes card OK CH (L := (List.range qs.length).map (workAt (X.group f) pr wk)) (fun w hw => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw; exact (wo i (List.mem_range.1 hi)).2.1) (by rw [hB]; exact o) (fun w hw t ht => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
      convert (wo i (List.mem_range.1 hi)).2.2.1 t ht)
  have ss := seen_sum (C := C) (W := W) (u := u) (D := D) hf.1 T
  have ss' : ∑ t, seen W (C.slab C.I f) u D (bx (X.group f) t).X₀ (bx (X.group f) t).C₁ ≤ ω * ω * C.evts W u D f := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_)) ss
    show seen W (C.slab C.I f) u D (tvOf (X.group f) t.1).box.X₀ (tvOf (X.group f) t.1).box.C₁ = _
    rw [← hP t]
  refine ⟨?_, ?_, ?_⟩
  · refine List.forall₂_iff_get.2 ⟨by rw [val]; simp, fun i h1 h2 => ?_⟩
    have hi : i < qs.length := h1
    simp only [List.get_eq_getElem, val', List.getElem_map, List.getElem_range]
    intro c hc x z hx
    have w1 := (wo i hi).1
    rw [prq i hi] at w1
    have h := g1 _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩) c hc x z (by rw [w1]; exact hx)
    obtain ⟨⟨a, b1, b2⟩, -⟩ := half_facts A hf (hqs _ (List.getElem_mem hi))
    have hx' : C.fst (f - 1) ≤ x ∧ x ≤ C.i₁ := ⟨a.1.trans hx.1.1, hx.1.2.trans a.2⟩
    have hz' : C.I.d ≤ z ∧ z ≤ C.I.e := ⟨b1.trans hx.2.1, hx.2.2.trans b2⟩
    rw [val_eq A hf (A.dates.1.trans A.dates.2) le_rfl hx' hz', val_eq A hf A.dates.1 A.dates.2 hx' hz']
    exact h
  · rw [val', List.countP_map]
    obtain ⟨l1, l2⟩ := flags_le A hf hP good TO'
    refine g2.trans ((Nat.add_le_add_right (Nat.add_le_add l1 (Finset.sum_le_sum fun t _ => (Finset.sum_le_card_nsmul _ _ (2 * (cφ * seen W (C.slab C.I f) u D (bx (X.group f) t).X₀ (bx (X.group f) t).C₁)) fun γ _ => ?_).trans (Nat.mul_le_mul_right _ (card t)))) _).trans (refuse_sum hω (evts_le A hf) ?_ ?_))
    · have := l2 t γ; omega
    · rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ ss'
    · rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      calc _ = 2 * ω * (cφ * ∑ t, seen W (C.slab C.I f) u D (bx (X.group f) t).X₀ (bx (X.group f) t).C₁) := by ring
        _ ≤ _ := by gcongr
  · have cm : (J.map fun j => (markT Y Ar j).cost).sum ≤ 70 * ω ^ 2 * (κ * (∑ t, (inL (bx (X.group f) t) pr qs.length).length + Fintype.card (Mk (X.group f))) + cρ * (ω * ω * C.evts W u D f)) +
        ((ω + 4 * L n + 20) * Fintype.card (Mk (X.group f)) + 8 * ∑ t, (inL (bx (X.group f) t) pr qs.length).length) := by
      rw [hJ, sum_marked nd]
      refine (Finset.sum_le_sum fun t _ => (mk t).2).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      refine Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add (by rw [Nat.mul_one]) (Nat.mul_le_mul_left _ ss'))) (le_of_eq (by ring))
    have cN : Fintype.card (Mk (X.group f)) ≤ ω * ω * C.evts W u D f := marked_card CH
    have cI := sum_in A hf good
    have lJ : J.length = Fintype.card (Mk (X.group f)) := by
      have := sum_marked nd fun _ => 1
      simpa using this
    have lQ : Q.length ≤ ∑ t, (inL (bx (X.group f) t) pr qs.length).length + 2 * Fintype.card (Mk (X.group f)) := by
      rw [hQ, List.length_flatten, List.map_map]
      have e := sum_marked nd fun j => (markT Y Ar j).val.length
      refine (le_of_eq e).trans ((Finset.sum_le_sum fun t _ => (?_ : _ ≤ (inL (bx (X.group f) t) pr qs.length).length + 2)).trans (le_of_eq ?_))
      · rw [show (markT Y Ar t.1).val = _ from hval t, List.length_append, List.length_map, List.length_map]
        have gt := (term_good A hf (mk_term A hf t.2).1).box
        exact Nat.add_le_add_left (cutL_two A hf gt.1.x gt.2 good oo) _
      · rw [Finset.sum_add_distrib]; simp [mul_comm]
    have cp := cost_traverseL_le (preT Y) qs (32 * ω ^ 4) fun q hq => (pre q hq).2.2
    refine le_trans ?_ ((cost_sum (v := L n) hω A.size.2.2 (evts_le A hf) cN cI cm).trans (Nat.mul_le_mul_left _ (?_ : _ ≤ groupN κ cφ cρ qs.length (C.I.own W u D).length (C.evts W u D f))))
    · rw [hr]
      simp only [val_bind, cost_bind, val_traverseL, val_toArrayL, cost_toArrayL, val_lenL, cost_lenL, val_replicateL, cost_replicateL, val_mapL, cost_mapL, cost_traverseL, j1, j2, u1, u2, ← hAr, ← hJ, ← hQ, f1, List.length_map, List.length_replicate, List.length_range']
      have eS : sumL (J.map fun j => (markT Y Ar j).val) List.length = Q.length := by rw [hQ, List.length_flatten]
      rw [cost_traverseL] at cp
      rw [eS]
      have lm : (J.map fun j => (markT Y Ar j).val).length = J.length := List.length_map _
      have sl : ω * (1 + ((C.slab C.I f).own W u D).length) ≤ ω * (1 + (C.I.own W u D).length) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (by
        have := evts_le A hf
        obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
        exact this) _)
      have e : (32 * ω ^ 4 + 1) * qs.length = 32 * ω ^ 4 * qs.length + qs.length := by ring
      omega
    · unfold groupN
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

end

/-- **lem:group-boxes**, in the form of the contract. -/
theorem boxes_claim (b a : ℕ) : ∃ a', ∀ (τ : Type) (n κ cφ cρ : ℕ) (C : Calc) (W : Truth) (K : Desk τ) (X : Parts) (u D : ℕ) (src : ℕ → List PaperText.Below.Pt), At b n (L n ^ a) κ cφ cρ C W K X u D src →
    ∀ f, 1 ≤ f → f ≤ C.t → 1 ≤ (C.I.own W u D).length → ∀ qs : List Block, (∀ q ∈ qs, q.Ok C W (X.group f) D f u) → Ordered (qs.map Block.B) → qs.length ≤ n ^ 2 →
      let r := groupB (stationOf n C W K X u D f) qs
      List.Forall₂ (fun q o => ∀ c ∈ o, ∀ i z, q.B.Has i z → C.F D f i z - C.F u f i z = c) qs r.val ∧
        r.val.countP Option.isNone ≤ L n ^ a' * ((C.I.own W u D).length + cφ * C.evts W u D f) ∧ r.cost ≤ L n ^ a' * groupN κ cφ cρ qs.length (C.I.own W u D).length (C.evts W u D f) := by
  refine ⟨304 + 1 + a * 5, fun τ n κ cφ cρ C W K X u D src A f h1 h2 _ qs hqs o len => ?_⟩
  obtain ⟨r1, r2, r3⟩ := groupB_spec A ⟨h1, h2⟩ (one_le_pow n a) (fun q hq => Block.Ok.half (hqs q hq)) o (len.trans (Nat.pow_le_pow_left (Nat.le_succ n) 2))
  have s := six_le n
  have c := Curve.Text.const_le n 304
  have k1 : (300 + 4 * L n) * (L n ^ a) ^ 5 ≤ L n ^ (304 + 1 + a * 5) := by
    rw [pow_add, pow_mul, pow_succ]
    refine Nat.mul_le_mul_right _ ((?_ : _ ≤ 304 * L n).trans (Nat.mul_le_mul_right _ c))
    omega
  have k2 : 120 * (L n ^ a) ^ 3 ≤ L n ^ (304 + 1 + a * 5) := le_trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (one_le_pow n a) (by norm_num))) k1
  exact ⟨r1, r2.trans (Nat.mul_le_mul_right _ k2), r3.trans (Nat.mul_le_mul_right _ k1)⟩

end RangeLIS.Short.Grp
