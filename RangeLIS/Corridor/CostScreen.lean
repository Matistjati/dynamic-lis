module

public import RangeLIS.Corridor.CostScreenTest
public import RangeLIS.Corridor.ValScreenDepth

/-!
# `ScreenCostStmt`

* `test_open`: `test` leaves at most `(2 a + 2) d` of at most `N` ordered boxes undecided. An undecided box has an open pair of paths in one of
  the two families (at most `a d` for each), or the difference is not constant on it (at most `2 d`). Two different differences of scores
  belong to the second case.
* `screenCostStmt`: at every depth of `screenGo` at most `(4 a + 4) d` hulls are tested, and there are at most `D` depths.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.W5

open Steps V8

variable {C : Type}

/-- Three reasons for an open answer. -/
theorem count_three {α : Type} (P : α → Bool) : ∀ (qs : List α) (u w : List Bool) (t : List (Option ℤ)), u.length = qs.length →
    w.length = qs.length → t.length = qs.length →
    List.Forall₂ (fun q (r : Option ℤ × (Bool × Bool)) => r.1 = none → r.2.1 = false ∨ r.2.2 = false ∨ P q = true) qs (t.zip (u.zip w)) →
    V8.undecided t ≤ u.countP (fun c => !c) + w.countP (fun c => !c) + (qs.filter P).length
  | [], _, _, t, _, _, h, _ => by obtain rfl := List.eq_nil_of_length_eq_zero h; simp [V8.undecided]
  | q :: qs, u, w, t, h1, h2, h3, h => by
    obtain ⟨c, u, rfl⟩ := List.exists_cons_of_length_eq_add_one h1
    obtain ⟨e, w, rfl⟩ := List.exists_cons_of_length_eq_add_one h2
    obtain ⟨o, t, rfl⟩ := List.exists_cons_of_length_eq_add_one h3
    rw [List.zip_cons_cons, List.zip_cons_cons, List.forall₂_cons] at h
    have ih := count_three P qs u w t (by simpa using h1) (by simpa using h2) (by simpa using h3) h.2
    have h4 := h.1
    unfold V8.undecided at ih ⊢
    simp only [List.filter_cons, List.countP_cons]
    cases o with
    | some x => simp only [Option.isNone_some, Bool.false_eq_true, ite_false]; split_ifs <;> (try simp only [List.length_cons]) <;> omega
    | none =>
      simp only [Option.isNone_none, ite_true, List.length_cons]
      rcases h4 rfl with h5 | h5 | h5 <;> (try dsimp only at h5) <;> simp only [h5] <;> split_ifs <;> simp_all <;> omega

section
variable {n K U D a F N : ℕ} {S : Block C → View → Prop} {V : Lvl C} {b : Block C} {v : View}
  (hV : LvlGood n S V) (hP : PathsGood n S V) (hL : LvlCost n N K U a F S V) (hb : S b v) (hd : 1 ≤ v.d) (rev : Bool)
include hV hP hL hb hd

/-- **One test leaves at most `(2 a + 2) d` boxes undecided.** -/
theorem test_open {qs : List Box} (hq : Batch n qs) (hN : qs.length ≤ N) :
    V8.undecided (test V b rev qs).val ≤ (2 * a + 2) * v.d := by
  classical
  obtain ⟨l1, l2⟩ := test_length factsStmt canonOptStmt V5.agree_good hV hP hb rev hq
  rcases Nat.eq_zero_or_pos qs.length with h0 | hm
  · obtain h := List.eq_nil_of_length_eq_zero (l1.trans h0)
    rw [h]; exact Nat.zero_le _
  obtain ⟨l3, _, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ := families hV hP hb rev hq
  have c1 := (hL.certs b v hb hd rev _ h1 h2 (by rwa [List.length_map, l3]) (by rwa [List.length_map, l3])).2
  have c2 := (hL.certs b v hb hd rev _ h3 h4 (by rwa [List.length_map, l3]) (by rwa [List.length_map, l3])).2
  have l4 := (hV.certs b v hb rev _ h1 h2).length_eq
  have l5 := (hV.certs b v hb rev _ h3 h4).length_eq
  rw [List.length_map, l3] at l4 l5
  have hn := test_none factsStmt canonOptStmt V5.agree_good hV hP hb rev hq
  have hF := (tested_spec (rev := rev) V5.agree_good hV hP hb hq).2.2
  have e : agreed V b rev qs = _ := V5.agree_val V b rev (panesOf V b rev qs)
  generalize (V.certs b rev ((panesOf V b rev qs).map V5.nowPair)).val = u at *
  generalize (V.certs b rev ((panesOf V b rev qs).map V5.oldPair)).val = w at *
  have key := count_three (fun q => decide (¬ ∃ c, Const (dif n v rev) q c)) qs u w (test V b rev qs).val l4.symm l5.symm l1 (by
    refine List.forall₂_iff_get.2 ⟨by simp only [List.length_zip]; omega, fun i i1 i2 => ?_⟩
    obtain ⟨_, hn⟩ := List.forall₂_iff_get.1 hn
    have hn := hn i i1 (by simp only [List.length_zip]; omega)
    simp only [List.get_eq_getElem, List.getElem_zip] at hn ⊢
    intro ht
    rcases hn ht with ha | ha
    · have hv : verdict ((panesOf V b rev qs)[i]'(l3.symm ▸ i1), (u[i]'(l4 ▸ i1), w[i]'(l5 ▸ i1))) = none := by
        rw [← ha]; simp only [e, List.getElem_map, List.getElem_zip]
      by_cases hu : u[i]'(l4 ▸ i1) = false
      · exact Or.inl hu
      by_cases hw : w[i]'(l5 ▸ i1) = false
      · exact Or.inr (Or.inl hw)
      refine Or.inr (Or.inr (decide_eq_true ?_))
      rintro ⟨c, hc⟩
      have H : Four n v rev qs[i] ((panesOf V b rev qs)[i]'(l3.symm ▸ i1)) := by
        have hz : i < (tested V b rev qs).length := by simp only [tested, List.length_zip]; omega
        have := (hF _ (List.getElem_mem hz)).1
        simpa only [tested, List.getElem_zip] using this
      obtain ⟨g1, g2, g3, g4⟩ := (hq.1 _ (List.getElem_mem i1)).1
      have s0 : dif n v rev qs[i].x0 qs[i].z0 = c := hc _ _ le_rfl g1 le_rfl g2 g3
      have s1 : dif n v rev qs[i].x1 qs[i].z1 = c := hc _ _ g1 le_rfl g2 le_rfl g4
      rw [Bool.not_eq_false] at hu hw
      rw [verdict] at hv
      simp only [hu, hw, true_and, now_score g3 H.now0, old_score g3 H.old0, now_score g4 H.now1, old_score g4 H.old1] at hv
      have hs : v.C n rev qs[i].x1 qs[i].z1 - v.C₀ n rev qs[i].x1 qs[i].z1 =
          v.C n rev qs[i].x0 qs[i].z0 - v.C₀ n rev qs[i].x0 qs[i].z0 := s1.trans s0.symm
      rw [ite_eq_left hs] at hv
      cases hv
    · exact Or.inr (Or.inr (decide_eq_true ha)))
  have h5 := nonconst_le factsStmt hV hb rev hq
  have h6 : (2 * a + 2) * v.d = a * v.d + a * v.d + 2 * v.d := by ring
  rw [h6]
  exact key.trans (Nat.add_le_add (Nat.add_le_add c1 c2) h5)

end

end RangeLIS.Corridor.Alg.W5

namespace RangeLIS.Corridor.Alg

open Steps V8 W5

/-- **`ScreenCostStmt`.** -/
theorem screenCostStmt : ScreenCostStmt := by
  intro C n K M D a F S V hp hM hSd hV hP hL hC b v hb rev qs ⟨hq1, hq2, hq3⟩
  have hq : Batch n qs := ⟨hq1, hq2⟩
  have Fr := hV.frame b v hb
  obtain ⟨u1, u2⟩ := le_unit (n := n) hp.D12
  have hund : ∀ l, Alg.undecided l = V8.undecided l := fun l => List.countP_eq_length_filter
  dsimp only
  rw [hund]
  generalize unitU n D = U at *
  rcases Nat.eq_zero_or_pos v.d with h0 | hd
  · rw [Fr.d, h0]
    refine ⟨?_, by rw [screenWith_zero]; simp [V8.undecided]⟩
    have h1 : (screenWith (test V b rev) 0 qs).cost = 1 + (qs.length + 1) := by simp [screenWith]
    have h2 : 2 * (1 + qs.length) ≤ U * (1 + qs.length) := Nat.mul_le_mul_right _ (by omega)
    rw [h1]; omega
  have hbd : b.d ≠ 0 := by rw [Fr.d]; omega
  -- the longest batch
  have hN : 2 * (2 * ((2 * a + 2) * v.d) + 1) ≤ 2 ^ (D - 2) := by
    refine le_trans ?_ ((Nat.mul_le_mul_left (2 * (4 * a + 8)) (hSd b v hb)).trans hM)
    have h1 : 2 * (4 * a + 8) * v.d = 2 * (2 * ((2 * a + 2) * v.d)) + 8 * v.d := by ring
    omega
  have hA : 2 * ((2 * a + 2) * v.d) = (4 * a + 4) * v.d := by ring
  have hF : Few n ((2 * a + 2) * v.d) (test V b rev) := fun hs hh hl =>
    ⟨(test_length factsStmt canonOptStmt V5.agree_good hV hP hb rev hh).1, test_open hV hP hL hb hd rev hh (by omega)⟩
  refine ⟨?_, hA ▸ screenWith_undecided hF hq hbd⟩
  have h1 := screenWith_cost_le hF hq b.d
  rcases Nat.eq_zero_or_pos qs.length with h0 | hm
  · obtain rfl := List.eq_nil_of_length_eq_zero h0
    have h2 : (screenWith (test V b rev) b.d []).cost = 2 := by simp [screenWith]
    rw [h2]
    have : 2 ≤ U * (1 + ([] : List Box).length) := by simp; omega
    omega
  -- one depth
  have hdep : ∀ i ∈ Finset.range (Nat.log 2 qs.length + 2), depthCost (test V b rev) qs.toArray [(0, qs.length - 1)] i ≤
      U * K * (62 * ((4 * a + 4) * v.d) + 64 * D * v.d) + 8 * D * F * v.d := by
    intro i _
    obtain ⟨h3, h4⟩ := spansAt_ok hF hq (spansOK_start hm) (by simp) i
    have h5 : (spansAt (test V b rev) qs.toArray i [(0, qs.length - 1)]).length ≤ (4 * a + 4) * v.d := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have : 1 * 1 ≤ (4 * a + 4) * v.d := Nat.mul_le_mul (by omega) hd
        simpa [spansAt] using this
      · exact (spansAt_le hF hq (spansOK_start hm) (by simp) hi).trans hA.le
    unfold depthCost
    split_ifs with hne
    · exact Nat.zero_le _
    · have h6 := List.length_pos_iff.2 hne
      have h7 := test_cost hV hP hL hC hb hd rev hp.D12 u2 (hq.hull h3) (by rw [List.length_map]; exact h6) (by rw [List.length_map]; omega)
      rw [List.length_map] at h7
      refine h7.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ h5) _)) _)
  have h2 : ∑ i ∈ Finset.range (Nat.log 2 qs.length + 2), depthCost (test V b rev) qs.toArray [(0, qs.length - 1)] i ≤ _ :=
    Finset.sum_le_card_nsmul _ _ _ hdep
  rw [Finset.card_range, smul_eq_mul] at h2
  have hlog : Nat.log 2 qs.length + 2 ≤ D := by
    have := Nat.log_mono_right (b := 2) hq3
    rw [Nat.log_pow Nat.one_lt_two] at this
    have := hp.D12
    omega
  have h3 := h2.trans (Nat.mul_le_mul_right _ hlog)
  have h4 : D * (U * K * (62 * ((4 * a + 4) * v.d) + 64 * D * v.d) + 8 * D * F * v.d) =
      D * (U * K * (62 * (4 * a + 4) + 64 * D) + 8 * D * F) * v.d := by ring
  rw [h4] at h3
  have h5 : Nat.log 2 qs.length ≤ qs.length := Nat.log_le_self _ _
  have h6 : 1000 * (1 + qs.length) ≤ U * (1 + qs.length) := Nat.mul_le_mul_right _ u1
  omega

end RangeLIS.Corridor.Alg
