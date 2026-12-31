import RangeLIS.PaperText.FTimeCuts

/-!
# The division of `lem:tiling` as a counted program: the pieces
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (back back_spec)

variable {R S : ℕ} {X s c : ℤ} {T K : Finset ℤ} {p : ℤ × ℤ}

theorem pairsT_spec : ∀ l : List ℤ, (pairsT l).val = l.zip l.tail ∧ (pairsT l).cost ≤ l.length + 1
  | [] => by simp [pairsT]
  | [a] => by simp [pairsT]
  | a :: b :: l => by
    obtain ⟨h1, h2⟩ := pairsT_spec (b :: l)
    simp only [pairsT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, h1, List.tail_cons, List.zip_cons_cons, List.length_cons] at h2 ⊢
    exact ⟨trivial, by omega⟩

theorem hasT_spec (x : ℤ) : ∀ l : List ℤ, (hasT x l).val = decide (x ∈ l) ∧ (hasT x l).cost ≤ l.length + 1
  | [] => by simp [hasT]
  | y :: l => by
    obtain ⟨h1, h2⟩ := hasT_spec x l
    simp only [hasT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, List.length_cons, List.mem_cons]
    split_ifs with c
    · exact ⟨by simp [c], by omega⟩
    · exact ⟨by rw [h1]; simp [c], by omega⟩

theorem freshT_spec (M : List ℤ) : ∀ Ls : List (ℤ × ℤ), (freshT M Ls).val = Ls.filter (fun L => decide (L.1 ∉ M)) ∧ (freshT M Ls).cost ≤ 1 + Ls.length * (M.length + 2)
  | [] => by simp [freshT]
  | L :: Ls => by
    obtain ⟨h1, h2⟩ := freshT_spec M Ls
    obtain ⟨g1, g2⟩ := hasT_spec L.1 M
    simp only [freshT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, h1, g1, List.length_cons, Nat.succ_mul]
    refine ⟨?_, by omega⟩
    by_cases c : L.1 ∈ M
    · rw [List.filter_cons_of_neg (by simpa using c)]; simp [c]
    · rw [List.filter_cons_of_pos (by simpa using c)]; simp [c]

theorem putP_spec (L : ℤ × ℤ) : ∀ {Ms : List (ℤ × ℤ)}, (Ms.Pairwise fun a b => a.2 ≤ b.2) →
    ((putP L Ms).val.Pairwise fun a b => a.2 ≤ b.2) ∧ (putP L Ms).val.Perm (L :: Ms) ∧ (putP L Ms).cost ≤ Ms.length + 1
  | [], _ => by simp [putP]
  | M :: Ms, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    simp only [putP, val_bind, cost_bind, cost_tick]
    split_ifs with a
    · refine ⟨List.pairwise_cons.2 ⟨fun z hz => ?_, h⟩, .refl _, by simp⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact a
      · exact a.trans (h1 z hz)
    · obtain ⟨g1, g2, g3⟩ := putP_spec L h2
      simp only [val_bind, val_pure, cost_bind, cost_pure, List.length_cons]
      refine ⟨List.pairwise_cons.2 ⟨fun z hz => ?_, g1⟩, (g2.cons M).trans (.swap L M Ms), by omega⟩
      rcases List.mem_cons.1 (g2.mem_iff.1 hz) with rfl | hz
      · exact (not_le.1 a).le
      · exact h1 z hz

theorem putAllP_spec : ∀ {Ls Ms : List (ℤ × ℤ)}, (Ms.Pairwise fun a b => a.2 ≤ b.2) →
    ((putAllP Ls Ms).val.Pairwise fun a b => a.2 ≤ b.2) ∧ (putAllP Ls Ms).val.Perm (Ls ++ Ms) ∧ (putAllP Ls Ms).cost ≤ 1 + Ls.length * (Ls.length + Ms.length + 2)
  | [], Ms, h => by simp [putAllP, h]
  | L :: Ls, Ms, h => by
    obtain ⟨a1, a2, a3⟩ := putP_spec L h
    obtain ⟨b1, b2, b3⟩ := putAllP_spec (Ls := Ls) a1
    have l := a2.length_eq
    simp only [putAllP, val_bind, cost_bind, cost_tick, List.length_cons] at l ⊢
    refine ⟨b1, b2.trans ((a2.append_left Ls).trans List.perm_middle), ?_⟩
    rw [l] at b3
    nlinarith

theorem zip_tail_inc : ∀ {l : List ℤ}, l.Pairwise (· < ·) → (l.zip l.tail).Pairwise fun a b => a.1 < b.1 ∧ a.2 < b.2
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: l, h => by
    rw [List.tail_cons, List.zip_cons_cons, List.pairwise_cons]
    have h2 := (List.pairwise_cons.1 h).2
    refine ⟨fun p hp => ?_, zip_tail_inc h2⟩
    obtain ⟨p1, p2, p3, -⟩ := zip_tail_spec h2 p hp
    have b1 := (List.pairwise_cons.1 h).1 b List.mem_cons_self
    have q1 : b ≤ p.1 := by
      rcases List.mem_cons.1 p1 with e | e
      · exact e.ge
      · exact ((List.pairwise_cons.1 h2).1 _ e).le
    exact ⟨by change a < _; omega, by change b < _; omega⟩

/-- What the program returns. -/
structure Divided (R S : ℕ) (X : ℤ) (T : Finset ℤ) (A : Array ℤ) (Ps : List (ℤ × ℤ)) : Prop where
  cuts : A = ((mainCuts R S X T).sort (· ≤ ·)).toArray
  nodup : Ps.Nodup
  order : Ps.Pairwise fun L L' => L.2 ≤ L'.2
  mem : ∀ L, L ∈ Ps ↔ (L ∈ slabs (mainCuts R S X T) ∧ ∃ s ∈ T, s ≤ L.1) ∨ L ∈ finePieces R S X T

/-- **The division of the text, in `O(R⁴)` steps**, for at most `R³` sources and `X ≤ 12RS²`. -/
theorem divideT_spec (hR : 1 ≤ R) (hS : 1 ≤ S) (hX : 0 ≤ X) (hn : X ≤ 12 * (R * S ^ 2 : ℕ)) (hr : T.card ≤ R ^ 3) (hT : ∀ t ∈ T, 0 ≤ t ∧ t ≤ X) :
    let q := divideT R S X (T.sort (· ≤ ·)); Divided R S X T q.val.1 q.val.2 ∧ q.cost ≤ 2000 * R ^ 4 := by
  intro q
  obtain ⟨m1, m2, m3⟩ := mainT_spec hR hS hX hn hr
  have R34 : R ^ 3 ≤ R ^ 4 := Nat.pow_le_pow_right hR (by norm_num)
  have R14 : R ≤ R ^ 4 := Nat.le_self_pow (by norm_num) R
  have R04 : 1 ≤ R ^ 4 := Nat.one_le_pow _ _ hR
  have R13 : R ≤ R ^ 3 := Nat.le_self_pow (by norm_num) R
  rcases hl : T.sort (· ≤ ·) with - | ⟨s, V⟩
  · -- no source, no piece
    have T0 : T = ∅ := eq_empty_iff_forall_notMem.2 fun t ht => by
      have := (mem_sort (· ≤ ·)).2 ht; rw [hl] at this; exact absurd this List.not_mem_nil
    have ev : q.val = (((mainCuts R S X T).sort (· ≤ ·)).toArray, []) := by simp only [q, divideT, hl, val_bind, val_toArrayL, val_pure, ← m1]
    have ec : q.cost = (mainT R S X []).cost + (((mainT R S X []).val).length + 1) := by simp only [q, divideT, hl, cost_bind, cost_toArrayL, cost_pure, Nat.add_zero]
    rw [hl] at m1 m3
    refine ⟨?_, ?_⟩
    · rw [ev]
      refine ⟨rfl, List.nodup_nil, List.Pairwise.nil, fun L => ⟨fun h => absurd h List.not_mem_nil, ?_⟩⟩
      rintro (⟨-, s, hs, -⟩ | h)
      · rw [T0] at hs; exact absurd hs (notMem_empty _)
      · obtain ⟨h1, h2⟩ := mem_filter.1 h
        rcases mem_union.1 (mem_slabs.1 h1).1 with h | h
        · exact absurd h h2
        · rw [T0] at h; exact absurd h (notMem_empty _)
    · rw [ec, m1, length_sort]; omega
  have hs : ∀ t ∈ T, s ≤ t := fun t ht => by
    have srt := sort_lt T
    rw [hl] at srt
    rcases List.mem_cons.1 (hl ▸ (mem_sort (· ≤ ·)).2 ht) with rfl | h
    · exact le_rfl
    · exact ((List.pairwise_cons.1 srt).1 t h).le
  have sT : s ∈ T := (mem_sort (· ≤ ·)).1 (hl ▸ List.mem_cons_self)
  set M := (mainCuts R S X T).sort (· ≤ ·) with hM
  obtain ⟨k1, k2, k3, k4⟩ := insAllT_spec (xs := M) (sort_lt T)
  have hK : (insAllT M (T.sort (· ≤ ·))).val = (mainCuts R S X T ∪ T).sort (· ≤ ·) := eq_sort k1 fun y => by rw [k2, hM, mem_sort, mem_sort, mem_union]
  set K := (mainCuts R S X T ∪ T).sort (· ≤ ·) with hKd
  obtain ⟨p1, p2⟩ := pairsT_spec M
  obtain ⟨q1, q2⟩ := pairsT_spec K
  obtain ⟨f1, f2⟩ := freshT_spec M (pairsT K).val
  have incM := zip_tail_inc (sort_lt (mainCuts R S X T))
  have incK := zip_tail_inc (sort_lt (mainCuts R S X T ∪ T))
  rw [← hM] at incM
  rw [← hKd] at incK
  set F := (freshT M (pairsT K).val).val with hF
  have Fo : F.Pairwise fun a b => a.2 ≤ b.2 := by rw [f1, q1]; exact (incK.sublist List.filter_sublist).imp fun h => h.2.le
  set N := (pairsT M).val.filter fun L => decide (s ≤ L.1) with hN
  obtain ⟨r1, r2, r3⟩ := putAllP_spec (Ls := N) Fo
  rw [hl] at m1 m3 hK k3 k4
  have ev : q.val = (M.toArray, (putAllP N F).val) := by
    simp only [q, divideT, hl, val_bind, val_toArrayL, val_pure, val_filterL, m1, hK, hN, hF]
  have ec : q.cost = (mainT R S X (s :: V)).cost + (M.length + 1 + ((insAllT M (s :: V)).cost + ((pairsT M).cost + ((pairsT M).val.length + 1 + ((pairsT K).cost + ((freshT M (pairsT K).val).cost + (putAllP N F).cost)))))) := by
    simp only [q, divideT, hl, cost_bind, cost_toArrayL, cost_pure, cost_filterL, val_filterL, m1, hK, hN, hF, Nat.add_zero]
  have memN : ∀ L, L ∈ N ↔ L ∈ slabs (mainCuts R S X T) ∧ s ≤ L.1 := fun L => by
    rw [hN, List.mem_filter, p1, decide_eq_true_eq]; exact and_congr_left fun _ => mem_pathOf
  have memF : ∀ L, L ∈ F ↔ L ∈ finePieces R S X T := fun L => by
    rw [f1, List.mem_filter, q1, decide_eq_true_eq, hM, mem_sort]
    unfold finePieces
    rw [mem_filter]; exact and_congr_left fun _ => mem_pathOf
  refine ⟨?_, ?_⟩
  · rw [ev]
    refine ⟨rfl, r2.nodup_iff.2 (List.nodup_append.2 ⟨?_, ?_, ?_⟩), r1, fun L => ?_⟩
    · rw [hN, p1]; exact (incM.sublist List.filter_sublist).imp fun h e => by rw [e] at h; exact lt_irrefl _ h.1
    · rw [f1, q1]; exact (incK.sublist List.filter_sublist).imp fun h e => by rw [e] at h; exact lt_irrefl _ h.1
    · rintro L hL L' hL' rfl
      exact (mem_filter.1 ((memF L).1 hL')).2 (mem_slabs.1 ((memN L).1 hL).1).1
    · rw [r2.mem_iff, List.mem_append, memN, memF]
      refine or_congr_left (and_congr_right fun _ => ⟨fun h => ⟨s, sT, h⟩, fun ⟨t, ht, h⟩ => (hs t ht).trans h⟩)
  · rw [ec]
    have lM : M.length ≤ 15 * R := by rw [hM, length_sort]; exact m2
    have lV : (s :: V).length ≤ R ^ 3 := by rw [← hl, length_sort]; exact hr
    have lK : K.length ≤ 16 * R ^ 3 := by rw [← hK]; omega
    have lp : (pairsT M).val.length ≤ 15 * R := by rw [p1, List.length_zip]; omega
    have lq : (pairsT K).val.length ≤ 16 * R ^ 3 := by rw [q1, List.length_zip]; omega
    have lN : N.length ≤ 15 * R := (List.length_filter_le _ _).trans lp
    have lF : F.length ≤ 16 * R ^ 3 := by rw [f1]; exact (List.length_filter_le _ _).trans lq
    have t1 : M.length * (M.length + (s :: V).length + 2) ≤ 15 * R * (18 * R ^ 3) := Nat.mul_le_mul lM (by omega)
    have t2 : (pairsT K).val.length * (M.length + 2) ≤ 16 * R ^ 3 * (17 * R) := Nat.mul_le_mul lq (by omega)
    have t3 : N.length * (N.length + F.length + 2) ≤ 15 * R * (33 * R ^ 3) := Nat.mul_le_mul lN (by omega)
    have e1 : 15 * R * (18 * R ^ 3) = 270 * R ^ 4 := by ring
    have e2 : 16 * R ^ 3 * (17 * R) = 272 * R ^ 4 := by ring
    have e3 : 15 * R * (33 * R ^ 3) = 495 * R ^ 4 := by ring
    omega

end RangeLIS.PaperText.Below
