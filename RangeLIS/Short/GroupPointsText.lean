import RangeLIS.Short.GroupPointsMain

/-!
# Short proof: lem:group-points, the theorem

`pointsG_spec` for questions of which fewer than half of the layers are lost; `points_text`: the statement of the contract with `≲` as a power of `L`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot Path Box Ordered)
open RangeLIS.Curve.High (sumL joinL joinL_spec shareL_spec)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.Short.Pass

theorem sum_lin (qs : List Quest) (a b : ℕ) (F : Quest → ℕ) (h : ∀ q ∈ qs, F q ≤ a + b * q.runs.length) : (qs.map F).sum ≤ a * qs.length + b * (qs.map fun q => q.runs.length).sum := by
  refine (List.sum_le_sum h).trans ?_
  rw [List.sum_map_add, List.sum_map_mul_left]
  simp [mul_comm]

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ}

/-- **lem:group-points**, with half of the layers. -/
theorem pointsG_spec (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (hω : 1 ≤ ω) {qs : List Quest} (hqs : ∀ q ∈ qs, Quest.Half C W (X.group f) D f u q ∧ q.z₁ = q.z₂) (o : qs.Pairwise Quest.Before) (len : qs.length ≤ (n + 1) ^ 2) :
    let Y := stationOf n C W K X u D f
    List.Forall₂ (fun q x => (x.i = q.i ∧ x.z = q.z₁) ∧ RepOk C W (X.group f) D f x ∧ Told C W (X.group f) D f q x) qs (pointsG Y qs).val ∧
      (pointsG Y qs).cost ≤ bigG (depthOf Y) ω * groupN κ cφ cρ (qs.length + (qs.map fun q => q.runs.length).sum) (C.I.own W u D).length (C.evts W u D f) := by
  classical
  intro Y
  obtain ⟨l1, l2⟩ := lists_spec A hf hω hqs o len
  have qt := fun q hq => questT_spec A hf (hqs q hq).1
  set I := qs.map fun q => (questT Y q).val with hI
  set P := bigP (depthOf Y) ω with hP
  set R := (qs.map fun q => q.runs.length).sum with hR
  have L2 : (Curve.One.byT (keyOf Y) (fun _ => termT Y (depthOf Y)) (depthOf Y) 0 (keyMax Y) I.flatten).cost ≤ P * (ω * κ * (7 * (ω * ω) * (C.I.own W u D).length + cφ * (ω * ω * C.evts W u D f)) + cρ * (ω * ω * C.evts W u D f)) + sumL I.flatten (itemPrice (depthOf Y) ω κ) + (9 * depthOf Y + 1) * I.flatten.length + 1 := l2
  clear l2
  obtain ⟨j1, j2⟩ := joinL_spec I
  obtain ⟨z1, z2⟩ := zipT_spec Prod.mk I.flatten (Curve.One.byT (keyOf Y) (fun _ => termT Y (depthOf Y)) (depthOf Y) 0 (keyMax Y) I.flatten).val
  have zp := zip_pairs l1
  obtain ⟨s1, s2, s3⟩ := shareL_spec I _ zp
  set B := (List.zipWith Prod.mk I.flatten (Curve.One.byT (keyOf Y) (fun _ => termT Y (depthOf Y)) (depthOf Y) 0 (keyMax Y) I.flatten).val) with hB
  set G := (Curve.High.shareL I B).val with hG
  have lB : B.length = I.flatten.length := zp.length_eq.symm
  have lG : G.length = qs.length := by rw [← s1.length_eq, hI, List.length_map]
  obtain ⟨y1, y2⟩ := zipT_spec repOf qs (G.map fun g => (pickT g).val)
  have lI : I.length = qs.length := by rw [hI, List.length_map]
  have lJ : I.flatten.length ≤ ω * ω * qs.length := by
    rw [List.length_flatten, hI, List.map_map]
    have := sum_lin qs (ω * ω) 0 (fun q => (questT Y q).val.length) fun q hq => (qt q hq).2.2.2.1.trans (Nat.le_add_right _ _)
    simpa [Function.comp_def] using this
  have eJ : sumL I List.length = I.flatten.length := by rw [List.length_flatten]
  have cq : (qs.map fun q => (questT Y q).cost).sum ≤ 14 * ω ^ 3 * qs.length + 4 * ω ^ 3 * R := sum_lin qs _ _ _ fun q hq => by
    refine (qt q hq).2.2.2.2.trans ?_
    have a1 : ω * ω ≤ ω ^ 3 := by nlinarith [Nat.mul_le_mul_left (ω * ω) hω]
    have a2 : ω ≤ ω ^ 3 := le_trans (Nat.le_mul_of_pos_left _ hω) a1
    have a3 := Nat.mul_le_mul_right q.runs.length a1
    have e : ω + ω * ω * (3 * ω + 4 * q.runs.length + 8) + 2 = ω + 3 * ω ^ 3 + 4 * (ω * ω * q.runs.length) + 8 * (ω * ω) + 2 := by ring
    have e' : 14 * ω ^ 3 + 4 * ω ^ 3 * q.runs.length = 14 * ω ^ 3 + 4 * (ω ^ 3 * q.runs.length) := by ring
    rw [e, e']; omega
  have ci : sumL I.flatten (itemPrice (depthOf Y) ω κ) ≤ ω ^ 3 * κ * P * 4 * qs.length + ω ^ 3 * κ * P * R := by
    unfold sumL
    rw [List.map_flatten, List.sum_flatten, hI, List.map_map, List.map_map]
    refine sum_lin qs _ _ _ fun q hq => ?_
    obtain ⟨t1, -, -, t4, -⟩ := qt q hq
    have : ((questT Y q).val.map (itemPrice (depthOf Y) ω κ)).sum ≤ (questT Y q).val.length * (P * (ω * κ) * (4 + q.runs.length)) := by
      rw [← smul_eq_mul]
      refine (List.sum_le_card_nsmul _ _ fun v hv => ?_).trans (by rw [List.length_map])
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (t1 x hx).runs.2 _)
    refine this.trans ((Nat.mul_le_mul_right _ t4).trans (le_of_eq ?_))
    ring
  have cp : (G.map fun g => (pickT g).cost).sum = I.flatten.length + qs.length := by
    have : ∀ g ∈ G, (pickT g).cost = g.length + 1 := fun g _ => (pick_spec g).1
    rw [List.map_congr_left this, List.sum_map_add, ← lG, ← lB, ← s3, List.length_flatten]; simp
  have run : (pointsG Y qs).val = List.zipWith repOf qs (G.map fun g => (pickT g).val) ∧
      (pointsG Y qs).cost ≤ (qs.map fun q => (questT Y q).cost).sum + (Curve.One.byT (keyOf Y) (fun _ => termT Y (depthOf Y)) (depthOf Y) 0 (keyMax Y) I.flatten).cost + 6 * I.flatten.length + 10 * qs.length + 6 := by
    unfold pointsG
    simp only [val_bind, cost_bind, val_traverseL, cost_traverseL, ← hI, j1, j2, z1, ← hB, s2, ← hG, y1, cp, eJ, lI, lG]
    exact ⟨trivial, by omega⟩
  refine ⟨?_, ?_⟩
  · rw [run.1]
    refine reps_all (P := fun q g => List.Forall₂ (fun x p => p.1 = x ∧ Says C W D f (qOf x) x p.2) (questT Y q).val g) ?_ fun q hq g hg => ?_
    · rw [hI] at s1; exact List.forall₂_map_left_iff.1 s1
    · obtain ⟨g1, g2⟩ := rows_back hg
      obtain ⟨t1, t2, t3, -⟩ := qt q hq
      rw [g1]
      refine rep_right A hf (hqs q hq).1 (hqs q hq).2 t1 t2 t3 ?_
      exact forall_imp_mem g2 fun x hx r h => says_same (t1 x hx).same h
  · refine le_trans ?_ (time_sum (P := P) hω A.size.2.2 (by rw [hP]; unfold bigP big; exact Nat.one_le_iff_ne_zero.2 (by positivity)))
    refine run.2.trans ?_
    have k1 := A.size.2.2
    have a1 : ω * ω ≤ ω ^ 3 := by nlinarith [Nat.mul_le_mul_left (ω * ω) hω]
    have o3 : 1 ≤ ω ^ 3 := Nat.one_le_pow _ _ hω
    have m1 : I.flatten.length ≤ ω ^ 3 * qs.length := lJ.trans (Nat.mul_le_mul_right _ a1)
    have m2 : qs.length ≤ ω ^ 3 * qs.length := Nat.le_mul_of_pos_left _ o3
    have m3 := Nat.mul_le_mul_left (9 * depthOf Y + 1) m1
    have m4 : ω ^ 3 * (32 + 9 * depthOf Y) * (qs.length + R) ≤ ω ^ 3 * κ * (32 + 9 * depthOf Y) * (qs.length + R) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ k1))
    have e : ω ^ 3 * κ * (32 + 9 * depthOf Y + 4 * P) * (qs.length + R) = ω ^ 3 * κ * (32 + 9 * depthOf Y) * (qs.length + R) + ω ^ 3 * κ * P * 4 * qs.length + ω ^ 3 * κ * P * R + 3 * (ω ^ 3 * κ * P * R) := by ring
    have e2 : ω ^ 3 * (32 + 9 * depthOf Y) * (qs.length + R) = (9 * depthOf Y + 1) * (ω ^ 3 * qs.length) + 31 * (ω ^ 3 * qs.length) + 32 * (ω ^ 3 * R) + 9 * depthOf Y * (ω ^ 3 * R) := by ring
    have e3 : 14 * ω ^ 3 * qs.length + 4 * ω ^ 3 * R = 14 * (ω ^ 3 * qs.length) + 4 * (ω ^ 3 * R) := by ring
    omega

end

end RangeLIS.Short.Grp
