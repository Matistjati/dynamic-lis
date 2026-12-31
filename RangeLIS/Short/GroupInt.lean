import RangeLIS.Short.GroupIntEnds

/-!
# Short proof: lem:group-intervals, the whole program with explicit numbers

`intsG_spec`: `intsG` finds the runs on all intervals, at most `ℓ + 6k`, in the time `intN`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (batchT batch_ok batch_cost tot mergeT mergeT_spec splits_one Runs runs_length vary full feas_full Ordered Screen Piece Box Turn Fits kids own cutLow cutHigh kids_length kids_pairwise mem_kids own_le_length splits_append)
open RangeLIS.Curve.High (sumL sumL_cons)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Short.Pass

/-- The intervals of one depth, at most. -/
def manyB (ω cφ k kf l ν : ℕ) : ℕ := l + 2 * (ν + refN ω cφ k kf)

/-- The time for `l` intervals with `ν` runs. -/
def intN (n ω κ cφ cρ k kf l ν : ℕ) : ℕ :=
  2 * (bigG (2 * (L n + L k)) ω * groupN κ cφ cρ (l + ν) k kf) + (4 * ν + (16 * ω ^ 4 + 24) * l + 12) + (L n * (bitN n ω κ cφ cρ k kf (manyB ω cφ k kf l ν) ν + 3 * manyB ω cφ k kf l ν + 3) + L n * L n * manyB ω cφ k kf l ν) + 2 * (L n * manyB ω cφ k kf l ν)

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ}

/-- One of the two ends of each interval is a list of questions for lem:group-points. -/
theorem ends_ok (g : Quest → ℤ) (hg : ∀ q : Quest, q.z₁ ≤ q.z₂ → q.z₁ ≤ g q ∧ g q ≤ q.z₂) {qs : List Quest} (hqs : ∀ q ∈ qs, q.Ok C W (X.group f) D f u) (o : qs.Pairwise Quest.Before) :
    (∀ q ∈ qs.map fun q => (⟨q.i, g q, g q, q.lo, q.up, q.runs⟩ : Quest), Quest.Half C W (X.group f) D f u q ∧ q.z₁ = q.z₂) ∧ (qs.map fun q => (⟨q.i, g q, g q, q.lo, q.up, q.runs⟩ : Quest)).Pairwise Quest.Before := by
  refine ⟨fun q' hq' => ?_, List.pairwise_map.2 (o.imp_of_mem fun {q q'} hq hq' h => ⟨h.1, ?_, h.2.2⟩)⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
    have h := Quest.Ok.half (hqs q hq)
    have k := hg q h.range.2.2.1
    refine ⟨⟨⟨h.range.1, h.range.2.1.trans k.1, le_rfl, k.2.trans h.range.2.2.2⟩, fun r hr => ?_, fun r hr => ?_, h.runs, fun j t ls h1 h2 ⟨z, z1, z2, hz⟩ => h.most j t ls h1 h2 ⟨z, k.1.trans z1, z2.trans k.2, hz⟩⟩, rfl⟩
    · obtain ⟨a, b1, c⟩ := h.lo r hr; exact ⟨a, b1, c.trans k.1⟩
    · obtain ⟨a, b1, c⟩ := h.up r hr; exact ⟨a, b1, k.2.trans c⟩
  · have a := (hg q (hqs q hq).range.2.2.1).2
    have c := (hg q' (hqs q' hq').range.2.2.1).1
    exact a.trans (h.2.1.trans c)

/-- **lem:group-intervals**, with explicit numbers. -/
theorem intsG_spec (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (hω : 1 ≤ ω) {qs : List Quest} (hqs : ∀ q ∈ qs, q.Ok C W (X.group f) D f u) (o : qs.Pairwise Quest.Before) (len : qs.length ≤ (n + 1) ^ 2) :
    let r := intsG (stationOf n C W K X u D f) qs
    List.Forall₂ (fun (q : Quest) P => Runs (fun z => C.F D f q.i z - C.F u f q.i z) q.z₁ q.z₂ P) qs r.val ∧
      r.cost ≤ intN n ω κ cφ cρ (C.I.own W u D).length (C.evts W u D f) qs.length (qs.map fun q => q.runs.length).sum := by
  classical
  set Y := stationOf n C W K X u D f with hY
  set k := (C.I.own W u D).length with hk
  set kf := C.evts W u D f with hkf
  set ν := (qs.map fun q => q.runs.length).sum with hν
  set N := manyB ω cφ k kf qs.length ν with hN
  have hN' : N = qs.length + 2 * (ν + refN ω cφ k kf) := rfl
  -- both ends
  obtain ⟨a1, a2⟩ := ends_ok (f := f) (u := u) (D := D) (X := X) (W := W) Quest.z₁ (fun q h => ⟨le_rfl, h⟩) hqs o
  obtain ⟨b1, b2⟩ := ends_ok (f := f) (u := u) (D := D) (X := X) (W := W) Quest.z₂ (fun q h => ⟨h, le_rfl⟩) hqs o
  change (∀ q ∈ qs.map Quest.fst, _) at a1
  change (qs.map Quest.fst).Pairwise _ at a2
  change (∀ q ∈ qs.map Quest.lst, _) at b1
  change (qs.map Quest.lst).Pairwise _ at b2
  obtain ⟨p1, p2⟩ := pointsG_spec A hf hω a1 a2 (by rw [List.length_map]; exact len)
  obtain ⟨q1, q2⟩ := pointsG_spec A hf hω b1 b2 (by rw [List.length_map]; exact len)
  have e1 : ((qs.map Quest.fst).map fun q => q.runs.length).sum = ν := by rw [List.map_map]; rfl
  have e2 : ((qs.map Quest.lst).map fun q => q.runs.length).sum = ν := by rw [List.map_map]; rfl
  rw [List.length_map, e1] at p2
  rw [List.length_map, e2] at q2
  have p1 := List.forall₂_map_left_iff.1 p1
  have q1 := List.forall₂_map_left_iff.1 q1
  set P := (pointsG Y (qs.map Quest.fst)).val with hP
  set Q := (pointsG Y (qs.map Quest.lst)).val with hQ
  have lP : qs.length = P.length := p1.length_eq
  have lQ : qs.length = Q.length := q1.length_eq
  -- the intervals
  obtain ⟨z1, z1'⟩ := zipT_spec Prod.mk P Q
  obtain ⟨z2, z2'⟩ := zipT_spec Prod.mk qs (List.zipWith Prod.mk P Q)
  set E := List.zipWith Prod.mk qs (List.zipWith Prod.mk P Q) with hE
  have lE : E.length = qs.length := by simp only [hE, List.length_zipWith]; omega
  have first : ∀ i (h : i < qs.length), let S := firstBit (E[i]'(by omega))
      (S.val.i = qs[i].i ∧ S.val.a.z = qs[i].z₁ ∧ S.val.b.z = qs[i].z₂) ∧ BitOk C W (X.group f) D f u n 2 S.val ∧ S.val.runs.length ≤ qs[i].runs.length ∧ S.cost ≤ 4 * qs[i].runs.length + 4 := fun i h => by
    have x := p1.get (i := i) h (by omega)
    have y := q1.get (i := i) h (by omega)
    simp only [List.get_eq_getElem] at x y
    obtain ⟨g1, g2, g3, g4⟩ := firstBit_spec A hf (hqs _ (List.getElem_mem h)) x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2
    have e : E[i]'(by omega) = (qs[i], P[i]'(by omega), Q[i]'(by omega)) := by simp [hE]
    rw [e]
    exact ⟨⟨g1.1, by rw [g1.2.1]; exact x.1.2, by rw [g1.2.2]; exact y.1.2⟩, g2, g3, g4⟩
  set Bs := E.map fun x => (firstBit x).val with hBs
  have lB : Bs.length = qs.length := by rw [hBs, List.length_map, lE]
  have getB : ∀ i (h : i < Bs.length), Bs[i] = (firstBit (E[i]'(by omega))).val := fun i h => by simp [hBs]
  have rg := range_ok A
  have two : (2 * n : ℤ) ≤ 2 ^ L n := by
    have := Curve.Text.lt_L n
    have : 2 * n ≤ 2 ^ L n := by omega
    exact_mod_cast this
  have start : BitInv C W (X.group f) u D f n N ν (L n) Bs := by
    refine ⟨fun S hS => ?_, le_rfl, fun S hS => ?_, List.pairwise_iff_getElem.2 fun i j hi hj ij => ?_, ?_, by omega⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hS
      rw [getB i hi, show L n + 2 - L n = 2 by omega]
      exact (first i (by omega)).2.1
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hS
      have f1 := (first i (by omega)).1
      have r := (hqs _ (List.getElem_mem (by omega : i < qs.length))).range
      rw [getB i hi, f1.2.1, f1.2.2]
      exact ⟨by omega, le_trans (by norm_num) (Curve.Text.six_le n)⟩
    · have f1 := (first i (by omega)).1
      have f2 := (first j (by omega)).1
      have := List.pairwise_iff_getElem.1 o i j (by omega) (by omega) ij
      unfold Bit.Before
      rw [getB i hi, getB j hj, f1.1, f1.2.2, f2.1, f2.2.1]
      exact ⟨this.1, this.2.1⟩
    · unfold bitBreaks
      rw [hν]
      refine List.Forall₂.sum_le_sum (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_iff_get.2 ⟨lB, fun i h1 h2 => ?_⟩)))
      have := (first i h2).2.2.1
      simp only [List.get_eq_getElem, getB i h1]
      omega
  -- the depths
  have step := fun d Ms (hM : BitInv C W (X.group f) u D f n N ν (d + 1) Ms) => bit_step A hf hω (N := N) (ν := ν) (by show 2 * (ν + refN ω cφ k kf) ≤ N; omega) hM
  have r1 := batch_ok (turn := bitT Y) (glue := fun _ => appendL) (Ok := BitRuns C u D f) (Inv := BitInv C W (X.group f) u D f n N ν)
    (fun Ms hM => by
      match Ms, hM with
      | [], _ => rfl
      | S :: Ms, hM => exact absurd (hM.short S List.mem_cons_self).2 (by omega)) (fun d Ms _ hM => (step d Ms hM).1) (L n) Bs start
  obtain ⟨r2, r3⟩ := batch_cost (turn := bitT Y) (Inv := BitInv C W (X.group f) u D f n N ν) (C := bitN n ω κ cφ cρ k kf N ν) (N := N) (Z := N)
    (fun d Ms _ hM => ⟨(step d Ms hM).2, (step d Ms hM).1.2⟩) (L n) Bs start
  set R := (batchT (bitT Y) (fun _ => appendL) (L n) Bs).val with hR
  have lR : Bs.length = R.length := r1.length_eq
  -- the last ends
  obtain ⟨z3, z3'⟩ := zipT_spec Prod.mk Bs R
  set Z := List.zipWith Prod.mk Bs R with hZ
  have lZ : Z.length = qs.length := by simp only [hZ, List.length_zipWith]; omega
  have last : ∀ i (h : i < qs.length), let r := closeBit Y (Z[i]'(by omega))
      Runs (fun z => C.F D f qs[i].i z - C.F u f qs[i].i z) qs[i].z₁ qs[i].z₂ r.val ∧ r.cost ≤ 2 * (R[i]'(by omega)).length + (16 * ω ^ 4 + 6) := fun i h => by
    have x := r1.get (i := i) (by omega) (by omega)
    simp only [List.get_eq_getElem] at x
    obtain ⟨g1, g2⟩ := closeBit_spec (K := K) A hf hω (start.ok _ (List.getElem_mem (by omega : i < Bs.length))) x
    have e : Z[i]'(by omega) = (Bs[i]'(by omega), R[i]'(by omega)) := by simp [hZ]
    have f1 := (first i h).1
    rw [← getB i (by omega)] at f1
    rw [f1.1, f1.2.1, f1.2.2] at g1
    rw [e]; exact ⟨g1, g2⟩
  have nY : Y.n = n := rfl
  intro r
  have val : r.val = Z.map fun x => (closeBit Y x).val := by
    show (intsG Y qs).val = _
    simp only [intsG, val_bind, val_mapL, val_traverseL, ← hP, ← hQ, z1, z2, ← hE, ← hBs, nY, ← hR, z3, ← hZ]
  have cost : r.cost = (qs.length + 1) + ((pointsG Y (qs.map Quest.fst)).cost + ((qs.length + 1) + ((pointsG Y (qs.map Quest.lst)).cost + ((zipT Prod.mk P Q).cost + ((zipT Prod.mk qs (List.zipWith Prod.mk P Q)).cost + (((E.map fun x => (firstBit x).cost).sum + E.length + 1) +
      ((batchT (bitT Y) (fun _ => appendL) (L n) Bs).cost + ((zipT Prod.mk Bs R).cost + ((Z.map fun x => (closeBit Y x).cost).sum + Z.length + 1))))))))) := by
    show (intsG Y qs).cost = _
    simp only [intsG, cost_bind, val_bind, val_mapL, cost_mapL, val_traverseL, cost_traverseL, ← hP, ← hQ, z1, z2, ← hE, ← hBs, nY, ← hR, z3, ← hZ]
  refine ⟨?_, ?_⟩
  · rw [val]
    refine List.forall₂_iff_get.2 ⟨by rw [List.length_map, lZ], fun i h1 h2 => ?_⟩
    simpa using (last i h1).1
  · have le : ∀ {α : Type} (g : α → ℕ) (c c' : ℕ) {A : List ℕ} {B : List α}, List.Forall₂ (fun a S => a ≤ c * g S + c') A B → A.sum ≤ c * (B.map g).sum + c' * B.length := by
      intro α g c c' A B h
      induction h with
      | nil => simp
      | cons a _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, Nat.mul_add] at ih ⊢; omega
    have c1 : (E.map fun x => (firstBit x).cost).sum ≤ 4 * ν + 4 * qs.length :=
      le (fun q : Quest => q.runs.length) 4 4 (List.forall₂_iff_get.2 ⟨by rw [List.length_map, lE], fun i h1 h2 => by simpa using (first i h2).2.2.2⟩)
    have c2 : (Z.map fun x => (closeBit Y x).cost).sum ≤ 2 * tot R + (16 * ω ^ 4 + 6) * R.length :=
      le List.length 2 (16 * ω ^ 4 + 6) (List.forall₂_iff_get.2 ⟨by rw [List.length_map, lZ]; omega, fun i h1 h2 => by simpa using (last i (by omega)).2⟩)
    have dY : depthOf Y = 2 * (L n + L k) := rfl
    rw [dY] at p2 q2
    rw [← lR, lB] at c2
    have l2 : (16 * ω ^ 4 + 24) * qs.length = (16 * ω ^ 4 + 6) * qs.length + 18 * qs.length := by ring
    rw [cost]
    unfold intN
    rw [← hN]
    rw [← hk, ← hkf, ← hY] at p2 q2
    omega
end

end RangeLIS.Short.Grp
