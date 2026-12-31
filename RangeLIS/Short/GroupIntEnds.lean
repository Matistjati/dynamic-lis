import RangeLIS.Short.GroupIntDepth

/-!
# Short proof: lem:group-intervals, before and after the depths

* `firstBit_spec`: a question whose two ends are solved gives a right interval.
* `closeBit_spec`: the last end is added and neighbouring runs are joined.
* `runs_few`: "`ΔF^f_i` is found on all these intervals by runs, at most `ℓ + 6k` in total".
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

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ}

/-- **The interval of a question**, with both ends solved. -/
theorem firstBit_spec (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {q : Quest} (h : q.Ok C W (X.group f) D f u) {r r' : Rep} (r1 : r.i = q.i ∧ r.z = q.z₁) (r2 : RepOk C W (X.group f) D f r) (r3 : Told C W (X.group f) D f (Quest.fst q) r)
    (s1 : r'.i = q.i ∧ r'.z = q.z₂) (s2 : RepOk C W (X.group f) D f r') (s3 : Told C W (X.group f) D f (Quest.lst q) r') :
    let S := firstBit (q, r, r')
    (S.val.i = q.i ∧ S.val.a = r ∧ S.val.b = r') ∧ BitOk C W (X.group f) D f u n 2 S.val ∧ S.val.runs.length ≤ q.runs.length ∧ S.cost ≤ 4 * q.runs.length + 4 := by
  have x1 : siteLo C q.lo ≤ r.x := by
    cases e : q.lo with
    | none => exact (x_in A hf r2).1
    | some l => obtain ⟨a, b1, c⟩ := h.lo l e; exact x_mono A hf a r2 (by omega) (by omega)
  have x2 : r'.x ≤ siteHi C q.up := by
    cases e : q.up with
    | none => exact (x_in A hf s2).2
    | some l => obtain ⟨a, b1, c⟩ := h.up l e; exact x_mono A hf s2 a (by omega) (by omega)
  obtain ⟨c1, c2, c3⟩ := OldRow.cut_spec h.runs x1 x2
  have le := h.range.2.2.1
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨⟨r2, r1.1⟩, ⟨s2, s1.1⟩, by show r.z ≤ r'.z; omega, c1, fun j t ls t1 t2 ⟨z, z1, z2, hz⟩ => ?_⟩, c2, ?_⟩
  · have z1 : r.z ≤ z := z1
    have z2 : z ≤ r'.z := z2
    have a := two_lost A hf (q := Quest.fst q) (q' := Quest.lst q) ⟨rfl, rfl⟩ r2 s2 r3 s3 t1 t2 hz z1 z2
    have c : 4 * lostN C W D f q.lo q.up j t.box ls ≤ ls.length := by
      refine le_trans (le_of_eq ?_) (h.most j t ls t1 t2 ⟨z, by omega, by omega, hz⟩)
      unfold lostN; congr
    refine a.trans (Nat.add_le_add_right ?_ _)
    show lostN C W D f q.lo q.up j t.box ls ≤ _
    omega
  · simp only [firstBit, cost_bind, cost_pure]; omega

/-- **The last end is added.** -/
theorem closeBit_spec (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (hω : 1 ≤ ω) {e : ℕ} {S : Bit} (h : BitOk C W (X.group f) D f u n e S) {P : List Piece} (hP : BitRuns C u D f S P) :
    let r := closeBit (stationOf n C W K X u D f) (S, P)
    Runs (fun z => C.F D f S.i z - C.F u f S.i z) S.a.z S.b.z r.val ∧ r.cost ≤ 2 * P.length + (16 * ω ^ 4 + 6) := by
  obtain ⟨c1, c2⟩ := chgT_spec A hf hω h.lst
  have le := h.le
  have s : Splits (fun z => C.F D f S.i z - C.F u f S.i z) S.b.z S.a.z (P ++ [(S.b.z, S.b.z, C.F D f S.i S.b.z - C.F u f S.i S.b.z)]) := by
    refine splits_append (m := S.b.z - 1) (by omega) (by omega) hP ?_
    rw [show S.b.z - 1 + 1 = S.b.z by omega]
    exact splits_one le_rfl fun i h1 h3 => by rw [le_antisymm h3 h1]
  obtain ⟨m1, m2, -⟩ := mergeT_spec _ rfl s
  simp only [closeBit, val_bind, cost_bind, val_appendL, cost_appendL, c1, List.length_append, List.length_cons, List.length_nil] at m2 ⊢
  exact ⟨m1, by omega⟩

/-- **"at most `ℓ + 6k` in total"** -/
theorem runs_few (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {qs : List Quest} (hqs : ∀ q ∈ qs, q.Ok C W (X.group f) D f u) (o : qs.Pairwise Quest.Before) {R : List (List Piece)}
    (h : List.Forall₂ (fun (q : Quest) P => Runs (fun z => C.F D f q.i z - C.F u f q.i z) q.z₁ q.z₂ P) qs R) : (R.map List.length).sum ≤ qs.length + 6 * (C.I.own W u D).length := by
  have mono : C.fst f ≤ C.fst (f - 1) := by
    have := A.calc_.suffix.1 (f - 1) (by omega)
    rwa [show f - 1 + 1 = f by omega] at this
  have v := masks_sum (fam_path A hf.2).masks Quest.z₁ Quest.z₂ (fun q z => (q.i, z)) (Q := qs) (fun q hq => (hqs q hq).range.2.2.1) (fun _ _ _ _ _ h _ => ⟨le_rfl, h⟩) (o.imp fun h => ⟨h.1, h.2.1⟩)
    (fun q hq t t1 t2 => by
      have r := (hqs q hq).range
      exact feas_full.2 ⟨⟨mono.trans r.1.1, r.1.2⟩, r.2.1.trans t1, t2.trans r.2.2.2⟩)
  have v : sumL qs (fun q => vary (fun z => C.F D f q.i z - C.F u f q.i z) q.z₁ q.z₂) ≤ 2 * (3 * (C.I.own W u D).length) := v
  have key : ∀ {Bs : List Quest} {A : List (List Piece)}, List.Forall₂ (fun (q : Quest) P => Runs (fun z => C.F D f q.i z - C.F u f q.i z) q.z₁ q.z₂ P) Bs A → (∀ B ∈ Bs, B.z₁ ≤ B.z₂) →
      (A.map List.length).sum ≤ Bs.length + sumL Bs fun q => vary (fun z => C.F D f q.i z - C.F u f q.i z) q.z₁ q.z₂ := by
    intro Bs A h
    induction h with
    | nil => intro _; simp
    | @cons B P Bs A a _ ih =>
      intro le
      have ih := ih fun B hB => le B (List.mem_cons_of_mem _ hB)
      have r := runs_length (le B List.mem_cons_self) a
      rw [sumL_cons]
      simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega
  exact (key h fun q hq => (hqs q hq).range.2.2.1).trans (by omega)
end

end RangeLIS.Short.Grp
