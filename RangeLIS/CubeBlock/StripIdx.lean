module

public import RangeLIS.CubeBlock.StripClimb

/-!
# The index for one side of a node (`sideB`, `sideQ`)

`SideIn` lists what the program is given. `sideB_spec`: it finds the data `Side` of `Contracts.lean` and builds the index `KP` from
them, in `q + 1` units, where `q` is the number of steps of the last row; this needs no row and no column at all (`a = b + 1`, `c = d + 1` are
allowed), so a node calls it without a case distinction. `sideQ_spec`: with `sideStmt` and `KP.pQuery_correct`, an entry read from the index is
the maximum over the middle keys `K … top`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K6

open DynLIS.CubeOuter RangeLIS RangeLIS.Steps
open K3 (first)

variable {δ : Type} {O : DomOps δ} {invD : ℕ → δ → (ℤ → ℤ → ℤ) → Prop} {D : Price} {n κ : ℕ}

/-- The two factors, how they are read (`κ` steps each), and the ranges. -/
structure SideIn (n κ : ℕ) (C U : ℤ → ℤ → ℤ) (ok : ℤ → ℤ → Prop) (Cr Ur : ℤ → ℤ → Run ℤ) (okr : ℤ → ℤ → Run Bool)
    (K top a b c d : ℤ) : Prop where
  hyp : SideHyp C U ok K top a b c d
  hK : K ≤ top
  last : ∀ k, K ≤ k → k < top → C b k ≤ C b (k + 1) ∧ C b (k + 1) ≤ C b k + 1
  ab : a ≤ b + 1
  cd : c ≤ d + 1
  fit : 1 ≤ n ∧ top - K ≤ n ∧ -n ≤ a ∧ b ≤ n ∧ b - a ≤ n ∧ -n ≤ c ∧ d + 1 ≤ n ∧ d - c ≤ n
  readC : ∀ s k, (a ≤ s ∧ s ≤ b) ∨ s = b → K ≤ k → k ≤ top → Sees Cr C κ s k
  readU : ∀ k t, K ≤ k → k ≤ top → c ≤ t → t ≤ d → Sees Ur U κ k t ∧ ((okr k t).val = true ↔ ok k t) ∧ (okr k t).cost ≤ κ

/-- One unit of `sideB`, for readings of cost `κ`. -/
def cSide (D : Price) (n κ : ℕ) : ℕ := 2 * κ + lg n * (6 * κ + D.unit n 0 + 3) + 2 * D.unit n 0 + 41 * (lg n + 2) + 20

def cEntry (n κ : ℕ) : ℕ := 2 * κ + 3 * (lg n + 2) ^ 2

/-- The index made from the data of a side. -/
def idxOf (n q : ℕ) (lam E : ℕ → ℤ) : KP.PIdx :=
  (KP.pBuild ((List.range q).map fun i => (lam i + n).toNat) ((List.range q).map fun i => (E i + n).toNat)).1

variable {C U : ℤ → ℤ → ℤ} {ok : ℤ → ℤ → Prop} {Cr Ur : ℤ → ℤ → Run ℤ} {okr : ℤ → ℤ → Run Bool} {K top a b c d : ℤ}

theorem sideB_spec (hO : DomGood O invD D) (h : SideIn n κ C U ok Cr Ur okr K top a b c d) :
    ∃ (r lam E : ℕ → ℤ), (sideB O n Cr Ur okr K top a b c d).val = idxOf n (C b top - C b K).toNat lam E ∧
      (a ≤ b → Side C U ok K top a b c d (C b top - C b K).toNat r lam E) ∧
      (sideB O n Cr Ur okr K top a b c d).cost ≤ cSide D n κ * ((C b top - C b K).toNat + 1) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := h.fit
  have k1 := h.readC b K (Or.inr rfl) le_rfl h.hK
  have k2 := h.readC b top (Or.inr rfl) h.hK le_rfl
  have ge := unit_mono_int h.last le_rfl h.hK le_rfl
  obtain ⟨c1, c2, c3, c4⟩ := climb_spec h.last (fun k h1 h2 => h.readC b k (Or.inr rfl) h1 h2) n2 (C b top - C b K).toNat (C b K) (K + 1)
    le_rfl (by have := h.hK; omega) (by rw [add_sub_cancel_right]) (by omega)
  set q := (C b top - C b K).toNat with hq
  set rs := (climb (Cr b) top q (C b K) (K + 1)).val with hrs
  let r : ℕ → ℤ := fun i => rs.getD i 0
  have rg : ∀ i (hi : i < q), r i = rs[i]'(by omega) := fun i hi => by simp [r, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (c1 ▸ hi)]
  have rm : ∀ i < q, r i ∈ rs := fun i hi => by rw [rg i hi]; exact List.getElem_mem _
  have mono : ∀ i j, i < j → j < q → r i < r j := fun i j ij hj => by
    rw [rg i (by omega), rg j hj]
    exact List.pairwise_iff_getElem.1 c2 i j (by omega) (by omega) ij
  have steps : ∀ k, (∃ i < q, r i = k) ↔ K < k ∧ k ≤ top ∧ C b (k - 1) < C b k := fun k => by
    have := c3 k
    constructor
    · rintro ⟨i, hi, rfl⟩
      have := (c3 _).1 (rm i hi); exact ⟨by omega, this.1.2, this.2⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 (this.2 ⟨⟨by omega, h2⟩, h3⟩)
      exact ⟨i, by omega, by rw [rg i (by omega)]; exact e⟩
  have L : Ladder K top q r := ladder_of_steps mono steps
  obtain ⟨w1, w2⟩ := (hO n).1
  obtain ⟨E, -, e2, e3, e4⟩ := beatCols_spec hO h.hyp L h.hK h.cd n1 n6 n7 n8 h.readU rs 0 (O.empty n).val (fun _ _ => 0) (fun _ => 0) (by omega)
    (fun k hk => by rw [Nat.zero_add]; exact (rg k (by omega)).symm) (fun j hj => absurd hj (by omega)) w1 (fun t => by simp [cnt_zero])
  have rc : ∀ x ∈ rs, (firstRow Cr a b x).cost ≤ lg n * (2 * κ + 1) + 1 := fun x hx => by
    have := (c3 x).1 hx
    exact firstRow_cost n5 fun s h1 h2 => ⟨h.readC s _ (Or.inl ⟨h1, h2⟩) (by omega) (by omega), h.readC s _ (Or.inl ⟨h1, h2⟩) (by omega) (by omega)⟩
  have tc := cost_traverseL_le (firstRow Cr a b) rs _ rc
  let lam : ℕ → ℤ := fun i => (firstRow Cr a b (r i)).val
  have ls : (traverseL (firstRow Cr a b) rs).val = (List.range q).map lam := by
    rw [val_traverseL]
    refine List.ext_getElem (by simp [c1]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_map, List.getElem_range]
    rw [List.length_map] at h1
    exact congrArg (fun x => (firstRow Cr a b x).val) (rg i (by omega)).symm
  have ds : (beatCols O Ur okr K c d rs 0 (O.empty n).val).val = (List.range q).map E := by
    rw [Nat.cast_zero, c1] at e3
    rw [e3]; exact List.map_congr_left fun k _ => by rw [Nat.zero_add]
  refine ⟨r, lam, E, ?_, fun ab => ⟨mono, steps, fun i hi => ?_, fun i hi => e2 i hi⟩, ?_⟩
  · have v : (sideB O n Cr Ur okr K top a b c d).val = (KP.pBuild
        ((traverseL (firstRow Cr a b) (climb (Cr b) top ((Cr b top).val - (Cr b K).val).toNat (Cr b K).val (K + 1)).val).val.map
          fun x : ℤ => (x + n).toNat)
        ((beatCols O Ur okr K c d (climb (Cr b) top ((Cr b top).val - (Cr b K).val).toNat (Cr b K).val (K + 1)).val 0 (O.empty n).val).val.map
          fun x : ℤ => (x + n).toNat)).1 := rfl
    rw [v, k1.1, k2.1, ← hq, ← hrs, ls, ds, List.map_map, List.map_map]; rfl
  · have m := (c3 _).1 (rm i hi)
    exact firstRow_spec n5 ab (fun s h1 h2 => ⟨h.readC s _ (Or.inl ⟨h1, h2⟩) (by omega) (by omega),
        h.readC s _ (Or.inl ⟨h1, h2⟩) (by omega) (by omega)⟩)
      (fun s s' h1 h2 h3 => by have := h.hyp.rows s s' (r i - 1) h1 h2 h3 (by omega) (by omega); rwa [sub_add_cancel] at this) m.2
  · have v : (sideB O n Cr Ur okr K top a b c d).cost = (Cr b K).cost + ((Cr b top).cost +
        ((climb (Cr b) top ((Cr b top).val - (Cr b K).val).toNat (Cr b K).val (K + 1)).cost +
        ((traverseL (firstRow Cr a b) (climb (Cr b) top ((Cr b top).val - (Cr b K).val).toNat (Cr b K).val (K + 1)).val).cost +
        ((O.empty n).cost +
        ((beatCols O Ur okr K c d (climb (Cr b) top ((Cr b top).val - (Cr b K).val).toNat (Cr b K).val (K + 1)).val 0 (O.empty n).val).cost +
        (((traverseL (firstRow Cr a b) (climb (Cr b) top ((Cr b top).val - (Cr b K).val).toNat (Cr b K).val (K + 1)).val).val.length + 1) +
        (((beatCols O Ur okr K c d (climb (Cr b) top ((Cr b top).val - (Cr b K).val).toNat (Cr b K).val (K + 1)).val 0
          (O.empty n).val).val.length + 1) +
        (KP.pBuild
        ((traverseL (firstRow Cr a b) (climb (Cr b) top ((Cr b top).val - (Cr b K).val).toNat (Cr b K).val (K + 1)).val).val.map
          fun x : ℤ => (x + n).toNat)
        ((beatCols O Ur okr K c d (climb (Cr b) top ((Cr b top).val - (Cr b K).val).toNat (Cr b K).val (K + 1)).val 0 (O.empty n).val).val.map
          fun x : ℤ => (x + n).toNat)).2))))))) := rfl
    rw [Nat.cast_zero] at e4
    rw [v, k1.1, k2.1, ← hq, ← hrs, ls, ds]
    have pc := KP.pBuild_cost (((List.range q).map lam).map fun x : ℤ => (x + n).toNat)
      (((List.range q).map E).map fun x : ℤ => (x + n).toNat) (by simp)
    simp only [List.length_map, List.length_range] at pc ⊢
    have qn : Nat.log 2 q ≤ lg n := (Nat.log_mono_right (show q ≤ n + 2 by omega)).trans (Nat.le_succ _)
    have pc' : 41 * q * (Nat.log 2 q + 2) ≤ 41 * (lg n + 2) * q := by rw [Nat.mul_assoc, Nat.mul_comm q, ← Nat.mul_assoc]; gcongr
    have d1 := k1.2; have d2 := k2.2
    rw [c1] at tc e4
    unfold cSide
    generalize (KP.pBuild _ _).2 = z1 at *
    generalize D.unit n 0 = z2 at *
    generalize lg n = z3 at *
    nlinarith [Nat.zero_le (z3 * κ), Nat.zero_le (z3 * z2)]

theorem count_eq (q j : ℕ) (hj : j ≤ q) (p : ℕ → Prop) [DecidablePred p] :
    (KP.count q (fun i => decide (i < j ∧ p i)) : ℤ) = ∑ i ∈ Finset.range j, if p i then 1 else 0 := by
  rw [Finset.sum_boole]
  unfold KP.count
  congr 1
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.1.trans_le hj, h⟩⟩

theorem sideQ_spec (h : SideIn n κ C U ok Cr Ur okr K top a b c d) {r lam E : ℕ → ℤ} {q : ℕ} (hq : q ≤ n + 2)
    (S : Side C U ok K top a b c d q r lam E) {s t : ℤ} (as : a ≤ s) (sb : s ≤ b) (ct : c ≤ t) (td : t ≤ d) :
    IsMaxAt C U ok K top s t (sideQ n Cr Ur K (idxOf n q lam E) s t).val ∧ (sideQ n Cr Ur K (idxOf n q lam E) s t).cost ≤ cEntry n κ := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := h.fit
  have k1 := h.readC s K (Or.inl ⟨as, sb⟩) le_rfl h.hK
  have k2 := (h.readU K t le_rfl h.hK ct td).1
  have len : ((List.range q).map fun i => (E i + n).toNat).length = ((List.range q).map fun i => (lam i + n).toNat).length := by simp
  constructor
  · have z := sideStmt C U ok K top a b c d q r lam E (as.trans sb) h.hK h.hyp.step h.hyp.rows h.hyp.down h.hyp.monge h.hyp.start S s t as sb ct td
    have v : (sideQ n Cr Ur K (idxOf n q lam E) s t).val = (Cr s K).val + (Ur K t).val +
      (KP.pQuery (idxOf n q lam E) (s + n).toNat (t + n).toNat).1 := rfl
    rw [v, k1.1, k2.1, idxOf, KP.pQuery_correct _ _ len]
    convert z using 2
    unfold KP.entry
    simp only [List.length_map, List.length_range]
    refine Finset.sup'_congr _ rfl fun j hj => ?_
    have hj : j ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    unfold KP.score
    rw [count_eq q j hj (fun i => ((List.range q).map fun i => (E i + n).toNat).getD i 0 ≤ (t + n).toNat),
      count_eq q j hj (fun i => (s + n).toNat < ((List.range q).map fun i => (lam i + n).toNat).getD i 0), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i < q := (Finset.mem_range.1 hi).trans_le hj
    have g : ∀ f : ℕ → ℕ, ((List.range q).map f).getD i 0 = f i := fun f => by simp [List.getD_eq_getElem?_getD, hi]
    rw [g, g]
    have r1 := S.rows i hi; have r2 := S.cols i hi
    congr 1
    · exact if_congr (by omega) rfl rfl
    · exact if_congr (by omega) rfl rfl
  · have v : (sideQ n Cr Ur K (idxOf n q lam E) s t).cost = (Cr s K).cost + ((Ur K t).cost +
      ((KP.pQuery (idxOf n q lam E) (s + n).toNat (t + n).toNat).2 + 0)) := rfl
    have pc := KP.pQuery_cost _ _ len (s + n).toNat (t + n).toNat
    simp only [List.length_map, List.length_range] at pc
    have qn : Nat.log 2 q ≤ lg n := (Nat.log_mono_right hq).trans (Nat.le_succ _)
    have : 3 * (Nat.log 2 q + 2) ^ 2 ≤ 3 * (lg n + 2) ^ 2 := by gcongr
    have := k1.2; have := k2.2
    rw [v]; unfold cEntry idxOf; omega

end DynLIS.CubeBlock.K6
