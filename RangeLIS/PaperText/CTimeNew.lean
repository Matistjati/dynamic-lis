import RangeLIS.PaperText.CTimeDuo

/-! # Time, 3: the new row, and the change of a tree with its companion at a local event (§"Changing the copy")

"We do not insert `k*-1` into the large tree. … At each local event in the window we build the companion again, once with the new row and the old scores and
once with the new scores. If `k*` is already in `K`, nothing is inserted." `addRow` is the first of these steps, `changeD` the second one, together with the
repair of the large tree. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {ι : Type} [Inhabited ι] [DecidableEq ι]

/-- Insert a row into the sorted list of the rows of the companion. -/
def insL (κ : ι → ℕ) (x : ι) : List ι → Steps (List ι)
  | [] => do tick; return [x]
  | y :: l => do
    tick
    if κ x < κ y then return x :: y :: l
    else if κ x = κ y then return y :: l
    else
      let r ← insL κ x l
      return y :: r

theorem insL_spec {κ : ι → ℕ} {x : ι} : ∀ {l : List ι}, l.Pairwise (fun x y => κ x < κ y) → (∀ y ∈ l, κ x = κ y → x = y) →
    (insL κ x l).val.Pairwise (fun x y => κ x < κ y) ∧ (∀ y, y ∈ (insL κ x l).val ↔ y = x ∨ y ∈ l) ∧
    (insL κ x l).val.length ≤ l.length + 1 ∧ (insL κ x l).cost ≤ l.length + 1 := by
  intro l; induction l with
  | nil => intro _ _; simp [insL]
  | cons y l ih =>
    intro h hi
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    obtain ⟨i1, i2, i3, i4⟩ := ih h2 fun z hz => hi z (by simp [hz])
    unfold insL
    simp only [val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
    split_ifs with c1 c2
    · refine ⟨List.pairwise_cons.2 ⟨fun z hz => ?_, h⟩, by simp, by simp, by omega⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact c1
      · exact c1.trans (h1 z hz)
    · have := hi y (by simp) c2; subst this
      exact ⟨h, by simp, by simp, by omega⟩
    · refine ⟨List.pairwise_cons.2 ⟨fun z hz => ?_, i1⟩, fun z => ?_, by simpa using i3, by simp only [List.length_cons]; omega⟩
      · rcases (i2 z).1 hz with rfl | hz
        · omega
        · exact h1 z hz
      · simp only [List.mem_cons, i2]; tauto

/-- A switch tree from the sorted list of its rows. `jos x` computes the first feasible column of the row `x`. -/
def mkTr (N : ℕ) (jos : ι → Steps ℕ) (ev : ι → ℕ → Steps ℤ) (l : List ι) : Steps (Tr ι) := do
  let R ← toArrayL l
  let js ← traverseL jos l
  let J ← toArrayL js
  buildT N (fun i j => ev R[i]! j) R J

/-- `jos` computes the first feasible columns in at most `τ` steps. -/
def JoOk (A : Tab ι) (jos : ι → Steps ℕ) (τ : ℕ) : Prop := ∀ x ∈ A.Rs, (jos x).val = A.jo x ∧ (jos x).cost ≤ τ

variable {A : Tab ι} {ev : ι → ℕ → Steps ℤ} {jos : ι → Steps ℕ} {τ lam : ℕ} {R1 : Finset ι}

theorem rows_of_list {l : List ι} (hs : l.Pairwise fun x y => A.κ x < A.κ y) (hj : ∀ x ∈ l, (jos x).val = A.jo x) :
    Rows (A.on l.toFinset) l.toArray (l.map fun x => (jos x).val).toArray := by
  have g : ∀ i (h : i < l.length), l.toArray[i]! = l[i] := fun i h => by simp [h]
  refine ⟨fun i j hij hj' => ?_, fun x => ?_, fun i hi => ?_⟩
  · simp only [List.size_toArray] at hj'
    rw [g i (by omega), g j hj']; exact List.pairwise_iff_getElem.1 hs i j (by omega) hj' hij
  · change x ∈ l.toFinset ↔ _
    rw [List.mem_toFinset, List.mem_iff_getElem]
    simp only [List.size_toArray]
    exact ⟨fun ⟨i, hi, e⟩ => ⟨i, hi, by rw [g i hi]; exact e⟩, fun ⟨i, hi, e⟩ => ⟨i, hi, by rw [g i hi] at e; exact e⟩⟩
  · simp only [List.size_toArray] at hi
    rw [g i hi]
    have : (l.map fun x => (jos x).val).toArray[i]! = (jos l[i]).val := by simp [hi]
    rw [this]; exact hj _ (List.getElem_mem hi)

theorem mkTr_spec {l : List ι} (hs : l.Pairwise fun x y => A.κ x < A.κ y) (hl' : l.toFinset ⊆ A.Rs) (ok : A.Ok) (hev : EvE A ev τ) (hjo : JoOk A jos τ)
    (hl : 1 ≤ lam) (h1 : #A.Rs ≤ 2 ^ lam) (h2 : A.N ≤ 2 ^ lam) :
    IsTr (A.on l.toFinset) lam (mkTr A.N jos ev l).val ∧ (mkTr A.N jos ev l).cost ≤ 50 * ((l.length + 1) * (lam * (lam + τ))) := by
  have hm : ∀ x ∈ l, x ∈ A.Rs := fun x hx => hl' (List.mem_toFinset.2 hx)
  have r := rows_of_list (A := A) hs fun x hx => (hjo x (hm x hx)).1
  have sz : l.toArray.size = l.length := by simp
  obtain ⟨-, b2, b3⟩ := buildT_spec r (ok.on hl') (hev.ok hl' r) hl (by rw [r.size_eq]; exact (card_le_card hl').trans h1) h2
  have c := cost_traverseL_le jos l τ fun x hx => (hjo x (hm x hx)).2
  refine ⟨by simp only [mkTr, val_bind, val_toArrayL, val_traverseL]; exact b2, ?_⟩
  simp only [mkTr, cost_bind, val_toArrayL, val_traverseL, cost_toArrayL, List.length_map]
  rw [sz] at b3
  change (buildT A.N _ _ _).cost ≤ _ at b3
  have p1 : lam + τ ≤ lam * (lam + τ) := Nat.le_mul_of_pos_left _ hl
  generalize lam * (lam + τ) = X at *
  have p2 : l.length * (τ + 1) ≤ l.length * X := Nat.mul_le_mul_left _ (by omega)
  have p3 : l.length * 1 ≤ l.length * X := Nat.mul_le_mul_left _ (by omega)
  have e1 : (τ + 1) * l.length = l.length * (τ + 1) := mul_comm _ _
  have e2 : 50 * ((l.length + 1) * X) = 50 * (l.length * X) + 50 * X := by ring
  omega

theorem guard_iff {p q : Prop} [Decidable p] [Decidable q] : (if p then decide q else false) = true ↔ p ∧ q := by
  by_cases h : p <;> simp [h]

/-- Step 1 of a local event: the new row `x` with the old scores. "If `k*` is already in `K`, nothing is inserted." -/
def addRow (κ : ι → ℕ) (N : ℕ) (jos : ι → Steps ℕ) (ev : ι → ℕ → Steps ℤ) (D : Duo ι) (x : ι) : Steps (Duo ι) := do
  let i ← TreeAlg.searchS (fun i => do tick; return decide (κ x ≤ κ D.big.R[i]!)) 0 D.big.R.size
  let old := if i < D.big.R.size then decide (κ D.big.R[i]! = κ x) else false
  if old = true then return D
  else
    let l ← insL κ x D.extra
    let t ← mkTr N jos ev l
    return ⟨D.big, t, l⟩

/-- **"The new row"**: after this step the trees have the rows with `x`. `Rs` are the rows before. -/
theorem addRow_spec {D : Duo ι} {Rs : Finset ι} {x : ι} (h : IsDuo (A.on Rs) R1 lam D) (hx : A.Rs = insert x Rs) (ok : A.Ok) (hev : EvE A ev τ)
    (hjo : JoOk A jos τ) (hl : 1 ≤ lam) (h1 : #A.Rs ≤ 2 ^ lam) (h2 : A.N ≤ 2 ^ lam) :
    IsDuo A R1 lam (addRow A.κ A.N jos ev D x).val ∧ (addRow A.κ A.N jos ev D x).val.extra.length ≤ D.extra.length + 1 ∧
      (addRow A.κ A.N jos ev D x).cost ≤ 60 * ((D.extra.length + 2) * (lam * (lam + τ))) := by
  have hu : ∀ y, y ∈ Rs ↔ y ∈ R1 ∨ y ∈ D.extra := h.union
  have hsub : ∀ y ∈ Rs, y ∈ A.Rs := fun y hy => by rw [hx]; exact mem_insert_of_mem hy
  have hxA : x ∈ A.Rs := by rw [hx]; exact mem_insert_self _ _
  have rb : Rows (A.on R1) D.big.R D.big.J := h.big.rows
  have sb : IsTr (A.on R1) lam D.big := h.big
  have hsz : D.big.R.size ≤ 2 ^ lam := by rw [rb.size_eq]; exact (card_le_card fun y hy => hsub y ((hu y).2 (Or.inl hy))).trans h1
  obtain ⟨s1, s2⟩ := TreeAlg.searchS_spec (fun i => do tick; return decide (A.κ x ≤ A.κ D.big.R[i]!)) 0 D.big.R.size 1 D.big.R.size (fun _ _ _ => by simp) (by omega)
  have hlog : Nat.log 2 D.big.R.size ≤ lam := (Nat.log_mono_right hsz).trans (Nat.log_pow (by norm_num) lam).le
  have s3 := s2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (1 + 1) (Nat.add_le_add_right hlog 1)) 1)
  have p1 : lam + τ ≤ lam * (lam + τ) := Nat.le_mul_of_pos_left _ hl
  unfold addRow
  simp only [guard_iff, val_bind, cost_bind, val_ite, cost_ite, val_pure, cost_pure]
  generalize (TreeAlg.searchS (fun i => do tick; return decide (A.κ x ≤ A.κ D.big.R[i]!)) 0 D.big.R.size) = q at *
  split_ifs with c
  · have e : D.big.R[q.val]! = x := ok.inj _ (hsub _ ((hu _).2 (Or.inl (rb.mem c.1)))) _ hxA c.2
    have hx1 : x ∈ R1 := by rw [← e]; exact rb.mem c.1
    refine ⟨⟨sb, h.small, h.sorted, fun y => ?_, h.disj⟩, by omega, ?_⟩
    · rw [hx, mem_insert, hu]
      exact ⟨fun h => h.elim (fun e => Or.inl (e ▸ hx1)) id, Or.inr⟩
    · have : 60 * ((D.extra.length + 2) * (lam * (lam + τ))) = 60 * (D.extra.length * (lam * (lam + τ))) + 120 * (lam * (lam + τ)) := by ring
      omega
  · obtain ⟨i1, i2, i3, i4⟩ := insL_spec (x := x) h.sorted fun y hy e => ok.inj _ hxA _ (hsub _ ((hu y).2 (Or.inr hy))) e
    change ∀ y, y ∈ (insL A.κ x D.extra).val ↔ y = x ∨ y ∈ D.extra at i2
    obtain ⟨m1, m2⟩ := mkTr_spec (A := A) (l := (insL A.κ x D.extra).val) i1 (fun y hy => by
      rcases (i2 y).1 (List.mem_toFinset.1 hy) with rfl | hy
      · exact hxA
      · exact hsub _ ((hu y).2 (Or.inr hy))) ok hev hjo hl h1 h2
    have hxR : x ∉ R1 := fun hx1 => c <| by
      obtain ⟨j, hj, e⟩ := (rb.set x).1 hx1
      have mono : ∀ i j, i ≤ j → j < D.big.R.size → A.κ D.big.R[i]! ≤ A.κ D.big.R[j]! := fun i j => rb.le
      obtain ⟨-, -, b3, b4⟩ := bsearch_spec (fun i => (do tick; return decide (A.κ x ≤ A.κ D.big.R[i]!) : Steps Bool).val) (Nat.zero_le D.big.R.size)
        fun a b _ hab hb h1 => by simp only [val_bind, val_pure, decide_eq_true_iff] at h1 ⊢; exact h1.trans (mono a b hab hb)
      rw [← s1] at b3 b4
      simp only [val_bind, val_pure, decide_eq_true_iff, decide_eq_false_iff_not] at b3 b4
      have hq : q.val ≤ j := by by_contra h3; exact b4 j (Nat.zero_le _) (not_le.1 h3) (by rw [e])
      have h4 := b3 (by omega); have h5 := mono _ _ hq hj; rw [e] at h5
      exact ⟨by omega, le_antisymm h5 h4⟩
    refine ⟨⟨sb, m1, i1, fun y => ?_, fun y hy => ?_⟩, i3, ?_⟩
    · dsimp only; rw [hx, mem_insert, hu, i2]; tauto
    · rcases (i2 y).1 hy with rfl | hy
      · exact hxR
      · exact h.disj y hy
    · have a := m2.trans (Nat.mul_le_mul_left 50 (Nat.mul_le_mul_right (lam * (lam + τ)) (Nat.add_le_add_right i3 1)))
      have p2 : D.extra.length * 1 ≤ D.extra.length * (lam * (lam + τ)) := Nat.mul_le_mul_left _ (by omega)
      have e1 : 60 * ((D.extra.length + 2) * (lam * (lam + τ))) = 60 * (D.extra.length * (lam * (lam + τ))) + 120 * (lam * (lam + τ)) := by ring
      have e2 : 50 * ((D.extra.length + 1 + 1) * (lam * (lam + τ))) = 50 * (D.extra.length * (lam * (lam + τ))) + 100 * (lam * (lam + τ)) := by ring
      rw [e2] at a; change (insL A.κ x D.extra).cost ≤ _ at i4
      omega

/-- Step 2 of a local event, with the new scores: the large tree is repaired, the companion is built again. -/
def changeD (κ : ι → ℕ) (N : ℕ) (jos : ι → Steps ℕ) (ev : ι → ℕ → Steps ℤ) (D : Duo ι) (cuts : List ℕ) : Steps (Duo ι) := do
  let a ← repairT κ N (fun i j => ev D.big.R[i]! j) D.big cuts
  let b ← mkTr N jos ev D.extra
  return ⟨a, b, D.extra⟩

theorem changeD_spec {D : Duo ι} {v' : ι → ℕ → ℤ} (h : IsDuo A R1 lam D) (ok : A.Ok) (ok' : (A.upd v').Ok) (hev : EvE (A.upd v') ev τ) (hjo : JoOk A jos τ)
    (hl : 1 ≤ lam) (h1 : #A.Rs ≤ 2 ^ lam) (h2 : A.N ≤ 2 ^ lam) {cuts : List ℕ}
    (hc : ∀ x ∈ A.Rs, ∀ y ∈ A.Rs, A.κ x < A.κ y → ∀ j < A.N, A.jo y ≤ j → v' y j - v' x j ≠ A.v y j - A.v x j → ∃ c ∈ cuts, A.κ x < c ∧ c ≤ A.κ y) :
    IsDuo (A.upd v') R1 lam (changeD A.κ A.N jos ev D cuts).val ∧ (changeD A.κ A.N jos ev D cuts).val.extra = D.extra ∧
      (changeD A.κ A.N jos ev D cuts).cost ≤ 60 * ((cuts.length + D.extra.length + 1) * (lam ^ 2 * (lam + τ))) := by
  have s1 : D.big.R.size ≤ 2 ^ lam := by rw [h.big.rows.size_eq]; exact (card_le_card h.sub1).trans h1
  have r1 : Rows ((A.upd v').on R1) D.big.R D.big.J := ⟨h.big.rows.sorted, h.big.rows.set, h.big.rows.J⟩
  obtain ⟨-, a2, a3⟩ := repairT_spec (v' := v') h.big (ok.on h.sub1) (ok'.on h.sub1) (hev.ok h.sub1 r1) hl s1 h2 (cuts := cuts)
    fun x hx y hy => hc x (h.sub1 hx) y (h.sub1 hy)
  obtain ⟨b1, b2⟩ := mkTr_spec (A := A.upd v') (l := D.extra) h.sorted h.sub2 ok' hev hjo hl h1 h2
  refine ⟨⟨a2, b1, h.sorted, h.union, h.disj⟩, rfl, ?_⟩
  change (repairT A.κ A.N _ D.big cuts).cost ≤ _ at a3
  change (mkTr A.N jos ev D.extra).cost ≤ _ at b2
  simp only [changeD, cost_bind, cost_pure, add_zero]
  have p1 : lam * (lam + τ) ≤ lam ^ 2 * (lam + τ) := Nat.mul_le_mul_right _ (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hl)
  have p2 : 1 * 1 ≤ lam ^ 2 * (lam + τ) := Nat.mul_le_mul (Nat.pow_pos hl) (by omega)
  have p3 := Nat.mul_le_mul_left (D.extra.length + 1) p1
  generalize lam ^ 2 * (lam + τ) = X at *
  have e : 60 * ((cuts.length + D.extra.length + 1) * X) = 60 * (cuts.length * X) + 60 * ((D.extra.length + 1) * X) := by ring
  have e1 : cuts.length * (50 * X) = 50 * (cuts.length * X) := by ring
  have e2 : (D.extra.length + 1) * X = D.extra.length * X + X := by ring
  omega

end RangeLIS.PaperText.Cube
