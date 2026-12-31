module

public import RangeLIS.CubeOuter.LayerShift

/-!
# One layer of pivots: `shift` and `admit`

* `shift_ok`: after a change of the profile on an interval the new state is right, for `cH` steps. The first trees are repaired at two marks
  (`shiftFirst`), the second one at the two ends of the interval of pivots whose weight changed (`gains_ok`, `weightMarksStmt`).
* `admit_ok`: a new row value goes into the list `news`, and only the small tree `n1` is built again. The switches of `t2` are right at every integer
  column, so a new column does not touch them.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O3

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps CubeBlock

variable {σ τ : Type} {n κ T : ℕ} {l r : ℤ} {w : Win} {V : Finset ℤ} {D D' hi : ℤ → ℤ} {X Z : Grid} {ps : List Point} {base news : List ℤ}
  {d dhi dnew : ℤ → Steps ℤ} {O : LegOps σ} {E : TreeOps τ} {einv : (ℤ → ℤ → Option ℤ) → List ℤ → τ → Prop} {PL PT : Price}
  {linv : σ → Win → Grid → List Point → ℕ → Prop} {W : ℕ → ℤ} {f : Front σ τ} {s : Layer σ τ} {S : Sit} {I : Jump}

/-! ### A change of the profile -/

theorem shiftMarks_eq (I : Jump) : shiftMarks I = (I.first + 1) :: (I.stop.toList.map (· + 1)) := by
  unfold shiftMarks; cases I.stop <;> rfl

theorem shiftMarks_sorted (h : full I = true) : (shiftMarks I).Pairwise (· ≤ ·) ∧ (shiftMarks I).length ≤ 2 := by
  unfold full at h
  unfold shiftMarks
  cases hs : I.stop with
  | none => simp
  | some b => simp [hs] at h; simp; omega

theorem shift_marked (hm : Moves D D' hi I) (rows : List ℤ) : Marked (firstM D Z l ps) (firstM D' Z l ps) rows (shiftMarks I) := by
  rw [shiftMarks_eq]
  rcases hm.2.2 with ⟨h, -⟩ | ⟨h, -⟩
  · exact shiftFirst D D' I Z l ps rows h
  · exact marked_symm (shiftFirst D' D I Z l ps rows h)

/-- One of the two states has the larger profile, and `f'` or `f` is right for it. -/
theorem larger (hm : Moves D D' hi I) (hI : full I = true) {f f' : Front σ τ} (h : Sees O einv PL n l r w D Z ps base news f)
    (h' : Sees O einv PL n l r w D' Z ps base news f') : Sees O einv PL n l r w hi Z ps base news (if hi I.first = D' I.first then f' else f) := by
  rcases hm.2.2 with ⟨-, rfl⟩ | ⟨h1, rfl⟩
  · rwa [ite_eq_left rfl]
  · have := h1 I.first
    rw [S5.bump_some, ite_eq_left (full_at hI)] at this
    rwa [ite_eq_right (by omega)]

theorem shift_core (hT : TreeGood E einv PT) (hR : RowsStmt) (hE : EndsStmt) (hS : SweepStmt) (hX : ExternalStmt)
    (sc : Scene n l r w V D Z ps base news) (hf : Sees O einv PL n l r w D Z ps base news f) (hW : Weigh w D Z l ps W) {t2 : τ}
    (h2 : einv (secondM W Z r w ps) (nums ps.length) t2) {numA bA nA : Array ℤ} (hn : numA.toList = nums ps.length) (hb : bA.toList = base)
    (hnA : nA.toList = news) (hm : Moves D D' hi I) (hdh : Reads hi dhi κ) (hdn : Reads D' dnew κ) (hI : full I = true) :
    let t1 := E.repair (firstE O dnew f.legs f.ps) [numA] (shiftMarks I) f.t1
    let n1 := E.repair (firstE O dnew f.legs f.ps) [numA] (shiftMarks I) f.n1
    let g : Front σ τ := ⟨f.legs, f.ps, t1.val, n1.val⟩
    let c := gains O E dhi (if hi I.first = D' I.first then g else f) I
    let u := E.repair (secondE O E dnew g) [bA, nA] (if c.val.1 ≤ c.val.2 then [c.val.1, c.val.2] else [c.val.2, c.val.1]) t2
    (Sees O einv PL n l r w D' Z ps base news g ∧ ∃ W', Weigh w D' Z l ps W' ∧ einv (secondM W' Z r w ps) (nums ps.length) u.val) ∧
      t1.cost + n1.cost + c.cost + u.cost ≤ 6 * c1 PL PT n κ + cG PL PT n κ + 3 * c2 PL PT n κ := by
  intro t1 n1 g c u
  have sc' := sc.change hm.2.1
  obtain ⟨m1, m2⟩ := shiftMarks_sorted hI
  have a := (first_tree hT sc' hf.legs hf.arr hdn sc.incB (fun v hv => (sc.mem v).2 (Or.inl hv)) hn).2 _ _ _ hf.old (shift_marked hm _) m1
  have a' := (first_tree hT sc' hf.legs hf.arr hdn sc.incN (fun v hv => (sc.mem v).2 (Or.inr hv)) hn).2 _ _ _ hf.new (shift_marked hm _) m1
  have hg : Sees O einv PL n l r w D' Z ps base news g := ⟨hf.legs, hf.arr, a.1, a'.1⟩
  have hh := larger hm hI hf hg
  obtain ⟨W₁, hW₁⟩ := weigh_ex hE sc'
  -- the new weights, up to the numbers that are no pivots
  have key : (∃ W', Weigh w D' Z l ps W' ∧ Marked (secondM W Z r w ps) (secondM W' Z r w ps) (nums ps.length) [c.val.1, c.val.2]) ∧
      c.cost ≤ cG PL PT n κ := by
    have agree : ∀ W' : ℕ → ℤ, (∀ t < ps.length, W' t = W₁ t) → Weigh w D' Z l ps W' := fun W' h t p e => by
      rw [h t (List.getElem?_eq_some_iff.1 e).1]; exact hW₁ t p e
    have marks : ∀ (A B : ℕ → ℤ), 0 ≤ c.val.1 → 0 ≤ c.val.2 → (∀ t, B t = A t + if c.val.1 ≤ t ∧ (t : ℤ) < c.val.2 then 1 else 0) →
        Marked (secondM A Z r w ps) (secondM B Z r w ps) (nums ps.length) [c.val.1, c.val.2] := fun A B p1 p2 h => by
      have := weightMarksStmt A B Z r w ps c.val.1.toNat c.val.2.toNat fun t => by
        rw [h t]
        have : (c.val.1 ≤ t ∧ (t : ℤ) < c.val.2) ↔ c.val.1.toNat ≤ t ∧ t < c.val.2.toNat := by omega
        simp only [this]
      rwa [nums_spec, Int.toNat_of_nonneg p1, Int.toNat_of_nonneg p2] at this
    rcases hm.2.2 with ⟨hr, hh'⟩ | ⟨hr, hh'⟩
    · obtain ⟨⟨p1, p2, p3⟩, p4⟩ := gains_ok hT hR hS hX (sc.change (hh' ▸ hm.2.1)) hh hdh sc.prof (hh' ▸ hr) hI hW (hh' ▸ hW₁)
      exact ⟨⟨fun t => W t + if c.val.1 ≤ t ∧ (t : ℤ) < c.val.2 then 1 else 0, agree _ fun t ht => (p3 t ht).symm, marks _ _ p1 p2 fun t => rfl⟩, p4⟩
    · obtain ⟨⟨p1, p2, p3⟩, p4⟩ := gains_ok hT hR hS hX (sc.change (hh' ▸ sc.prof)) hh hdh hm.2.1 (hh' ▸ hr) hI hW₁ (hh' ▸ hW)
      refine ⟨⟨fun t => W t - if c.val.1 ≤ t ∧ (t : ℤ) < c.val.2 then 1 else 0, agree _ fun t ht => ?_,
        marked_symm (marks _ _ p1 p2 fun t => ?_)⟩, p4⟩
      · have : W t = W₁ t + if c.val.1 ≤ t ∧ (t : ℤ) < c.val.2 then 1 else 0 := p3 t ht
        omega
      · ring
  obtain ⟨⟨W', hW', mk⟩, cc⟩ := key
  have b := (second_tree hT hR sc' hg hdn hW' hb hnA).2 _ t2 (if c.val.1 ≤ c.val.2 then [c.val.1, c.val.2] else [c.val.2, c.val.1]) h2
    (marked_perm mk (by split_ifs <;> simp)) (by split_ifs <;> simp <;> omega)
  have len : (if c.val.1 ≤ c.val.2 then [c.val.1, c.val.2] else [c.val.2, c.val.1]).length = 2 := by split_ifs <;> rfl
  refine ⟨⟨hg, W', hW', b.1⟩, ?_⟩
  have e1 : t1.cost ≤ c1 PL PT n κ * 3 := a.2.trans (Nat.mul_le_mul_left _ (by omega))
  have e2 : n1.cost ≤ c1 PL PT n κ * 3 := a'.2.trans (Nat.mul_le_mul_left _ (by omega))
  have e3 : u.cost ≤ c2 PL PT n κ * 3 := b.2.trans (Nat.mul_le_mul_left _ (by omega))
  omega

/-- Price of a change of the profile. -/
def cH (PL PT : Price) (n κ : ℕ) : ℕ := 1 + 2 * κ + (6 * c1 PL PT n κ + cG PL PT n κ + 3 * c2 PL PT n κ)

theorem empty_same (hm : Moves D D' hi I) (hI : full I = false) : D' = D := by
  have no : ∀ i, bump (some I) i = 0 := fun i => by
    rw [S5.bump_some, ite_eq_right]
    rintro ⟨a, b⟩
    unfold full at hI
    cases hs : I.stop with
    | none => simp [hs] at hI
    | some c => have := b c hs; simp [hs] at hI; omega
  rcases hm.2.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> funext i <;> have := h i <;> rw [no] at this <;> omega

theorem shift_ok (hT : TreeGood E einv PT) (hR : RowsStmt) (hE : EndsStmt) (hS : SweepStmt) (hX : ExternalStmt)
    (h : LayerInv O linv einv PL n l r s S) (hm : Moves S.D D' hi I) (hdh : Reads hi dhi κ) (hdn : Reads D' dnew κ) :
    LayerInv O linv einv PL n l r (shift O E dhi dnew I s).val { S with D := D' } ∧ (shift O E dhi dnew I s).cost ≤ cH PL PT n κ := by
  cases hI : full I with
  | false =>
    have e := empty_same hm hI
    subst e
    simp only [shift, hI, Bool.false_eq_true, ↓reduceIte, val_bind, cost_bind, val_pure, cost_pure, cost_tick]
    exact ⟨h, by unfold cH; omega⟩
  | true =>
    obtain ⟨W, hW, h2⟩ := h.second
    obtain ⟨⟨a, b⟩, c⟩ := shift_core hT hR hE hS hX h.scene h.sees hW h2 h.numA rfl h.newA hm hdh hdn hI
    have x := hdh I.first
    have y := hdn I.first
    simp only [shift, hI, ↓reduceIte, val_bind, cost_bind, val_pure, cost_pure, cost_tick, x.1, y.1]
    exact ⟨⟨h.sorted, h.scene.change hm.2.1, h.newA, h.nums, h.numA, h.age, h.legs, a, b⟩, by unfold cH; omega⟩

/-! ### A new row value -/

theorem insertS_ok (y : ℤ) : ∀ m : List ℤ, m.Pairwise (· < ·) → (insertS y m).val.Pairwise (· < ·) ∧ (∀ v, v ∈ (insertS y m).val ↔ v = y ∨ v ∈ m) ∧
    (insertS y m).val.length ≤ m.length + 1 ∧ (insertS y m).cost ≤ m.length + 1 := by
  intro m
  induction m with
  | nil => intro _; simp [insertS]
  | cons x m ih =>
    intro h
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    obtain ⟨a, b, c, e⟩ := ih h2
    simp only [insertS, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
    split_ifs with k k'
    · refine ⟨List.pairwise_cons.2 ⟨fun v hv => ?_, h⟩, by simp, by simp, by simp⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact k
      · exact k.trans (h1 v hv)
    · subst k'; exact ⟨h, by simp, by simp, by simp⟩
    · refine ⟨List.pairwise_cons.2 ⟨fun v hv => ?_, a⟩, fun v => ?_, by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega⟩
      · rcases (b v).1 hv with rfl | hv
        · omega
        · exact h1 v hv
      · simp only [List.mem_cons, b v]; tauto

theorem admit_ok (hT : TreeGood E einv PT) (h : LayerInv O linv einv PL n l r s S) (hd : Reads S.D d κ) (hT' : S.age < T) {y : ℤ}
    (hy : S.w.Holds y) (hf : Fit n y) :
    LayerInv O linv einv PL n l r (admit O E d y s).val { S with V := insert y S.V, age := S.age + 1 } ∧
      (admit O E d y s).cost ≤ (c1 PL PT n κ + 2) * (T + 1) := by
  have sc := h.scene
  obtain ⟨a, b, c, e⟩ := insertS_ok y s.news sc.incN
  have ha := h.age
  have sc' : Scene n l r S.w (insert y S.V) S.D (S.w.pts S.X l r) S.ps s.base.toList (insertS y s.news).val :=
    { sc with
      rows := fun z hz h1 h2 => Finset.mem_insert_of_mem (sc.rows z hz h1 h2)
      piv := fun p hp => ⟨Finset.mem_insert_of_mem (sc.piv p hp).1, (sc.piv p hp).2⟩
      held := fun v hv => by
        rcases Finset.mem_insert.1 hv with rfl | hv
        · exact ⟨hy, hf⟩
        · exact sc.held v hv
      mem := fun v => by rw [Finset.mem_insert, sc.mem, b]; tauto
      incN := a }
  have t := (first_tree hT sc' h.sees.legs h.sees.arr hd a (fun v hv => (sc'.mem v).2 (Or.inr hv)) h.numA).1
  obtain ⟨u, hu, hl⟩ := h.legs
  simp only [admit, val_bind, cost_bind, val_pure, cost_pure, val_toArrayL, cost_toArrayL]
  refine ⟨⟨h.sorted, sc', rfl, h.nums, h.numA, by simp only; omega, ⟨u, by simp only; omega, hl⟩,
    ⟨h.sees.legs, h.sees.arr, h.sees.old, t.1⟩, h.second⟩, ?_⟩
  have := t.2.trans (Nat.mul_le_mul_left _ (show (insertS y s.news).val.length + 1 ≤ T + 1 by omega))
  rw [add_mul]
  omega

end DynLIS.CubeOuter.O3
