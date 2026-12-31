module

public import RangeLIS.BelowHalf.SelTree

/-!
# Part 4, the shared cold selector: joining two trees

* `splits_get`, `turn_runs`: the switches of a node, made from the list of `Store.runs`: for each argument, `turn` gives the name that was found at the beginning of the run
  of equal gaps to which the argument belongs.
* **`join_does`**: the joined tree is right, and costs one price and one more for each unit of oscillation between the sites of the node. By `shift_of_gap` a name found at one
  argument is right for all arguments with the same gap; by `drop_le` there are at most `1 + Σ o` different gaps.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Sel

open Steps Ord
open DynLIS.CubeOuter (lg Price)
open DynLIS.CubeBlock.K3 (first last first_iff last_iff last_range first_cost_le last_cost_le last_eq first_empty)

variable {B : Frame} {S : Src} {F M : PMat} {lo ad : ℤ → ℤ} {es : List ℤ} {o : ℤ → ℕ} {n κ D : ℕ}

/-! ### Lists of runs -/

theorem splits_range {g : ℤ → ℤ} {hi : ℤ} : ∀ (rs : List (ℤ × ℤ × ℤ)) (l : ℤ), Store.Splits g hi l rs → ∀ r ∈ rs, l ≤ r.1 ∧ r.1 ≤ hi
  | [], _, _, _, h => absurd h (by simp)
  | s :: rs, l, ⟨⟨h1, h2, h3⟩, _, h5⟩, r, h => by
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := splits_range rs _ h5 r h; omega

theorem splits_length {g : ℤ → ℤ} {hi : ℤ} : ∀ (rs : List (ℤ × ℤ × ℤ)) (l : ℤ), Store.Splits g hi l rs → rs.length ≤ (hi + 1 - l).toNat
  | [], _, _ => Nat.zero_le _
  | s :: rs, l, ⟨⟨h1, h2, h3⟩, _, h5⟩ => by
    have := splits_length rs _ h5
    simp only [List.length_cons]; omega

/-- The run of the argument `y`. -/
theorem splits_get {g : ℤ → ℤ} {hi : ℤ} : ∀ (rs : List (ℤ × ℤ × ℤ)) (l : ℤ), Store.Splits g hi l rs → ∀ y, l ≤ y → y ≤ hi →
    ∃ (k : ℕ) (r : ℤ × ℤ × ℤ), rs[k]? = some r ∧ (l ≤ r.1 ∧ r.1 ≤ y ∧ g r.1 = g y) ∧ (∀ j t, rs[j]? = some t → j ≤ k → t.1 ≤ y) ∧
      ∀ j t, rs[j]? = some t → k < j → y < t.1
  | [], l, h, y, h1, h2 => by simp only [Store.Splits] at h; omega
  | s :: rs, l, ⟨⟨h1, h2, h3⟩, h4, h5⟩, y, y1, y2 => by
    rcases le_or_gt y s.2.1 with c | c
    · refine ⟨0, s, rfl, ⟨h1.ge, by omega, by rw [h4 y y1 c, h4 s.1 h1.ge (by omega)]⟩, fun j t hj h => ?_, fun j t hj h => ?_⟩
      · obtain rfl : j = 0 := by omega
        rw [List.getElem?_cons_zero, Option.some.injEq] at hj
        rw [← hj]; omega
      · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [List.getElem?_cons_succ] at hj
        have := splits_range rs _ h5 t (List.mem_of_getElem? hj); omega
    · obtain ⟨k, r, a, b, d, e⟩ := splits_get rs _ h5 y (by omega) y2
      refine ⟨k + 1, r, by rwa [List.getElem?_cons_succ], ⟨by omega, b.2⟩, fun j t hj h => ?_, fun j t hj h => ?_⟩
      · rcases j with _ | j
        · rw [List.getElem?_cons_zero, Option.some.injEq] at hj
          rw [← hj]; omega
        · rw [List.getElem?_cons_succ] at hj
          exact d j t hj (by omega)
      · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [List.getElem?_cons_succ] at hj
        exact e j t hj (by omega)

/-- **What `turn` finds.** -/
theorem turn_runs {rs : List (ℤ × ℤ × ℤ)} (N : ℤ × ℤ × ℤ → ℤ) {y : ℤ} {k : ℕ} {r : ℤ × ℤ × ℤ} (hk : rs[k]? = some r)
    (h1 : ∀ j t, rs[j]? = some t → j ≤ k → t.1 ≤ y) (h2 : ∀ j t, rs[j]? = some t → k < j → y < t.1) :
    (Tree.turn (rs.map fun r => (r.1, N r)).toArray y).val = N r := by
  have hlen : k < rs.length := (List.getElem?_eq_some_iff.1 hk).1
  have get : ∀ (j : ℕ) t, rs[j]? = some t → (rs.map fun r => (r.1, N r)).toArray.getD j (0, 0) = (t.1, N t) := fun j t h => by
    simp [Array.getD_eq_getD_getElem?, h]
  have e : (last 0 (((rs.map fun r => (r.1, N r)).toArray.size : ℤ) - 1) fun j =>
      (pure (decide (((rs.map fun r => (r.1, N r)).toArray.getD j.toNat (0, 0)).1 ≤ y)) : Steps Bool)).val = k := by
    refine last_eq (by omega) (by simp only [List.size_toArray, List.length_map]; omega) (fun j j1 j2 => ?_) fun j j1 j2 => ?_
    · obtain ⟨t, ht⟩ : ∃ t, rs[j.toNat]? = some t := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [val_pure, get _ _ ht, decide_eq_true_eq]
      exact h1 _ t ht (by omega)
    · simp only [List.size_toArray, List.length_map] at j2
      obtain ⟨t, ht⟩ : ∃ t, rs[j.toNat]? = some t := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [val_pure, get _ _ ht, decide_eq_false_iff_not, not_le]
      exact h2 _ t ht (by omega)
  simp only [Tree.turn, val_bind, val_pure]
  rw [e, Int.toNat_natCast, get _ _ hk]

theorem last_le (l h : ℤ) (p : ℤ → Steps Bool) : (last l h p).val ≤ h := by
  by_cases e : l ≤ h + 1
  · exact (last_range p e).2
  · simp only [last, val_bind, val_pure]
    rw [first_empty _ (by omega)]; omega

namespace Tree

/-- The steps of `join` for each unit of oscillation, and for the node itself; `K` bounds a full reading. -/
def joinCost (P : Price) (n κ K : ℕ) : ℕ := (lg n * (κ + 1) + 1) + κ + 2 * P.unit n (2 * κ) + (lg n * (2 * K + 1) + 2) + 4

/-- **Joining two neighbours.** -/
theorem join_does (H : Family B F M lo ad) (R : S.Reads κ B F M lo ad) (hr : Runs B F M es) (ho : Osc M o) (hB : Fits B ad n) {P : Price}
    (hP : Store.FindGood P) {K : ℕ} (hK : D * (lg n + 2) + 2 * κ + 1 ≤ K) {p q : Tree} (hp : p.Is B F M lo ad es n) (hq : q.Is B F M lo ad es n)
    (hpq : q.lo = p.hi + 1) (dp : p.dep ≤ D) (dq : q.dep ≤ D) : (join S B p q).val.Is B F M lo ad es n ∧ (join S B p q).val.dep = max p.dep q.dep + 1 ∧
      ((join S B p q).val.lo = p.lo ∧ (join S B p q).val.hi = q.hi) ∧ (join S B p q).cost ≤ joinCost P n κ K * (1 + ∑ z ∈ Finset.Ico p.lo q.hi, o z) := by
  have g1 := hp.range; have g2 := hq.range
  -- the names of the node
  have rl := fun i h1 h2 => R.low i h1 h2
  have hc : ∀ i, B.n0 ≤ i → i ≤ B.n1 → (lo i ≤ p.lo ↔ i ≤ (last B.n0 B.n1 fun i => do let t ← S.low i; return decide (t ≤ p.lo)).val) := fun i h1 h2 => by
    rw [← last_iff (fun i j a b c d => ?_) h1 h2]
    · simp only [val_bind, val_pure, decide_eq_true_eq, (rl i h1 h2).1]
    · simp only [val_bind, val_pure, decide_eq_true_eq, (rl i a (b.trans c)).1, (rl j (a.trans b) c).1] at d ⊢
      exact (H.lo_mono i j a b c).trans d
  have cc := last_cost_le (κ := κ) (p := fun i => do let t ← S.low i; return decide (t ≤ p.lo)) hB.names fun i a b => by simpa using (rl i a b).2
  have cle := last_le B.n0 B.n1 fun i => do let t ← S.low i; return decide (t ≤ p.lo)
  -- the arguments of the node
  obtain ⟨xv, xc⟩ := R.adm q.hi (by omega) g2.2.2
  have mok : ∀ y, ad q.hi ≤ y → y ≤ B.x1 → ∀ z, p.lo ≤ z → z ≤ q.hi → M.ok z y := fun y y1 y2 z z1 z2 => H.mok (by omega) z2 g2.2.2 y1 y2
  have dv : ∀ y, ad q.hi ≤ y → y ≤ B.x1 → (drop S p.lo q.hi y).val = gap M p.lo q.hi y ∧ (drop S p.lo q.hi y).cost ≤ 2 * κ := fun y y1 y2 => by
    obtain ⟨a, b⟩ := R.M _ _ (mok y y1 y2 p.lo le_rfl (by omega))
    obtain ⟨c, d⟩ := R.M _ _ (mok y y1 y2 q.hi (by omega) le_rfl)
    simp only [drop, val_bind, val_pure, cost_bind, cost_pure, a, c, gap]
    exact ⟨trivial, by omega⟩
  have anti : ∀ y y', ad q.hi ≤ y → y ≤ y' → y' ≤ B.x1 → gap M p.lo q.hi y' ≤ gap M p.lo q.hi y := fun y y' a b c =>
    gap_anti H.incM (by omega) b (mok y' (a.trans b) c p.lo le_rfl (by omega)) (mok y a (b.trans c) q.hi (by omega) le_rfl)
  obtain ⟨V, hV, cV⟩ : ∃ V : Finset ℤ, (∀ y, ad q.hi ≤ y → y ≤ B.x1 → gap M p.lo q.hi y ∈ V) ∧ V.card ≤ 1 + ∑ z ∈ Finset.Ico p.lo q.hi, o z := by
    by_cases e : ad q.hi ≤ B.x1
    · refine ⟨Finset.Icc (gap M p.lo q.hi B.x1) (gap M p.lo q.hi (ad q.hi)), fun y a b => Finset.mem_Icc.2 ⟨anti y _ a b le_rfl, anti _ y le_rfl a b⟩, ?_⟩
      have := drop_le (o := o) (l := p.lo) (r := q.hi) ho (by omega) (mok _ le_rfl e) (mok _ e le_rfl)
      rw [← Nat.cast_sum] at this
      rw [Int.card_Icc]; omega
    · exact ⟨∅, fun y a b => absurd (a.trans b) e, by simp⟩
  have ax : B.x1 - ad q.hi ≤ n := by have := H.ad_mono B.s0 q.hi le_rfl (by omega) g2.2.2; have := hB.args; omega
  obtain ⟨sp, slen, sc⟩ := (hP n (2 * κ) (ad q.hi) B.x1 ax).2.2 (drop S p.lo q.hi) V (Or.inr fun y y' a b c => by
    beta_reduce
    rw [(dv y a (b.trans c)).1, (dv y' (a.trans b) c).1]; exact anti y y' a b c) fun y a b => by
      rw [(dv y a b).1]; exact ⟨hV y a b, (dv y a b).2⟩
  have rng := splits_range _ _ sp
  have slen' := splits_length _ _ sp
  -- one comparison
  have cov : ∀ i y, B.n0 ≤ i → i ≤ B.n1 → lo i ≤ p.lo → ad q.hi ≤ y → y ≤ B.x1 → Covers B lo ad i y p ∧ Covers B lo ad i y q := fun i y i1 i2 i3 y1 y2 =>
    ⟨⟨⟨i1, i2⟩, i3, (H.ad_mono _ _ (by omega) (by omega) g2.2.2).trans y1, y2⟩, ⟨i1, i2⟩, by omega, y1, y2⟩
  have fp := fun i y a => full_does (i := i) (x := y) H R hr p hp a
  have fq := fun i y a => full_does (i := i) (x := y) H R hr q hq a
  have dp' := Nat.mul_le_mul_right (lg n + 2) dp
  have dq' := Nat.mul_le_mul_right (lg n + 2) dq
  simp only [join, val_bind, val_pure, cost_bind, cost_pure, xv, val_traverseL, val_toArrayL, cost_toArrayL, List.length_map]
  generalize hC : (last B.n0 B.n1 fun i => do let t ← S.low i; return decide (t ≤ p.lo)) = C at hc cc cle ⊢
  generalize (Store.runs (drop S p.lo q.hi) B.x1 (ad q.hi)) = rs at sp slen sc rng slen' ⊢
  have name : ∀ i, B.n0 ≤ i → i ≤ C.val → i ≤ B.n1 ∧ lo i ≤ p.lo := fun i a b => ⟨b.trans cle, (hc i a (b.trans cle)).2 b⟩
  have up : ∀ y, ad q.hi ≤ y → y ≤ B.x1 → DynLIS.CubeBlock.K3.Up B.n0 C.val fun i => do
      let u ← p.full S i y; let v ← q.full S i y; return decide (u ≤ v) := fun y y1 y2 i k a b c h => by
    simp only [val_bind, val_pure, decide_eq_true_eq] at h ⊢
    obtain ⟨n1, n2⟩ := name k (a.trans b) c
    obtain ⟨m1, m2⟩ := name i a (b.trans c)
    have ci := cov i y a m1 m2 y1 y2
    have ck := cov k y (a.trans b) n1 n2 y1 y2
    exact right_up (l := p.lo) (r := q.hi) (m := p.hi) H.incF b (fun z z1 z2 => H.fok a m1 (by omega) (by omega) (by omega))
      (fun z z1 z2 => H.fok (a.trans b) n1 (by omega) (by omega) (by omega)) g1.2.1 (by omega)
      (fp i y ci.1).1 (hpq ▸ (fq i y ci.2).1) (fp k y ck.1).1 (hpq ▸ (fq k y ck.2).1) h
  refine ⟨⟨⟨hp, hq⟩, ⟨rfl, rfl, hpq⟩, by simp only [List.size_toArray, List.length_map]; omega, ?_⟩, rfl, ⟨rfl, rfl⟩, ?_⟩
  · intro i y u v i1 i2 i3 y1 y2 hu hv
    obtain ⟨k, r, hk, ⟨r1, r2, r3⟩, r4, r5⟩ := splits_get _ _ sp y y1 y2
    beta_reduce at r3
    rw [turn_runs (fun r : ℤ × ℤ × ℤ => (first B.n0 C.val fun i => do let u ← p.full S i r.1; let v ← q.full S i r.1; return decide (u ≤ v)).val) hk r4 r5,
      ← first_iff (up r.1 r1 (r2.trans y2)) i1 ((hc i i1 i2).1 i3)]
    simp only [val_bind, val_pure, decide_eq_true_eq]
    have ci := cov i r.1 i1 i2 i3 r1 (r2.trans y2)
    rw [(dv _ r1 (r2.trans y2)).1, (dv _ y1 y2).1] at r3
    have sh : ∀ z, p.lo ≤ z → z ≤ q.hi → bidV F M i y z = bidV F M i r.1 z + (M.val p.lo y - M.val p.lo r.1) := fun z z1 z2 => by
      have := shift_of_gap H.incM r2 (mok _ r1 (r2.trans y2)) (mok _ y1 y2) r3 z1 z2
      unfold bidV; omega
    have a := (fp i r.1 ci.1).1.shift hu fun z z1 z2 => sh z z1 (by omega)
    have b := (hpq ▸ (fq i r.1 ci.2).1 : IsHigh _ (p.hi + 1) _ _).shift hv fun z z1 z2 => sh z (by omega) z2
    omega
  · have tc := cost_traverseL_le (fun r : ℤ × ℤ × ℤ => (do
      let i ← first B.n0 C.val fun i => do let u ← p.full S i r.1; let v ← q.full S i r.1; return decide (u ≤ v)
      return (r.1, i) : Steps (ℤ × ℤ))) rs.val (lg n * (2 * K + 1) + 1) fun r hr => by
        have := first_cost_le (N := n) (κ := 2 * K) (lo := B.n0) (hi := C.val) (p := fun i => do
          let u ← p.full S i r.1; let v ← q.full S i r.1; return decide (u ≤ v)) (by have := hB.names; omega) fun i a b => by
            obtain ⟨n1, n2⟩ := name i a b
            have ci := cov i r.1 a n1 n2 (rng r hr).1 (rng r hr).2
            have := (fp i r.1 ci.1).2; have := (fq i r.1 ci.2).2
            simp only [cost_bind, cost_pure]; omega
        simpa only [cost_bind, cost_pure, add_zero] using this
    have tc' : (lg n * (2 * K + 1) + 1 + 1) * rs.val.length ≤ (lg n * (2 * K + 1) + 1 + 1) * (1 + ∑ z ∈ Finset.Ico p.lo q.hi, o z) :=
      Nat.mul_le_mul_left _ (slen.trans cV)
    have sc' : P.unit n (2 * κ) * (V.card + 1) ≤ P.unit n (2 * κ) * (2 * (1 + ∑ z ∈ Finset.Ico p.lo q.hi, o z)) := Nat.mul_le_mul_left _ (by omega)
    generalize ∑ z ∈ Finset.Ico p.lo q.hi, o z = O at *
    have e : joinCost P n κ K * (1 + O) = (lg n * (κ + 1) + 1 + κ) * (1 + O) + P.unit n (2 * κ) * (2 * (1 + O)) + (lg n * (2 * K + 1) + 1 + 1) * (1 + O) + 4 * (1 + O) := by
      unfold joinCost; ring
    have e' : lg n * (κ + 1) + 1 + κ ≤ (lg n * (κ + 1) + 1 + κ) * (1 + O) := Nat.le_mul_of_pos_right _ (by omega)
    omega

end Tree

end RangeLIS.BelowHalf.Sel
