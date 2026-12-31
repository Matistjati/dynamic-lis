module

public import RangeLIS.BelowHalf.PartDefs

/-!
# The size of the numbers in a partition

For any points with heights between `-H` and `H`, in any order, also with equal heights, and also for an empty range `[a, b]`.

* **`part_size`**: every term of `partS` on `[a, b]` has coordinates between `-H - 2` and `H + 2`, its points are a sublist of the given ones, and its number is below the next free
  number, which is at most `id + 1 + 6 f |Z| ^ 2` for the fuel `f`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open Steps WaveLIS

variable {H : ℤ}

/-- A bin between `-H` and `H`. -/
def Bin.In (H : ℤ) (x : Bin) : Prop := |x.lo| ≤ H ∧ |x.hi| ≤ H

/-- A term with all coordinates between `-H` and `H`. -/
def Term.In (H : ℤ) (t : Term) : Prop := |t.l| ≤ H ∧ |t.h| ≤ H ∧ |t.v| ≤ H ∧ |t.w| ≤ H

/-- All heights are between `-H` and `H`. -/
def Level (H : ℤ) (Z : List Point) : Prop := ∀ z ∈ Z, |z.2| ≤ H

theorem runs_size (B : ℕ) {hi : ℤ} (hh : |hi| ≤ H) : ∀ (ks : List Point) (t : Ordnode ℤ) (e wd : ℕ) (st : ℤ), |st| ≤ H → (∀ z ∈ ks, |z.2| ≤ H ∧ |z.2 - 1| ≤ H) →
    (runs B hi t e wd st ks).val.length ≤ ks.length + 1 ∧ ∀ x ∈ (runs B hi t e wd st ks).val, x.In H
  | [], t, e, wd, st, hs, _ => ⟨le_rfl, fun x hx => by
    simp only [runs, val_bind, val_pure, List.mem_singleton] at hx
    subst hx; exact ⟨hs, hh⟩⟩
  | p :: ks, t, e, wd, st, hs, hk => by
    have hp := hk p List.mem_cons_self
    have ih := fun t e wd st hs => runs_size B hh ks t e wd st hs fun z hz => hk z (List.mem_cons_of_mem _ hz)
    simp only [runs, val_bind]
    split_ifs
    all_goals first
      | (obtain ⟨a, b⟩ := ih _ _ _ _ hs; exact ⟨a.trans (Nat.le_succ _), b⟩)
      | (obtain ⟨a, b⟩ := ih _ _ _ _ hp.1; exact ⟨a.trans (Nat.le_succ _), b⟩)
      | (obtain ⟨a, b⟩ := ih _ _ _ _ hp.1
         refine ⟨Nat.succ_le_succ a, fun x hx => ?_⟩
         rcases List.mem_cons.1 hx with rfl | hx
         · exact ⟨hs, hp.2⟩
         · exact b x hx)

theorem bins_size (B S : ℕ) {lo hi : ℤ} (hl : |lo| ≤ H) (hh : |hi| ≤ H) {Z : List Point} (hZ : ∀ z ∈ Z, |z.2| ≤ H ∧ |z.2 - 1| ≤ H) :
    (binsS B S lo hi Z).val.length ≤ Z.length + 1 ∧ ∀ x ∈ (binsS B S lo hi Z).val, x.In H := by
  simp only [binsS, val_bind, val_lenL, val_ofPair]
  have := runs_size B hh (msort DynLIS.CubeOuter.O2.byKey Z.length Z).1 .nil 0 S lo hl fun z hz => hZ z ((msort_perm _ _ _).mem_iff.1 hz)
  rwa [msort_length] at this

theorem lastLow_size : ∀ (xs : List Bin) (d : ℤ), |d| ≤ H → (∀ x ∈ xs, x.In H) → |(lastLow d xs).val| ≤ H
  | [], d, hd, _ => hd
  | x :: xs, d, hd, h => by
    simp only [lastLow, val_bind, val_ite]
    split_ifs
    · exact lastLow_size xs _ (h x List.mem_cons_self).2 fun x hx => h x (List.mem_cons_of_mem _ hx)
    · exact hd

theorem row_size {s : Bin} (hs : s.In H) (acc : List Term) : ∀ xs : List Bin, (∀ x ∈ xs, x.In H) → (∀ t ∈ acc, t.In H) →
    (rowS s acc xs).val.length ≤ xs.length + acc.length ∧ ∀ t ∈ (rowS s acc xs).val, t.In H
  | [], _, ha => ⟨by simp [rowS], ha⟩
  | x :: xs, hx, ha => by
    obtain ⟨a, b⟩ := row_size hs acc xs (fun x h => hx x (List.mem_cons_of_mem _ h)) ha
    simp only [rowS, val_bind, val_pure]
    split_ifs
    · exact ⟨by simp only [List.length_cons]; omega, b⟩
    · refine ⟨by simp only [List.length_cons]; omega, fun t ht => ?_⟩
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨hs.1, hs.2, (hx x List.mem_cons_self).1, (hx x List.mem_cons_self).2⟩
      · exact b t ht

theorem grid_size {J : List Bin} (hJ : ∀ x ∈ J, x.In H) {acc : List Term} (ha : ∀ t ∈ acc, t.In H) : ∀ A : List Bin, (∀ x ∈ A, x.In H) →
    (gridS J acc A).val.length ≤ A.length * J.length + acc.length ∧ ∀ t ∈ (gridS J acc A).val, t.In H
  | [], _ => ⟨by simp [gridS], ha⟩
  | s :: A, h => by
    obtain ⟨a, b⟩ := grid_size hJ ha A fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨c, d⟩ := row_size (h s List.mem_cons_self) (gridS J acc A).val J hJ b
    simp only [gridS, val_bind]
    refine ⟨?_, d⟩
    rw [List.length_cons, Nat.succ_mul]; omega

/-- **The terms of a node**, for `m` points. -/
theorem cross_size (B S : ℕ) {a c b : ℤ} (ha : |a| ≤ H) (hc : |c| ≤ H) (hb : |b| ≤ H) {below above : List Point} (h1 : Level H below) (h2 : Level H above) {m : ℕ} (hm : below.length + above.length ≤ m) :
    (crossS B S a c b below above).val.length ≤ (m + 1) ^ 2 + 1 ∧ ∀ t ∈ (crossS B S a c b below above).val, t.In (H + 1) := by
  have w : ∀ {x : ℤ}, |x| ≤ H → |x| ≤ H + 1 := fun h => by omega
  have n : ∀ {x : ℤ}, |x| ≤ H → |1 - x| ≤ H + 1 ∧ |x - 1| ≤ H + 1 ∧ |-x| ≤ H + 1 := fun h => by rw [abs_le] at h; simp only [abs_le]; omega
  obtain ⟨a1, a2⟩ := bins_size (H := H + 1) B S (lo := 1 - c) (hi := -a) (n hc).1 (n ha).2.2 (Z := below.map (turnP 0 0)) fun z hz => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    have := h1 y hy
    simp only [turnP]; rw [abs_le] at this; simp only [abs_le]; omega
  obtain ⟨b1, b2⟩ := bins_size (H := H + 1) B S (lo := c) (hi := b) (w hc) (w hb) (Z := above) fun z hz => ⟨w (h2 z hz), (n (h2 z hz)).2.1⟩
  rw [List.length_map] at a1
  have u := lastLow_size (binsS B S (1 - c) (-a) (below.map (turnP 0 0))).val (1 - c) (n hc).1 a2
  have v := lastLow_size (binsS B S c b above).val c (w hc) b2
  simp only [crossS, val_bind, val_mapL]
  obtain ⟨g1, g2⟩ := grid_size (H := H + 1) (J := (binsS B S c b above).val) b2 (acc := [⟨.low, -(lastLow (1 - c) (binsS B S (1 - c) (-a) (below.map (turnP 0 0))).val).val, c - 1, c,
    (lastLow c (binsS B S c b above).val).val⟩]) (by
      intro t ht; obtain rfl := List.mem_singleton.1 ht
      exact ⟨by rw [abs_neg]; exact u, (n hc).2.1, w hc, v⟩)
    ((binsS B S (1 - c) (-a) (below.map (turnP 0 0))).val.map fun x : Bin => (⟨-x.hi, -x.lo, x.low⟩ : Bin)) (by
      intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ⟨by simpa using (a2 y hy).2, by simpa using (a2 y hy).1⟩)
  refine ⟨g1.trans ?_, g2⟩
  rw [List.length_map, List.length_singleton]
  have := Nat.mul_le_mul a1 b1
  have h3 : (below.length + 1) * (above.length + 1) ≤ (m + 1) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  omega

/-- An entry: its term, its points, and its number between `i` and `j`. -/
def Entry.In (H : ℤ) (Z : List Point) (i j : ℕ) (e : Entry) : Prop := e.term.In H ∧ List.Sublist e.pts Z ∧ i ≤ e.id ∧ e.id < j

theorem Entry.In.mono {Z Z' : List Point} {i j i' j' : ℕ} {e : Entry} (h : e.In H Z i j) (s : List.Sublist Z Z') (hi : i' ≤ i) (hj : j ≤ j') : e.In H Z' i' j' :=
  ⟨h.1, h.2.1.trans s, hi.trans h.2.2.1, h.2.2.2.trans_le hj⟩

theorem entries_size (Z : List Point) : ∀ (ts : List Term) (i : ℕ), (∀ t ∈ ts, t.In H) → (entriesS Z i ts).val.length = ts.length ∧ ∀ e ∈ (entriesS Z i ts).val, e.In H Z i (i + ts.length)
  | [], i, _ => ⟨rfl, by simp [entriesS]⟩
  | t :: ts, i, h => by
    obtain ⟨a, b⟩ := entries_size Z ts (i + 1) fun t ht => h t (List.mem_cons_of_mem _ ht)
    simp only [entriesS, val_bind, val_pure, val_filterL]
    refine ⟨by simp only [List.length_cons, a], fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨h t List.mem_cons_self, List.filter_sublist, le_rfl, by simp only [List.length_cons]; omega⟩
    · exact (b e he).mono (List.Sublist.refl _) (by omega) (by simp only [List.length_cons]; omega)

/-- **All terms of a partition**, and how many numbers it takes. -/
theorem part_size (B S P : ℕ) : ∀ (f : ℕ) (a b : ℤ) (id : ℕ) (Z : List Point), -H ≤ a ∧ a ≤ H + 1 → -H - 1 ≤ b ∧ b ≤ H → Level H Z → let r := (partS B S P f a b id Z).val
    id ≤ r.2 ∧ r.2 ≤ id + 1 + 6 * f * Z.length ^ 2 ∧ ∀ e ∈ r.1.entries, e.In (H + 2) Z id r.2 := by
  have leaf : ∀ (f : ℕ) (a b : ℤ) (id : ℕ) (Z : List Point), -H ≤ a ∧ a ≤ H + 1 → -H - 1 ≤ b ∧ b ≤ H → let r : Part × ℕ := (.leaf ⟨id, ⟨.leaf, a, b, a, b⟩, Z⟩, id + 1)
      id ≤ r.2 ∧ r.2 ≤ id + 1 + 6 * f * Z.length ^ 2 ∧ ∀ e ∈ r.1.entries, e.In (H + 2) Z id r.2 := fun f a b id Z ha hb => by
    have h1 : |a| ≤ H + 2 := by rw [abs_le]; omega
    have h2 : |b| ≤ H + 2 := by rw [abs_le]; omega
    refine ⟨Nat.le_succ _, Nat.le_add_right _ _, fun e he => ?_⟩
    obtain rfl := List.mem_singleton.1 he
    exact ⟨⟨h1, h2, h1, h2⟩, List.Sublist.refl _, le_rfl, Nat.lt_succ_self _⟩
  intro f
  induction f with
  | zero => intro a b id Z ha hb _; exact leaf 0 a b id Z ha hb
  | succ f ih =>
    intro a b id Z ha hb hZ
    by_cases hm : Z.length ≤ P
    · have e : (partS B S P (f + 1) a b id Z).val = (.leaf ⟨id, ⟨.leaf, a, b, a, b⟩, Z⟩, id + 1) := by
        rw [partS]; simp only [val_bind, val_lenL, hm, if_true, val_pure]
      rw [e]; exact leaf (f + 1) a b id Z ha hb
    simp only [partS, val_bind, val_lenL, hm, if_false, val_filterL, val_pure]
    obtain ⟨c, hc⟩ : ∃ c, c = (a + b + 1) / 2 := ⟨_, rfl⟩
    rw [← hc]
    have c1 : -H ≤ c ∧ c ≤ H + 1 := by omega
    have s1 : List.Sublist (Z.filter fun z => decide (z.2 ≤ c)) Z := List.filter_sublist
    have s2 : List.Sublist (Z.filter fun z => decide (c < z.2)) Z := List.filter_sublist
    have s3 : List.Sublist ((Z.filter fun z => decide (z.2 ≤ c)).filter fun z => decide (z.2 ≤ c - 1)) (Z.filter fun z => decide (z.2 ≤ c)) := List.filter_sublist
    have sum : (Z.filter fun z => decide (z.2 ≤ c)).length + (Z.filter fun z => decide (c < z.2)).length = Z.length := by
      have := List.length_eq_length_filter_add (l := Z) fun z => decide (z.2 ≤ c)
      rw [this]; congr 2
      exact List.filter_congr fun z _ => by by_cases h : z.2 ≤ c <;> simp [h, not_lt.2, not_le.1]
    have low : ∀ {Z' : List Point}, List.Sublist Z' Z → Level H Z' := fun s z hz => hZ z (s.subset hz)
    obtain ⟨x1, x2⟩ := cross_size (H := H + 1) B S (a := a) (c := c) (b := b) (by rw [abs_le]; omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
      (below := Z.filter fun z => decide (z.2 ≤ c)) (above := Z.filter fun z => decide (c < z.2)) (fun z hz => (low s1 z hz).trans (by omega)) (fun z hz => (low s2 z hz).trans (by omega)) sum.le
    rw [show H + 1 + 1 = H + 2 by ring] at x2
    generalize (crossS B S a c b (Z.filter fun z => decide (z.2 ≤ c)) (Z.filter fun z => decide (c < z.2))).val = ts at x1 x2
    obtain ⟨e1, e2⟩ := entries_size (H := H + 2) Z ts id x2
    generalize (entriesS Z id ts).val = es at e1 e2
    obtain ⟨l1, l2, l3⟩ := ih a (c - 1) (id + es.length) ((Z.filter fun z => decide (z.2 ≤ c)).filter fun z => decide (z.2 ≤ c - 1)) ha (by omega) (low (s3.trans s1))
    generalize (partS B S P f a (c - 1) (id + es.length) ((Z.filter fun z => decide (z.2 ≤ c)).filter fun z => decide (z.2 ≤ c - 1))).val = L at l1 l2 l3
    obtain ⟨r1, r2, r3⟩ := ih c b L.2 (Z.filter fun z => decide (c < z.2)) c1 hb (low s2)
    generalize (partS B S P f c b L.2 (Z.filter fun z => decide (c < z.2))).val = R at r1 r2 r3
    refine ⟨by omega, ?_, fun e he => ?_⟩
    · have q1 : ((Z.filter fun z => decide (z.2 ≤ c)).filter fun z => decide (z.2 ≤ c - 1)).length ^ 2 + (Z.filter fun z => decide (c < z.2)).length ^ 2 ≤ Z.length ^ 2 := by
        have := s3.length_le
        rw [← sum]; nlinarith
      have q2 : 6 * f * ((Z.filter fun z => decide (z.2 ≤ c)).filter fun z => decide (z.2 ≤ c - 1)).length ^ 2 + 6 * f * (Z.filter fun z => decide (c < z.2)).length ^ 2 ≤ 6 * f * Z.length ^ 2 := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ q1
      have q3 : (Z.length + 1) ^ 2 + 2 ≤ 6 * Z.length ^ 2 := by
        have : 1 ≤ Z.length := by omega
        nlinarith
      have q4 : 6 * (f + 1) * Z.length ^ 2 = 6 * f * Z.length ^ 2 + 6 * Z.length ^ 2 := by ring
      omega
    · simp only [Part.entries, List.mem_append] at he
      rcases he with he | he | he
      · exact (e2 e he).mono (List.Sublist.refl _) le_rfl (show id + ts.length ≤ R.2 by omega)
      · exact (l3 e he).mono (s3.trans s1) (by omega) (by omega)
      · exact (r3 e he).mono s2 (by omega) le_rfl

/-- All dividers of a partition. -/
def Part.divs : Part → List ℤ
  | .leaf _ => []
  | .node c _ L R => c :: (L.divs ++ R.divs)

/-- **The dividers**, for any points. -/
theorem part_divs (B S P : ℕ) : ∀ (f : ℕ) (a b : ℤ) (id : ℕ) (Z : List Point), -H ≤ a ∧ a ≤ H + 1 → -H - 1 ≤ b ∧ b ≤ H → ∀ c ∈ (partS B S P f a b id Z).val.1.divs, |c| ≤ H + 1
  | 0, a, b, id, Z, _, _, c, hc => by simp [partS, Part.divs] at hc
  | f + 1, a, b, id, Z, ha, hb, c, hc => by
    by_cases hm : Z.length ≤ P
    · simp only [partS, val_bind, val_lenL, hm, if_true, val_pure, Part.divs, List.not_mem_nil] at hc
    · simp only [partS, val_bind, val_lenL, hm, if_false, val_pure, Part.divs, List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · rw [abs_le]; omega
      · exact part_divs B S P f _ _ _ _ ha (by omega) c hc
      · exact part_divs B S P f _ _ _ _ (by omega) hb c hc

end RangeLIS.BelowHalf
