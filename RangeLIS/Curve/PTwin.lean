import RangeLIS.Curve.PGood
import RangeLIS.Curve.SPath

/-!
# P4 at the two dates of a comparison: the least paths of a row are the chosen paths of S2

**Paper:** `lem:row`, `thm:two-dates`.

"Use P4–P5 at both dates for the lower and upper diagonal corners … This gives S2 the required paths and scores."

A comparison is between two dates `s`, `t` of one period with start `u`.  At each of the two dates the row of P4 is the row between `u` and this date (`Twin.row false`, `Twin.row true`).
The product of S2 has `g + 1` factors: the family of the first cut, then the `g` groups (`Twin.factor`).  All names begin at the first cut here; sources inside groups are P5.
`Twins`: any two rows on the same axes whose names all reach the first cut are of this kind (`Twins.good`, `Twins.crew`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.Curve.High (mx Best First le_mx)

/-- A row at the two dates `s` of a comparison: `U s`, `V s` are profiles and groups at the start of the period (the same for both dates in the text; nothing here needs this), `F s`, `M s` those at the date. -/
structure Twin where
  g : ℕ
  d : ℤ
  e : ℤ
  a : ℤ
  n₁ : ℤ
  l : ℤ → ℤ
  U : Bool → ℕ → Mat
  V : Bool → ℕ → Mat
  F : Bool → ℕ → Mat
  M : Bool → ℕ → Mat

namespace Twin

variable (T : Twin)

/-- The row of P4 between the start of the period and the date `s`. -/
def row (s : Bool) : Row := ⟨T.g, T.d, T.e, T.n₁, fun _ => T.a, T.l, fun k b => if b then T.F s k else T.U s k, fun k b => if b then T.M s k else T.V s k⟩

/-- "Consider a product of the above type." -/
def factor : ℕ → Factor
  | 0 => ⟨fun i x => (T.a ≤ i ∧ i ≤ T.n₁) ∧ T.l i ≤ x ∧ x ≤ T.e, fun s => T.F s 0⟩
  | k + 1 => ⟨fun x j => T.d ≤ x ∧ x ≤ j ∧ j ≤ T.e, fun s => T.M s k⟩

/-- The exterior matrix: the profiles at the last cut. -/
def last (s : Bool) : Mat := T.F s T.g

/-- The names and the exits. -/
def shape : Shape := ⟨T.a, T.n₁ + 1, T.e + 1, T.l⟩

/-- A list of cuts as a function. -/
def cut (i : ℤ) (p : List ℤ) (k : ℕ) : ℤ := (i :: p).getD k 0

variable {T} {D : ℕ} {s : Bool} {i j : ℤ} {p : List ℤ} {Q : ℕ → ℤ}

theorem factor_good (h : ∀ s, (T.row s).Good D) : ∀ k < T.g + 1, (T.factor k).Good
  | 0, _ => by
    have hc : ∀ i i', T.a ≤ i → i ≤ i' → i' ≤ T.n₁ → T.d ≤ T.l i ∧ T.l i ≤ T.l i' ∧ T.l i' ≤ T.e := (h true).clip
    refine ⟨fun a b c d hab hcd h1 h2 x j hx hx' hj hj' => ⟨⟨h1.1.1.trans hx, hx'.trans h2.1.2⟩, (hc x b (h1.1.1.trans hx) hx' h2.1.2).2.1.trans (h2.2.1.trans hj), hj'.trans h1.2.2⟩, fun s a b c d hab hcd h1 h2 => ?_, |T.a| + |T.n₁| + |T.d| + |T.e|, fun x j hx => ?_⟩
    · have := (h s).rises 0 (Nat.zero_le _) true a b c d ⟨h1.1.1, Int.lt_add_one_iff.2 h1.1.2⟩ hab (feas_iff.2 h2) hcd (Int.lt_add_one_iff.2 h1.2.2)
      exact this
    · have q := hc x x hx.1.1 le_rfl hx.1.2
      have a1 := neg_abs_le T.a; have a2 := le_abs_self T.n₁; have a3 := neg_abs_le T.d; have a4 := le_abs_self T.e
      have b1 := abs_nonneg T.a; have b2 := abs_nonneg T.n₁; have b3 := abs_nonneg T.d; have b4 := abs_nonneg T.e
      have := hx.1.1; have := hx.1.2; have := hx.2.1; have := hx.2.2
      exact ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩
  | k + 1, hk => by
    refine ⟨fun a b c d hab hcd h1 h2 x j hx hx' hj hj' => ⟨h1.1.trans hx, hx'.trans (h2.2.1.trans hj), hj'.trans h1.2.2⟩, fun s a b c d hab hcd h1 h2 => ?_, |T.d| + |T.e|, fun x j hx => ?_⟩
    · have := (h s).raw k (Nat.lt_of_succ_lt_succ hk) true a b c d ⟨h1.1, Int.lt_add_one_iff.2 (h1.2.1.trans h1.2.2)⟩ hab ⟨⟨h2.1, Int.lt_add_one_iff.2 (h2.2.1.trans h2.2.2)⟩, h2.2.1, Int.lt_add_one_iff.2 h2.2.2⟩ hcd (Int.lt_add_one_iff.2 h1.2.2)
      exact this
    · have a3 := neg_abs_le T.d; have a4 := le_abs_self T.e
      have b3 := abs_nonneg T.d; have b4 := abs_nonneg T.e
      have := hx.1; have := hx.2.1; have := hx.2.2
      exact ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩

/-- The maximum of a step, with true profiles. -/
theorem next (h : ∀ s, (T.row s).Good D) {k : ℕ} (hk : k < T.g) (hj : (T.row s).shape k |>.Feas i j) : T.F s (k + 1) i j = mx (T.l i) j fun x => T.F s k i x + T.M s k x j :=
  (h s).next k hk true i j hj

/-- A path of the product to the cut `k + 1` does not leave the feasible heights, and its score is at most the profile there. -/
theorem prefix_le (h : ∀ s, (T.row s).Good D) (hi : T.a ≤ i ∧ i ≤ T.n₁) (h0 : Q 0 = i) : ∀ k ≤ T.g, (∀ m < k + 1, (T.factor m).F (Q m) (Q (m + 1))) → (T.l i ≤ Q (k + 1) ∧ Q (k + 1) ≤ T.e) ∧ walkSum T.factor (k + 1) s Q ≤ T.F s k i (Q (k + 1))
  | 0, _, hw => by
    have := hw 0 (Nat.succ_pos 0)
    rw [h0] at this
    exact ⟨this.2, by rw [walkSum, Finset.sum_range_one, h0]; exact le_rfl⟩
  | k + 1, hk, hw => by
    obtain ⟨h1, h2⟩ := prefix_le h hi h0 k (by omega) fun m hm => hw m (by omega)
    have h3 : T.d ≤ Q (k + 1) ∧ Q (k + 1) ≤ Q (k + 2) ∧ Q (k + 2) ≤ T.e := hw (k + 1) (by omega)
    refine ⟨⟨h1.1.trans h3.2.1, h3.2.2⟩, ?_⟩
    rw [walkSum, Finset.sum_range_succ, next h hk (feas_iff.2 ⟨hi, h1.1.trans h3.2.1, h3.2.2⟩)]
    exact (Int.add_le_add_right h2 _).trans (le_mx (f := fun x => T.F s k i x + T.M s k x (Q (k + 2))) h1.1 h3.2.1)

theorem path_walk (h : ∀ s, (T.row s).Good D) (hf : T.shape.Feas i j) (hp : (T.row s).IsPath i j p) : Walk T.factor (T.g + 1) i j (cut i p) := by
  obtain ⟨hi, hj⟩ := (feas_iff (R := T.row s) (k := 0)).1 hf
  have ins := (isPath_iff.1 hp).inside hj
  refine ⟨⟨rfl, hp.last⟩, fun k hk => ?_⟩
  match k with
  | 0 => exact ⟨hi, ins 0 (Nat.zero_le _)⟩
  | k + 1 =>
    have hk : k < T.g := Nat.lt_of_succ_lt_succ hk
    have := (hp.back k hk hi.1).1.1
    exact ⟨((h s).clip i i hi.1 le_rfl hi.2).1.trans this.1, this.2, (ins (k + 1) hk).2⟩

/-- The score of a least path up to a cut is the profile there. -/
theorem path_sum (h : ∀ s, (T.row s).Good D) (hf : T.shape.Feas i j) (hp : (T.row s).IsPath i j p) : ∀ k ≤ T.g, walkSum T.factor (k + 1) s (cut i p) = T.F s k i (cut i p (k + 1))
  | 0, _ => by rw [walkSum, Finset.sum_range_one]; rfl
  | k + 1, hk => by
    obtain ⟨hi, hj⟩ := (feas_iff (R := T.row s) (k := 0)).1 hf
    have ins := (isPath_iff.1 hp).inside hj
    have ih := path_sum h hf hp k (by omega)
    have b : First (T.l i) (cut i p (k + 2)) (fun x => T.F s k i x + T.M s k x (cut i p (k + 2))) (cut i p (k + 1)) := hp.back k hk hi.1
    have nx : T.F s (k + 1) i (cut i p (k + 2)) = mx (T.l i) (cut i p (k + 2)) fun x => T.F s k i x + T.M s k x (cut i p (k + 2)) := next h hk (feas_iff.2 ⟨hi, ins (k + 1) hk⟩)
    refine Eq.trans ?_ nx.symm
    rw [walkSum, Finset.sum_range_succ]
    exact (congrArg (· + _) ih).trans b.1.eq

/-- **The least path of P4 is the chosen path of S1.** -/
theorem path_canon (h : ∀ s, (T.row s).Good D) (hf : T.shape.Feas i j) (hp : (T.row s).IsPath i j p) : Canon T.factor (T.g + 1) s i j (cut i p) := by
  obtain ⟨hi, hj⟩ := (feas_iff (R := T.row s) (k := 0)).1 hf
  have pw := path_walk h hf hp
  have ps := path_sum h hf hp
  have top : walkSum T.factor (T.g + 1) s (cut i p) = T.F s T.g i j := by rw [ps T.g le_rfl]; exact congrArg _ hp.last
  have opt : Optimal T.factor (T.g + 1) s i j (cut i p) := by
    refine ⟨pw, fun Q hQ => ?_⟩
    rw [top, ← hQ.1.2]
    exact (prefix_le h hi hQ.1.1 T.g le_rfl hQ.2).2
  refine (canon_iff (factor_good h) s).2 ⟨opt, fun Q hQ k hk heq => ?_⟩
  match k, hk with
  | 0, _ => rw [hQ.1.1.1]; exact le_rfl
  | k + 1, hk =>
    rcases Nat.lt_or_ge k T.g with q | q
    · -- the scores up to the next cut are equal
      have e1 : walkSum T.factor (T.g + 1) s Q = walkSum T.factor (T.g + 1) s (cut i p) := le_antisymm (opt.2 Q hQ.1) (hQ.2 _ pw)
      have e2 : ∑ m ∈ Finset.Ico (k + 2) (T.g + 1), (T.factor m).M s (Q m) (Q (m + 1)) = ∑ m ∈ Finset.Ico (k + 2) (T.g + 1), (T.factor m).M s (cut i p m) (cut i p (m + 1)) := Finset.sum_congr rfl fun m hm => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hm
        rw [heq m (by omega) (by omega), heq (m + 1) (by omega) (by omega)]
      have e3 : walkSum T.factor (k + 2) s Q = walkSum T.factor (k + 2) s (cut i p) := by
        unfold walkSum at e1 ⊢
        rw [← Finset.sum_range_add_sum_Ico _ (show k + 2 ≤ T.g + 1 by omega), ← Finset.sum_range_add_sum_Ico (fun m => (T.factor m).M s (cut i p m) (cut i p (m + 1))) (show k + 2 ≤ T.g + 1 by omega), e2] at e1
        exact add_right_cancel e1
      have e4 : Q (k + 2) = cut i p (k + 2) := heq (k + 2) (by omega) (by omega)
      obtain ⟨g1, g2⟩ := prefix_le h hi hQ.1.1.1 k q.le fun m hm => hQ.1.2 m (by omega)
      have g3 : T.d ≤ Q (k + 1) ∧ Q (k + 1) ≤ Q (k + 2) ∧ Q (k + 2) ≤ T.e := hQ.1.2 (k + 1) (by omega)
      have ins := (isPath_iff.1 hp).inside hj (k + 1) q
      have b : First (T.l i) (cut i p (k + 2)) (fun x => T.F s k i x + T.M s k x (cut i p (k + 2))) (cut i p (k + 1)) := hp.back k q hi.1
      refine b.2 _ (High.best_iff.2 ⟨⟨g1.1, e4 ▸ g3.2.1⟩, le_antisymm (le_mx (f := fun x => T.F s k i x + T.M s k x (cut i p (k + 2))) g1.1 (e4 ▸ g3.2.1)) ?_⟩)
      have nx : T.F s (k + 1) i (cut i p (k + 2)) = mx (T.l i) (cut i p (k + 2)) fun x => T.F s k i x + T.M s k x (cut i p (k + 2)) := next h q (feas_iff.2 ⟨hi, ins⟩)
      refine le_trans (le_of_eq nx.symm) ?_
      rw [← ps (k + 1) q, ← e3, walkSum, Finset.sum_range_succ, ← e4]
      exact Int.add_le_add_right g2 _
    · obtain rfl : k = T.g := by omega
      rw [hQ.1.1.2]; exact hp.last.le

end Twin

/-! ### Two rows on the same axes -/

/-- The first cut of every name may be written differently after the last cut. -/
def Row.flat (R : Row) : Row := { R with a := fun _ => R.a 0 }

section Flat

variable {R : Row} {D k : ℕ}

theorem Row.flat_shape (h : ∀ k ≤ R.g, R.a k = R.a 0) (hk : k ≤ R.g) : R.flat.shape k = R.shape k := by
  show (⟨R.a 0, R.n₁ + 1, R.e + 1, R.l⟩ : Shape) = ⟨R.a k, R.n₁ + 1, R.e + 1, R.l⟩; rw [h k hk]

theorem Row.Good.flat (h : ∀ k ≤ R.g, R.a k = R.a 0) (hR : R.Good D) : R.flat.Good D where
  names _ _ := le_rfl
  clip i i' h1 := hR.clip i i' (by rw [h _ le_rfl]; exact h1)
  next k hk s i j hj := hR.next k hk s i j (Row.flat_shape h hk.le ▸ hj)
  rises k hk s := by rw [Row.flat_shape h hk]; exact hR.rises k hk s
  raw := hR.raw
  masks k hk := by rw [Row.flat_shape h hk]; exact hR.masks k hk

theorem Desk.Good.flat {ν : Type} {Q : Desk ν} {Note : ℤ → ℤ → ν → Prop} {κ φ c P : ℕ} (h : ∀ k ≤ R.g, R.a k = R.a 0) (hk : k ≤ R.g) (hQ : Q.Good R Note k κ φ D c P) : Q.Good R.flat Note k κ φ D c P where
  points L ord hL := hQ.points L ord fun p hp => by
    have q := hL p hp
    exact ⟨Row.flat_shape h hk ▸ q.pair, q.sites, q.holds, q.runs⟩
  frozen L ord hL := hQ.frozen L ord fun p hp => Row.flat_shape h hk ▸ hL p hp
  before i j hj := hQ.before i j (Row.flat_shape h hk ▸ hj)
  screen := by rw [Row.flat_shape h hk]; exact hQ.screen

theorem Crew.Good.flat {ν : Type} {C : Crew ν} {Note : ℕ → ℤ → ℤ → ν → Prop} {κ φ : ℕ} {c P P₀ : ℕ → ℕ} (h : ∀ k ≤ R.g, R.a k = R.a 0) (hC : C.Good R Note κ φ D c P P₀) : C.Good R.flat Note κ φ D c P P₀ where
  ends := hC.ends
  first k hk := (hC.first k hk).trans (h k hk)
  init k hk L ord hL := hC.init k hk L ord fun q hq => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hL q hq
    exact ⟨⟨by rw [h k hk]; exact h1, fun k' hk' => by rw [h k' (hk'.le.trans hk)]; exact h2 k' hk'⟩, h3⟩
  desk k hk := (hC.desk k hk).flat h hk.le

end Flat

/-- Two rows with the same groups, axes and clips; all names reach the first cut. -/
structure Twins (R : Bool → Row) : Prop where
  same : (R true).g = (R false).g ∧ (R true).d = (R false).d ∧ (R true).e = (R false).e ∧ (R true).n₁ = (R false).n₁ ∧ (R true).l = (R false).l
  first : ∀ s, ∀ k ≤ (R s).g, (R s).a k = (R false).a 0

def Twin.of (R : Bool → Row) : Twin := ⟨(R false).g, (R false).d, (R false).e, (R false).a 0, (R false).n₁, (R false).l, fun s k => (R s).F k false, fun s k => (R s).M k false, fun s k => (R s).F k true, fun s k => (R s).M k true⟩

theorem Twins.row {R : Bool → Row} (h : Twins R) (s : Bool) : (Twin.of R).row s = (R s).flat := by
  have e : ∀ s, (fun (k : ℕ) (b : Bool) => if b then (R s).F k true else (R s).F k false) = (R s).F ∧ (fun (k : ℕ) (b : Bool) => if b then (R s).M k true else (R s).M k false) = (R s).M := fun s =>
    ⟨by funext k b; cases b <;> rfl, by funext k b; cases b <;> rfl⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.same
  have h6 := h.first true 0 (Nat.zero_le _)
  cases s
  · show (⟨_, _, _, _, _, _, _, _⟩ : Row) = ⟨_, _, _, _, _, _, _, _⟩
    exact congrArg₂ (Row.mk _ _ _ _ _ _) (e false).1 (e false).2
  · show (⟨_, _, _, _, _, _, _, _⟩ : Row) = ⟨_, _, _, _, _, _, _, _⟩
    rw [h1, h2, h3, h4, h5, h6]
    exact congrArg₂ (Row.mk _ _ _ _ _ _) (e true).1 (e true).2

theorem Twins.good {R : Bool → Row} (h : Twins R) {D : ℕ} {s : Bool} (hR : (R s).Good D) : ((Twin.of R).row s).Good D := by
  rw [h.row]; exact hR.flat fun k hk => (h.first s k hk).trans (h.first s 0 (Nat.zero_le _)).symm

theorem Twins.crew {R : Bool → Row} (h : Twins R) {ν : Type} {C : Crew ν} {Note : ℕ → ℤ → ℤ → ν → Prop} {κ φ D : ℕ} {c P P₀ : ℕ → ℕ} {s : Bool} (hC : C.Good (R s) Note κ φ D c P P₀) : C.Good ((Twin.of R).row s) Note κ φ D c P P₀ := by
  rw [h.row]; exact hC.flat fun k hk => (h.first s k hk).trans (h.first s 0 (Nat.zero_le _)).symm

end RangeLIS.Curve.Pass
