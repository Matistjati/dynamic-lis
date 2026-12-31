import RangeLIS.Curve.PStatements
import RangeLIS.Curve.HMax
import RangeLIS.Curve.RPieces

/-!
# P3, the mathematics: winners in order, and why the four tests certify a constant

**Paper:** `lem:frozen`, `lem:group-line`.

`win_mono`: "the names and the two lists of intervals are each nondecreasing": least winners grow with name and exit, for the true and for the frozen maximum.
`gap_const`: the true winners of all exits of a piece are in one run `B`; the frozen ones at both ends are below, in or above `B`; then `G^t - Ĝ^t` rises, is constant, or falls, so it is constant if it is equal at both ends.
`rows_vary`: the internal variation of a difference with `k` masks on ordered lines (name fixed, exit varying) is at most `2 k`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve.High (mx First Best le_mx mx_le mx_mem exists_first)

variable {R : Row} {k D : ℕ} {i i' j j' x x' : ℤ}

/-! ### Names and exits -/

theorem Row.Good.names_le (h : R.Good D) : ∀ {k k' : ℕ}, k ≤ k' → k' ≤ R.g → R.a k' ≤ R.a k := by
  intro k k' h1 h2
  induction k', h1 using Nat.le_induction with
  | base => exact le_rfl
  | succ k' _ ih => exact (h.names k' (by omega)).trans (ih (by omega))

/-- A name that reaches the cut `k`, and an exit in its domain. -/
theorem feas_iff : (R.shape k).Feas i j ↔ (R.a k ≤ i ∧ i ≤ R.n₁) ∧ R.l i ≤ j ∧ j ≤ R.e := by
  unfold Shape.Feas Shape.Row Row.shape; dsimp only; omega

theorem Row.Good.clip_le (h : R.Good D) (hk : k ≤ R.g) (h1 : R.a k ≤ i) (h2 : i ≤ i') (h3 : i' ≤ R.n₁) : R.d ≤ R.l i ∧ R.l i ≤ R.l i' ∧ R.l i' ≤ R.e :=
  h.clip i i' ((h.names_le hk le_rfl).trans h1) h2 h3

theorem Row.Good.feas_next (h : R.Good D) (hk : k < R.g) (hf : (R.shape k).Feas i j) : (R.shape (k + 1)).Feas i j := by
  rw [feas_iff] at hf ⊢
  exact ⟨⟨(h.names k hk).trans hf.1.1, hf.1.2⟩, hf.2⟩

/-! ### Winners -/

/-- What a name maximizes, for the profile at the date `s` and the group at `t`: `true` is the true maximum, `false` the frozen one. -/
def Row.aim (R : Row) (k : ℕ) (s : Bool) (i j x : ℤ) : ℤ := R.F k s i x + R.M k true x j

/-- The exchange of two winners. -/
theorem Row.Good.exchange (h : R.Good D) (hk : k < R.g) (s : Bool) (hf : (R.shape k).Feas i j) (hf' : (R.shape k).Feas i' j') (h1 : i ≤ i') (h2 : j ≤ j') (h3 : R.l i' ≤ x') (h4 : x' ≤ x) (h5 : x ≤ j) :
    R.aim k s i j x + R.aim k s i' j' x' ≤ R.aim k s i j x' + R.aim k s i' j' x := by
  rw [feas_iff] at hf hf'
  have c := h.clip_le hk.le hf.1.1 h1 hf'.1.2
  have e1 := h.rises k hk.le s i i' x' x (by unfold Shape.Row Row.shape; dsimp only; omega) h1 (feas_iff.2 ⟨hf'.1, h3, by omega⟩) h4 (by unfold Row.shape; dsimp only; omega)
  have e2 := h.raw k hk true x' x j j' (by unfold Shape.Row Row.pairs; dsimp only; omega) h4 (by unfold Shape.Feas Shape.Row Row.pairs; dsimp only; omega) h2 (by unfold Row.pairs; dsimp only; omega)
  unfold Row.aim; omega

/-- **Least winners are in order.** -/
theorem Row.Good.win_mono (h : R.Good D) (hk : k < R.g) (s : Bool) (hf : (R.shape k).Feas i j) (hf' : (R.shape k).Feas i' j') (h1 : i ≤ i') (h2 : j ≤ j') (hx : First (R.l i) j (R.aim k s i j) x) (hx' : First (R.l i') j' (R.aim k s i' j') x') :
    x ≤ x' := by
  by_contra q
  have q : x' < x := not_le.1 q
  have c := (h.clip_le hk.le (feas_iff.1 hf).1.1 h1 (feas_iff.1 hf').1.2).2.1
  have e := h.exchange hk s hf hf' h1 h2 hx'.1.1.1 q.le hx.1.1.2
  have b1 := hx'.1.2 x (hx'.1.1.1.trans q.le) (hx.1.1.2.trans h2)
  have b2 : Best (R.l i) j (R.aim k s i j) x' := ⟨⟨c.trans hx'.1.1.1, q.le.trans hx.1.1.2⟩, fun y y1 y2 => (hx.1.2 y y1 y2).trans (by omega)⟩
  exact absurd (hx.2 x' b2) (by omega)

/-- The value and the least winner at the exit `j`. -/
def Row.At (R : Row) (k : ℕ) (s : Bool) (i j : ℤ) (v : ℤ × ℤ) : Prop := v.1 = mx (R.l i) j (R.aim k s i j) ∧ First (R.l i) j (R.aim k s i j) v.2

theorem Row.At.val {s : Bool} {v : ℤ × ℤ} (h : R.At k s i j v) : v.1 = R.aim k s i j v.2 := h.1.trans h.2.1.eq.symm

theorem Row.At.le {s : Bool} {v : ℤ × ℤ} (h : R.At k s i j v) (h1 : R.l i ≤ x) (h2 : x ≤ j) : R.aim k s i j x ≤ v.1 := h.val ▸ h.2.1.2 x h1 h2

theorem at_exists (k : ℕ) (s : Bool) (h : R.l i ≤ j) : ∃ v, R.At k s i j v := by
  obtain ⟨x, hx⟩ := exists_first h (R.aim k s i j)
  exact ⟨(_, x), rfl, hx⟩

theorem Row.At.unique {s : Bool} {v w : ℤ × ℤ} (h : R.At k s i j v) (h' : R.At k s i j w) : v = w := Prod.ext (h.1.trans h'.1.symm) (h.2.unique h'.2)

theorem Row.Good.at_mono (h : R.Good D) (hk : k < R.g) {s : Bool} {v v' : ℤ × ℤ} (hf : (R.shape k).Feas i j) (hf' : (R.shape k).Feas i' j') (h1 : i ≤ i') (h2 : j ≤ j') (hv : R.At k s i j v) (hv' : R.At k s i' j' v') : v.2 ≤ v'.2 :=
  h.win_mono hk s hf hf' h1 h2 hv.2 hv'.2

/-- The true value is the profile at the next cut. -/
theorem Row.Good.at_true (h : R.Good D) (hk : k < R.g) {v : ℤ × ℤ} (hf : (R.shape k).Feas i j) (hv : R.At k true i j v) : v.1 = R.F (k + 1) true i j := by
  rw [h.next k hk true i j hf]; exact hv.1

/-! ### One run, and frozen winners on one side of it -/

/-- The numbers of `side`. -/
theorem side_cases (p : Piece) (hp : p.1 ≤ p.2.1) {w w' : ℤ} (h : side p w = side p w') (hw : w ≤ w') : w' < p.1 ∨ (p.1 ≤ w ∧ w' ≤ p.2.1) ∨ p.2.1 < w := by
  unfold side at h
  split_ifs at h <;> omega

/-- **The advantage of the run is constant.**  `W j`, `H j`: true and frozen value and winner at the exit `j`. -/
theorem Row.Good.gap_const (h : R.Good D) (hk : k < R.g) {j₀ j₁ : ℤ} {p : Piece} {W H : ℤ → ℤ × ℤ} (hi : R.a k ≤ i ∧ i ≤ R.n₁) (hl : R.l i ≤ j₀) (he : j₁ ≤ R.e)
    (hW : ∀ j, j₀ ≤ j → j ≤ j₁ → R.At k true i j (W j)) (hH : ∀ j, j₀ ≤ j → j ≤ j₁ → R.At k false i j (H j)) (hp : ∀ x, p.1 ≤ x → x ≤ p.2.1 → R.turn k i x = p.2.2)
    (in₀ : p.1 ≤ (W j₀).2 ∧ (W j₀).2 ≤ p.2.1) (in₁ : p.1 ≤ (W j₁).2 ∧ (W j₁).2 ≤ p.2.1) (hs : side p (H j₀).2 = side p (H j₁).2) (eq : (W j₀).1 - (H j₀).1 = (W j₁).1 - (H j₁).1) :
    ∀ j, j₀ ≤ j → j ≤ j₁ → (W j).1 - (H j).1 = (W j₀).1 - (H j₀).1 := by
  intro j hj₀ hj₁
  have hj := hj₀.trans hj₁
  have fe : ∀ j, j₀ ≤ j → j ≤ j₁ → (R.shape k).Feas i j := fun j a b => feas_iff.2 ⟨hi, by omega, by omega⟩
  have inW : ∀ j, j₀ ≤ j → j ≤ j₁ → p.1 ≤ (W j).2 ∧ (W j).2 ≤ p.2.1 := fun j a b =>
    ⟨in₀.1.trans (h.at_mono hk (fe _ le_rfl hj) (fe j a b) le_rfl a (hW _ le_rfl hj) (hW j a b)), (h.at_mono hk (fe j a b) (fe _ hj le_rfl) le_rfl b (hW j a b) (hW _ hj le_rfl)).trans in₁.2⟩
  have ordH : ∀ j j', j₀ ≤ j → j ≤ j' → j' ≤ j₁ → (H j).2 ≤ (H j').2 := fun j j' a b c => h.at_mono hk (fe j a (b.trans c)) (fe j' (a.trans b) c) le_rfl b (hH j a (b.trans c)) (hH j' (a.trans b) c)
  -- in the run the true aim is the frozen aim plus the value of the run
  have up : ∀ j x, p.1 ≤ x → x ≤ p.2.1 → R.aim k true i j x = R.aim k false i j x + p.2.2 := fun j x a b => by have := hp x a b; unfold Row.turn at this; unfold Row.aim; omega
  have raw : ∀ x x' j j', R.l i ≤ x → x ≤ x' → x' ≤ j → j ≤ j' → j' ≤ j₁ → R.M k true x j' + R.M k true x' j ≤ R.M k true x j + R.M k true x' j' := fun x x' j j' a b c d f => by
    have c1 := h.clip_le hk.le hi.1 le_rfl hi.2
    exact h.raw k hk true x x' j j' (by unfold Shape.Row Row.pairs; dsimp only; omega) b (by unfold Shape.Feas Shape.Row Row.pairs; dsimp only; omega) d (by unfold Row.pairs; dsimp only; omega)
  have hpp : p.1 ≤ p.2.1 := in₀.1.trans in₀.2
  -- the three cases
  have key : (∀ j j', j₀ ≤ j → j ≤ j' → j' ≤ j₁ → (W j).1 - (H j).1 ≤ (W j').1 - (H j').1) ∨ ∀ j j', j₀ ≤ j → j ≤ j' → j' ≤ j₁ → (W j').1 - (H j').1 ≤ (W j).1 - (H j).1 := by
    rcases side_cases p hpp hs (ordH _ _ le_rfl hj le_rfl) with c | c | c
    · left
      intro j j' a b f
      have w := inW j a (b.trans f)
      have q := ordH j' j₁ (a.trans b) f le_rfl
      have w1 := (hW j a (b.trans f)).2.1.1
      have w2 := (hH j' (a.trans b) f).2.1.1
      have e1 := (hW j a (b.trans f)).val
      have e2 := (hH j' (a.trans b) f).val
      have e3 := (hH j a (b.trans f)).le w2.1 (by omega)
      have e4 := (hW j' (a.trans b) f).le w1.1 (w1.2.trans b)
      have e5 := raw (H j').2 (W j).2 j j' w2.1 (by omega) w1.2 b f
      unfold Row.aim at e1 e2 e3 e4; omega
    · left
      intro j j' a b f
      have q : ∀ j, j₀ ≤ j → j ≤ j₁ → (W j).1 - (H j).1 = p.2.2 := by
        intro j a b
        have q1 := ordH j₀ j le_rfl a b
        have q2 := ordH j j₁ a b le_rfl
        have w := inW j a b
        have e1 := (hW j a b).val
        have e2 := (hH j a b).val
        have w1 := (hW j a b).2.1.1
        have w2 := (hH j a b).2.1.1
        have e3 := (hH j a b).le w1.1 w1.2
        have e4 := (hW j a b).le w2.1 w2.2
        rw [up j _ w.1 w.2] at e1
        rw [up j _ (by omega) (by omega)] at e4
        omega
      rw [q j a (b.trans f), q j' (a.trans b) f]
    · right
      intro j j' a b f
      have w := inW j' (a.trans b) f
      have q := ordH j₀ j le_rfl a (b.trans f)
      have w1 := (hW j' (a.trans b) f).2.1.1
      have w2 := (hH j a (b.trans f)).2.1.1
      have e1 := (hW j' (a.trans b) f).val
      have e2 := (hH j a (b.trans f)).val
      have e3 := (hH j' (a.trans b) f).le w2.1 (w2.2.trans b)
      have e4 := (hW j a (b.trans f)).le w1.1 (by omega)
      have e5 := raw (W j').2 (H j).2 j j' w1.1 (by omega) w2.2 b f
      unfold Row.aim at e1 e2 e3 e4; omega
  rcases key with key | key
  · have := key _ _ le_rfl hj₀ hj₁; have := key _ _ hj₀ hj₁ le_rfl; omega
  · have := key _ _ le_rfl hj₀ hj₁; have := key _ _ hj₀ hj₁ le_rfl; omega

/-! ### Variation on ordered lines -/

/-- The jump between the diagonal corners. -/
def leap (D : Mat) (b : Box) : ℕ := (D b.r₂ b.c₂ - D b.r₁ b.c₁).natAbs

open Classical in
/-- **The jumps on ordered boxes are at most two for each mask.** -/
theorem leaps_le {S : Shape} {k : ℕ} {D : Mat} (h : Masks S k D) {L : List Box} (hL : Ordered L) (hin : ∀ b ∈ L, b.In S) : (L.map (leap D)).sum ≤ 2 * k := by
  induction h with
  | zero h =>
    refine le_of_eq (List.sum_eq_zero fun n hn => ?_)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hn
    have h1 := (hin b hb).1
    unfold leap
    rw [h _ _ ((hin b hb).2 b.r₂ b.c₂ ⟨⟨h1.1, le_rfl⟩, h1.2, le_rfl⟩), h _ _ ((hin b hb).2 b.r₁ b.c₁ ⟨⟨le_rfl, h1.1⟩, le_rfl, h1.2⟩)]; rfl
  | @step k D D' _ h ih =>
    obtain ⟨A, hA, e, he', he⟩ := h.cases
    have h2 := partial_two hA hL
    have key : (L.map (leap D')).sum ≤ (L.map (leap D)).sum + L.countP (fun b => decide (Part A b)) := by
      clear h2 ih hL
      induction L with
      | nil => simp
      | cons b L ih =>
        have ih := ih fun b hb => hin b (List.mem_cons_of_mem _ hb)
        have hb := (hin b List.mem_cons_self)
        have f1 : b.Has b.r₂ b.c₂ := ⟨⟨hb.1.1, le_rfl⟩, hb.1.2, le_rfl⟩
        have f2 : b.Has b.r₁ b.c₁ := ⟨⟨le_rfl, hb.1.1⟩, le_rfl, hb.1.2⟩
        have a1 := he _ _ (hb.2 _ _ f1)
        have a2 := he _ _ (hb.2 _ _ f2)
        have : leap D' b ≤ leap D b + if Part A b then 1 else 0 := by
          unfold leap
          split_ifs with hp
          · by_cases c1 : A b.r₂ b.c₂ <;> by_cases c2 : A b.r₁ b.c₁
            all_goals first | rw [a1.1 c1] | rw [a1.2 c1]
            all_goals first | rw [a2.1 c2] | rw [a2.2 c2]
            all_goals omega
          · rcases full_or_empty hp with hf | hf
            · rw [a1.1 (hf _ _ f1), a2.1 (hf _ _ f2)]; omega
            · rw [a1.2 (hf _ _ f1), a2.2 (hf _ _ f2)]; omega
        simp only [List.map_cons, List.sum_cons, List.countP_cons, decide_eq_true_eq]
        omega
    omega

/-- The unit steps of the line `i`, `j₀ … j₁`. -/
def units (q : ℤ × ℤ × ℤ) : List Box := (List.range (q.2.2 - q.2.1).toNat).map fun n : ℕ => ⟨q.1, q.1, q.2.1 + n, q.2.1 + n + 1⟩

theorem vary_range (g : ℤ → ℤ) (l : ℤ) : ∀ n : ℕ, ((List.range n).map fun m : ℕ => (g (l + m + 1) - g (l + m)).natAbs).sum = vary g l (l + n)
  | 0 => by simp [vary]
  | n + 1 => by
    have e : vary g (l + n) (l + n + 1) = (g (l + n + 1) - g (l + n)).natAbs := by
      have : Finset.Ico (l + n) (l + n + 1) = {l + (n : ℤ)} := by ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      unfold vary; rw [this, Finset.sum_singleton]
    rw [List.range_succ, List.map_append, List.sum_append, vary_range g l n, List.map_singleton, List.sum_singleton, ← e, vary_add (by omega) (by omega)]
    push_cast; rw [add_assoc]

theorem units_sum (D : Mat) (q : ℤ × ℤ × ℤ) (hq : q.2.1 ≤ q.2.2) : ((units q).map (leap D)).sum = vary (D q.1) q.2.1 q.2.2 := by
  have := vary_range (D q.1) q.2.1 (q.2.2 - q.2.1).toNat
  rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this
  rw [← this, units, List.map_map]; rfl

theorem mem_units {q : ℤ × ℤ × ℤ} {b : Box} (h : b ∈ units q) : (b.r₁ = q.1 ∧ b.r₂ = q.1) ∧ (q.2.1 ≤ b.c₁ ∧ b.c₂ = b.c₁ + 1) ∧ b.c₂ ≤ q.2.2 := by
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
  rw [List.mem_range] at hn
  dsimp only; omega

/-- **The internal variation on ordered lines**: names fixed, exits varying. -/
theorem rows_vary {S : Shape} {k : ℕ} {D : Mat} (h : Masks S k D) {L : List (ℤ × ℤ × ℤ)} (hL : L.Pairwise fun p q => p.1 ≤ q.1 ∧ p.2.2 ≤ q.2.1) (hle : ∀ q ∈ L, q.2.1 ≤ q.2.2) (hin : ∀ q ∈ L, ∀ j, q.2.1 ≤ j → j ≤ q.2.2 → S.Feas q.1 j) :
    (L.map fun q => vary (D q.1) q.2.1 q.2.2).sum ≤ 2 * k := by
  have e : (L.map fun q => vary (D q.1) q.2.1 q.2.2).sum = ((L.flatMap units).map (leap D)).sum := by
    clear hL hin
    induction L with
    | nil => rfl
    | cons q L ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, units_sum D q (hle q List.mem_cons_self), ih fun q hq => hle q (List.mem_cons_of_mem _ hq)]
  rw [e]
  refine leaps_le h ?_ fun b hb => ?_
  · refine List.pairwise_flatMap.2 ⟨fun q _ => ?_, hL.imp fun {p q} hpq b hb b' hb' => ?_⟩
    · refine List.pairwise_map.2 (List.pairwise_lt_range.imp fun {n m} hnm => ⟨le_rfl, ?_⟩)
      dsimp only; omega
    · have h1 := mem_units hb
      have h2 := mem_units hb'
      omega
  · obtain ⟨q, hq, hb⟩ := List.mem_flatMap.1 hb
    have h1 := mem_units hb
    refine ⟨by omega, fun p j hpj => ?_⟩
    unfold Box.Has at hpj
    obtain rfl : p = q.1 := by omega
    exact hin q hq j (by omega) (by omega)

end RangeLIS.Curve.Pass
