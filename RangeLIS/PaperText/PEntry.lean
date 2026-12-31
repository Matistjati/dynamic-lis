import RangeLIS.PaperText.PTrees

/-!
# One entry of the log

* `step_big`: "The sign is common on each, `+1` for an insertion and `-1` for a deletion."
* `rectsT_does`: the products `{i} × [u,v)` of the program; `band_has`, `jump_has`: what they contain.
* `box_f`, `box_b`: "For one event the feasible pairs where a leg changes form a patch by paper 2, Event mask. In particular, for fixed `x` the changed `F` pivots are one interval."
* **`entryT_does`**: "Save the resulting step function. This costs `O~(1+k)` and supports a lookup in `O~(1)`."
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.Pick

open RangeLIS.Steps RangeLIS.BelowHalf.Ord RangeLIS.BelowHalf.Store
open RangeLIS.PaperText.E (OnePer Anti ch len ch_erase ch_box ch_gain SLt)
open DynLIS.CubeOuter (Price lg Band Jump)
open DynLIS.CubeBlock (Fit)
open WaveLIS (NW)

variable {q : PickBox} {a b : ℤ} {k H κ : ℕ} {p : ℤ → E.Pt} {P P' : Finset E.Pt} {ys : Array ℤ}

/-- **An event has one sign**, and `Q` is the state with the point. -/
theorem step_big (h : PickStep P P') (h1 : OnePer P) (h2 : OnePer P') : ∃ (Q : Finset E.Pt) (c : E.Pt) (e : ℤ), OnePer Q ∧ ∀ u v,
    ((ch P u v ≠ ch P' u v) ↔ ch (Q.erase c) u v < ch Q u v) ∧ (ch P' u v : ℤ) = ch P u v + e * if ch P u v ≠ ch P' u v then 1 else 0 := by
  obtain ⟨c, ⟨hc, rfl⟩ | ⟨hc, rfl⟩⟩ := h
  · refine ⟨_, c, 1, h2, fun u v => ?_⟩
    have := ch_erase h2 c u v
    rw [Finset.erase_insert hc] at this ⊢
    refine ⟨by omega, ?_⟩
    split_ifs with g
    · have := this.1.lt_of_ne g; omega
    · have := not_not.1 g; omega
  · refine ⟨P, c, -1, h1, fun u v => ?_⟩
    have := ch_erase h1 c u v
    refine ⟨by omega, ?_⟩
    split_ifs with g
    · have := this.1.lt_of_ne' g; omega
    · have := not_not.1 g; omega

/-! ### The products -/

theorem band_has {i y w x : ℤ} {o : Option Band} : (bandRect q i y o).Has w x ↔ w = i ∧ (q.x1 ≤ x ∧ x ≤ q.x2 ∧ x ≤ y) ∧ ∃ B ∈ o, B.Row x := by
  rcases o with _ | ⟨c0, c1, r0, r1⟩
  · simp only [bandRect, Rect.Has, Option.not_mem_none, false_and, exists_false, and_false, iff_false]; omega
  · simp only [bandRect, Rect.Has, Option.mem_def, Option.some.injEq, exists_eq_left', Band.Row]
    rcases r0 with _ | r0
    · simp only [Option.getD_none, reduceCtorEq, false_imp_iff, implies_true, true_and]; omega
    · simp only [Option.getD_some, Option.some.injEq, forall_eq']; omega

theorem jump_has {i y w z : ℤ} {o : Option Jump} : (jumpRect q i y o).Has w z ↔ w = i ∧ (q.z1 ≤ z ∧ z ≤ q.z2 ∧ y ≤ z) ∧ ∃ I ∈ o, I.At z := by
  rcases o with _ | ⟨f, st⟩
  · simp only [jumpRect, Rect.Has, Option.not_mem_none, false_and, exists_false, and_false, iff_false]; omega
  · simp only [jumpRect, Rect.Has, Option.mem_def, Option.some.injEq, exists_eq_left', Jump.At]
    rcases st with _ | st
    · simp only [Option.getD_none, reduceCtorEq, false_imp_iff, implies_true, and_true]; omega
    · simp only [Option.getD_some, Option.some.injEq, forall_eq']; omega

/-- The two lists of products, for the pivots from `i` on. -/
theorem rectsT_does (hy : Heights k p ys) : ∀ (rep : PickReport) (i : ℕ), i ≤ k → let r := rectsT q ys i rep
    (r.val.1.length ≤ k - i ∧ r.val.2.length ≤ k - i ∧ r.cost ≤ k - i + 1) ∧
      (∀ R, R ∈ r.val.1 ↔ ∃ j : ℕ, i ≤ j ∧ j < k ∧ ∃ o, rep[j - i]? = some o ∧ R = bandRect q j (hgt p j) o.1) ∧
      ∀ R, R ∈ r.val.2 ↔ ∃ j : ℕ, i ≤ j ∧ j < k ∧ ∃ o, rep[j - i]? = some o ∧ R = jumpRect q j (hgt p j) o.2 := by
  intro rep
  induction rep with
  | nil => intro i _; simp [rectsT]
  | cons o os ih =>
    intro i hi
    simp only [rectsT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, hy.size]
    split_ifs with h
    · obtain ⟨⟨a1, a2, a3⟩, b1, b2⟩ := ih (i + 1) h
      have shift : ∀ {f : ℕ → Option Band × Option Jump → Rect} {l : List Rect} (_ : ∀ R, R ∈ l ↔ ∃ j : ℕ, i + 1 ≤ j ∧ j < k ∧ ∃ o, os[j - (i + 1)]? = some o ∧ R = f j o) (R : Rect),
          R ∈ f i o :: l ↔ ∃ j : ℕ, i ≤ j ∧ j < k ∧ ∃ o', (o :: os)[j - i]? = some o' ∧ R = f j o' := by
        intro f l hl R
        rw [List.mem_cons, hl]
        constructor
        · rintro (rfl | ⟨j, j1, j2, o', j3, j4⟩)
          · exact ⟨i, le_rfl, h, o, by simp, rfl⟩
          · refine ⟨j, by omega, j2, o', ?_, j4⟩
            rw [show j - i = (j - (i + 1)) + 1 by omega, List.getElem?_cons_succ]; exact j3
        · rintro ⟨j, j1, j2, o', j3, j4⟩
          rcases j1.eq_or_lt with rfl | j1
          · left; simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at j3; rw [j4, j3]
          · right
            rw [show j - i = (j - (i + 1)) + 1 by omega, List.getElem?_cons_succ] at j3
            exact ⟨j, j1, j2, o', j3, j4⟩
      rw [hy.get i h]
      refine ⟨⟨by rw [List.length_cons]; omega, by rw [List.length_cons]; omega, by omega⟩, ?_, ?_⟩
      · exact shift (f := fun j o => bandRect q j (hgt p j) o.1) b1
      · exact shift (f := fun j o => jumpRect q j (hgt p j) o.2) b2
    · refine ⟨⟨Nat.zero_le _, Nat.zero_le _, by omega⟩, fun R => ?_, fun R => ?_⟩ <;>
        exact ⟨fun h' => absurd h' List.not_mem_nil, fun ⟨j, j1, j2, _⟩ => by omega⟩

/-! ### The changes form a patch -/

/-- where the first leg changes -/
def ChF (q : PickBox) (a : ℤ) (k : ℕ) (p : ℤ → E.Pt) (P P' : Finset E.Pt) (i x : ℤ) : Prop :=
  (0 ≤ i ∧ i < k) ∧ (q.x1 ≤ x ∧ x ≤ q.x2 ∧ x ≤ hgt p i) ∧ ch P (a, x) (p (i + 1)) ≠ ch P' (a, x) (p (i + 1))

/-- where the second leg changes -/
def ChB (q : PickBox) (b : ℤ) (k : ℕ) (p : ℤ → E.Pt) (P P' : Finset E.Pt) (i z : ℤ) : Prop :=
  (0 ≤ i ∧ i < k) ∧ (q.z1 ≤ z ∧ z ≤ q.z2 ∧ hgt p i ≤ z) ∧ ch P (p (i + 1)) (b, z) ≠ ch P' (p (i + 1)) (b, z)

theorem box_f (hq : PickLayer q a b k p) (h : PickStep P P') (h1 : OnePer P) (h2 : OnePer P') : Box (ChF q a k p P P') := by
  obtain ⟨Q, c, e, hQ, key⟩ := step_big h h1 h2
  rintro i x i' x' j y ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ c1 c2 c3 c4
  have g := ch_box hQ ((key _ _).1.1 a3) ((key _ _).1.1 b3) (p := (a, y)) (q := p (j + 1)) ⟨le_rfl, c3⟩ ⟨le_rfl, c4⟩
    ⟨west hq a1.1 c1 (by omega), hgt_le hq a1.1 c1 (by omega)⟩ ⟨west hq (by omega) c2 b1.2, hgt_le hq (by omega) c2 b1.2⟩
  have s := ch_gain hQ g
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega, (s.1.2.trans_le s.2.2).le⟩, (key _ _).1.2 g⟩

theorem box_b (hq : PickLayer q a b k p) (h : PickStep P P') (h1 : OnePer P) (h2 : OnePer P') : Box (ChB q b k p P P') := by
  obtain ⟨Q, c, e, hQ, key⟩ := step_big h h1 h2
  rintro i x i' x' j y ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ c1 c2 c3 c4
  have g := ch_box hQ ((key _ _).1.1 a3) ((key _ _).1.1 b3) (p := p (j + 1)) (q := (b, y))
    ⟨west hq a1.1 c1 (by omega), hgt_le hq a1.1 c1 (by omega)⟩ ⟨west hq (by omega) c2 b1.2, hgt_le hq (by omega) c2 b1.2⟩ ⟨le_rfl, c3⟩ ⟨le_rfl, c4⟩
  have s := ch_gain hQ g
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega, (s.1.2.trans_le s.2.2).le⟩, (key _ _).1.2 g⟩

/-! ### The entry -/

/-- **What an entry of the log answers**: at `x` the interval of the pivots whose first leg changes, at `z` the one of those whose second leg changes. -/
structure Entry (q : PickBox) (a b : ℤ) (k : ℕ) (p : ℤ → E.Pt) (P P' : Finset E.Pt) (U : ℕ) (e : Dir × Dir) : Prop where
  f : ∀ x, q.x1 ≤ x → x ≤ q.x2 → (0 ≤ (e.1.ends x).val.1 ∧ (e.1.ends x).val.1 ≤ (e.1.ends x).val.2 ∧ (e.1.ends x).val.2 ≤ k) ∧ (∀ i, ChF q a k p P P' i x ↔ (e.1.ends x).val.1 ≤ i ∧ i < (e.1.ends x).val.2) ∧ (e.1.ends x).cost ≤ U
  b : ∀ z, q.z1 ≤ z → z ≤ q.z2 → (0 ≤ (e.2.ends z).val.1 ∧ (e.2.ends z).val.1 ≤ (e.2.ends z).val.2 ∧ (e.2.ends z).val.2 ≤ k) ∧ (∀ i, ChB q b k p P P' i z ↔ (e.2.ends z).val.1 ≤ i ∧ i < (e.2.ends z).val.2) ∧ (e.2.ends z).cost ≤ U

/-- the columns of a mask -/
theorem cols_does {R : Price} (hR : MaskGood R) {n : ℕ} (hk : 1 ≤ k) (hn : (k : ℤ) - 1 ≤ n) {l u : ℤ} (h1 : -(n : ℤ) ≤ l) (h2 : l ≤ u) (h3 : u ≤ n) {rs : List Rect} {D : ℤ → ℤ → Prop}
    (hin : ∀ r ∈ rs, r.In 0 ((k : ℤ) - 1) l u) (hD : ∀ i x, D i x ↔ ∃ r ∈ rs, r.Has i x) (hb : Box D) : let M := Mask.build n 0 ((k : ℤ) - 1) l u rs
    M.cost ≤ R.unit n 0 * (rs.length + 1) ∧ ∀ x, l ≤ x → x ≤ u → (0 ≤ (M.val.cols.ends x).val.1 ∧ (M.val.cols.ends x).val.1 ≤ (M.val.cols.ends x).val.2 ∧ (M.val.cols.ends x).val.2 ≤ k) ∧
      (∀ i, D i x ↔ (M.val.cols.ends x).val.1 ≤ i ∧ i < (M.val.cols.ends x).val.2) ∧ (M.val.cols.ends x).cost ≤ R.unit n 0 := by
  have e : D = fun i x => ∃ r ∈ rs, r.Has i x := funext fun i => funext fun x => propext (hD i x)
  subst e
  obtain ⟨-, ⟨α, β, d⟩, c⟩ := hR n 0 ((k : ℤ) - 1) l u rs (by omega) (by omega) hn h1 h2 h3 hin hb
  refine ⟨c, fun x x1 x2 => ?_⟩
  obtain ⟨e1, e2⟩ := d.ends x ⟨h1.trans x1, x2.trans h3⟩
  have := d.range x
  rw [e1]
  exact ⟨⟨this.1, d.is_ends.le x, by omega⟩, d.is_ends.mem x, e2⟩

theorem entryT_does {R : Price} (hR : MaskGood R) (hq : PickLayer q a b k p) (hy : Heights k p ys) (hk : 1 ≤ k) (h : PickStep P P') (h1 : OnePer P) (h2 : OnePer P') {rep : PickReport}
    (hc : PickChanged q a b k p rep P P') : let r := entryT q ys rep
    Entry q a b k p P P' (R.unit (2 * q.n) 0) r.val ∧ r.cost ≤ (2 * R.unit (2 * q.n) 0 + 1) * (1 + k) := by
  obtain ⟨⟨a1, a2, a3⟩, b1, b2⟩ := rectsT_does (q := q) hy rep 0 (Nat.zero_le _)
  have hs := size_le hq
  have o := hq.order; have w := hq.keys
  simp only [entryT, val_bind, cost_bind, val_pure, cost_pure, hy.size]
  generalize rectsT q ys 0 rep = r at *
  have at' : ∀ i : ℤ, 0 ≤ i → i < k → ∃ (j : ℕ) (o : _), i = j ∧ j < k ∧ rep[j - 0]? = some o ∧ (∀ x, q.x1 ≤ x → x ≤ hgt p i → (ch P (a, x) (p (i + 1)) ≠ ch P' (a, x) (p (i + 1)) ↔ ∃ B ∈ o.1, B.Row x)) ∧
      ∀ z, hgt p i ≤ z → z ≤ q.z2 → (ch P (p (i + 1)) (b, z) ≠ ch P' (p (i + 1)) (b, z) ↔ ∃ I ∈ o.2, I.At z) := fun i i1 i2 => by
    obtain ⟨o, o1, o2⟩ := hc i.toNat (by omega)
    rw [Int.toNat_of_nonneg i1] at o2
    exact ⟨i.toNat, o, by omega, by omega, o1, o2⟩
  obtain ⟨c1, c2⟩ := cols_does hR (n := 2 * q.n) (l := q.x1) (u := q.x2) (rs := r.val.1) (D := ChF q a k p P P') hk hs (by push_cast; omega) o.1 (by push_cast; omega) (fun R hR => by
    obtain ⟨j, -, j2, o', -, rfl⟩ := (b1 R).1 hR
    rcases o' with ⟨_ | B, _⟩ <;> simp only [bandRect, Rect.In] <;> omega) (fun i x => by
    constructor
    · rintro ⟨d1, d2, d3⟩
      obtain ⟨j, o', rfl, j2, j3, j4, -⟩ := at' i d1.1 d1.2
      exact ⟨_, (b1 _).2 ⟨j, Nat.zero_le _, j2, o', j3, rfl⟩, band_has.2 ⟨rfl, d2, (j4 x d2.1 d2.2.2).1 d3⟩⟩
    · rintro ⟨_, hR, hx⟩
      obtain ⟨j, -, j2, o', j3, rfl⟩ := (b1 _).1 hR
      obtain ⟨rfl, d2, d3⟩ := band_has.1 hx
      obtain ⟨j', o'', e, -, e3, e4, -⟩ := at' j (by omega) (by omega)
      obtain rfl : j = j' := by omega
      rw [j3] at e3; obtain rfl := Option.some.inj e3
      exact ⟨⟨by omega, by omega⟩, d2, (e4 x d2.1 d2.2.2).2 d3⟩) (box_f hq h h1 h2)
  obtain ⟨c3, c4⟩ := cols_does hR (n := 2 * q.n) (l := q.z1) (u := q.z2) (rs := r.val.2) (D := ChB q b k p P P') hk hs (by push_cast; omega) o.2.2 (by push_cast; omega) (fun R hR => by
    obtain ⟨j, -, j2, o', -, rfl⟩ := (b2 R).1 hR
    rcases o' with ⟨_, _ | B⟩ <;> simp only [jumpRect, Rect.In] <;> omega) (fun i x => by
    constructor
    · rintro ⟨d1, d2, d3⟩
      obtain ⟨j, o', rfl, j2, j3, -, j4⟩ := at' i d1.1 d1.2
      exact ⟨_, (b2 _).2 ⟨j, Nat.zero_le _, j2, o', j3, rfl⟩, jump_has.2 ⟨rfl, d2, (j4 x d2.2.2 d2.2.1).1 d3⟩⟩
    · rintro ⟨_, hR, hx⟩
      obtain ⟨j, -, j2, o', j3, rfl⟩ := (b2 _).1 hR
      obtain ⟨rfl, d2, d3⟩ := jump_has.1 hx
      obtain ⟨j', o'', e, -, e3, -, e4⟩ := at' j (by omega) (by omega)
      obtain rfl : j = j' := by omega
      rw [j3] at e3; obtain rfl := Option.some.inj e3
      exact ⟨⟨by omega, by omega⟩, d2, (e4 x d2.2.2 d2.2.1).2 d3⟩) (box_b hq h h1 h2)
  refine ⟨⟨c2, c4⟩, ?_⟩
  have m1 : R.unit (2 * q.n) 0 * (r.val.1.length + 1) ≤ R.unit (2 * q.n) 0 * (1 + k) := Nat.mul_le_mul_left _ (by omega)
  have m2 : R.unit (2 * q.n) 0 * (r.val.2.length + 1) ≤ R.unit (2 * q.n) 0 * (1 + k) := Nat.mul_le_mul_left _ (by omega)
  have m3 : (2 * R.unit (2 * q.n) 0 + 1) * (1 + k) = R.unit (2 * q.n) 0 * (1 + k) + R.unit (2 * q.n) 0 * (1 + k) + (1 + k) := by ring
  rw [m3]; omega

end RangeLIS.PaperText.Below.Pick
