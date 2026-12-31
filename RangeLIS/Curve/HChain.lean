import RangeLIS.Curve.HMax
import RangeLIS.Curve.HList

/-!
# Letter H, masks 1: "Along any nondecreasing chain of grid points the bits of a mask form a single interval" (H1)

**Paper:** `thm:ordered-maxima`, `sec:ordered-task`.

An ordered list of segments `[lo l, hi l]`, and a bit `B l p` at every point.  If the bits along the chain form one interval, the internal variations of all segments sum to at most two (`chain_two`).
Then: one factor of a product gains on a mask, so the product gains on a mask (`gain_between`), for sites in windows `[s0,s1]` whose two ends do not decrease (all of `X`, ordered windows, and the suffixes `X_i = [l_i, …]` of the text).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

variable {α : Type} {lo hi : ℤ} {f g : ℤ → ℤ}

open Classical in
/-- The bit of a statement, as a number. -/
noncomputable def chi (B : ℤ → Prop) (p : ℤ) : ℤ := if B p then 1 else 0

theorem chi_pos {B : ℤ → Prop} {p : ℤ} (h : B p) : chi B p = 1 := if_pos h
theorem chi_neg {B : ℤ → Prop} {p : ℤ} (h : ¬ B p) : chi B p = 0 := if_neg h

/-! ### Variation -/

theorem vary_congr (e : ∀ p, lo ≤ p → p ≤ hi → f p = g p) : vary f lo hi = vary g lo hi :=
  Finset.sum_congr rfl fun p hp => by rw [Finset.mem_Ico] at hp; rw [e p (by omega) (by omega), e (p + 1) (by omega) (by omega)]

theorem vary_flat {c : ℤ} (e : ∀ p, lo ≤ p → p ≤ hi → f p = c) : vary f lo hi = 0 := by
  rw [vary_congr (g := fun _ => c) e]; exact Finset.sum_eq_zero fun p _ => by simp

theorem vary_neg : vary (fun p => -f p) lo hi = vary f lo hi := Finset.sum_congr rfl fun p _ => by dsimp only; omega

theorem vary_add : vary (fun p => f p + g p) lo hi ≤ vary f lo hi + vary g lo hi := by
  unfold vary; rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun p _ => by dsimp only; omega

theorem osc_le_vary (h : lo ≤ hi) : osc lo hi f ≤ vary f lo hi := osc_le h fun p q h1 h2 h3 h4 => by
  rcases le_total p q with k | k
  · have := abs_le_vary (f := f) h1 k h4; omega
  · have := abs_le_vary (f := f) h3 k h2; omega

theorem flat_of_vary (h : vary f lo hi = 0) {p : ℤ} (h1 : lo ≤ p) (h2 : p ≤ hi) : f p = f lo := by
  have := abs_le_vary (f := f) le_rfl h1 h2; omega

variable {B : ℤ → Prop}

theorem chi_down (H : ∀ p q, lo ≤ p → p ≤ q → q ≤ hi → B q → B p) : vary (chi B) lo hi ≤ 1 := by
  rcases le_or_gt lo hi with h | h
  · have := vary_down (f := chi B) (y := fun _ => 0) h fun p h1 h2 => by
      unfold chi
      split_ifs with a b
      · simp
      · exact absurd (H p (p + 1) h1 (by omega) (by omega) a) b
      · simp
      · simp
    rw [vary_flat (f := fun _ => (0 : ℤ)) (c := 0) fun _ _ _ => rfl] at this
    unfold chi at this ⊢
    split_ifs at this <;> omega
  · unfold vary; rw [Finset.Ico_eq_empty (by omega)]; simp

theorem chi_up (H : ∀ p q, lo ≤ p → p ≤ q → q ≤ hi → B p → B q) : vary (chi B) lo hi ≤ 1 := by
  rcases le_or_gt lo hi with h | h
  · have := vary_up (f := chi B) (y := fun _ => 0) h fun p h1 h2 => by
      unfold chi
      split_ifs with a b
      · simp
      · exact absurd (H p (p + 1) h1 (by omega) (by omega) a) b
      · simp
      · simp
    rw [vary_flat (f := fun _ => (0 : ℤ)) (c := 0) fun _ _ _ => rfl] at this
    unfold chi at this ⊢
    split_ifs at this <;> omega
  · unfold vary; rw [Finset.Ico_eq_empty (by omega)]; simp

theorem chi_two (H : ∀ p q r, lo ≤ p → p ≤ q → q ≤ r → r ≤ hi → B p → B r → B q) : vary (chi B) lo hi ≤ 2 := by
  by_cases k : ∃ m, lo ≤ m ∧ m ≤ hi ∧ B m
  · obtain ⟨m, m1, m2, m3⟩ := k
    rw [vary_split m1 m2]
    have a := chi_up (lo := lo) (hi := m) (B := B) fun p q h1 h2 h3 h4 => H p q m h1 h2 h3 m2 h4 m3
    have b := chi_down (lo := m) (hi := hi) (B := B) fun p q h1 h2 h3 h4 => H m p q m1 h1 h2 h3 m3 h4
    omega
  · rw [vary_flat (c := 0) fun p h1 h2 => chi_neg fun b => k ⟨p, h1, h2, b⟩]; omega

/-! ### One interval of bits along a chain -/

variable {a b : α → ℤ} {B : α → ℤ → Prop}

theorem chain_one : ∀ {l : List α}, (∀ x ∈ l, ∀ p q, a x ≤ p → p ≤ q → q ≤ b x → B x q → B x p) → l.Pairwise (fun x y => ∀ q, a y ≤ q → q ≤ b y → B y q → ∀ p, a x ≤ p → p ≤ b x → B x p) →
    sumL l (fun x => vary (chi (B x)) (a x) (b x)) ≤ 1
  | [], _, _ => by rw [sumL_nil]; omega
  | x :: l, h1, h2 => by
    obtain ⟨o1, o2⟩ := List.pairwise_cons.1 h2
    have ih := chain_one (fun y hy => h1 y (List.mem_cons_of_mem _ hy)) o2
    rw [sumL_cons]
    by_cases k : ∃ y ∈ l, ∃ q, a y ≤ q ∧ q ≤ b y ∧ B y q
    · obtain ⟨y, y1, q, q1, q2, q3⟩ := k
      rw [vary_flat (f := chi (B x)) (c := 1) fun p p1 p2 => chi_pos (o1 y y1 q q1 q2 q3 p p1 p2)]
      omega
    · have z : sumL l (fun x => vary (chi (B x)) (a x) (b x)) = 0 := by
        rw [sumL_congr (g := fun _ => 0) fun y hy => vary_flat (c := 0) fun p p1 p2 => chi_neg fun hb => k ⟨y, hy, p, p1, p2, hb⟩, sumL_const, Nat.mul_zero]
      have := chi_down (h1 x List.mem_cons_self)
      omega

/-- **"The variation of a … mask along this entire chain is at most 2"**: over all segments of an ordered list. -/
theorem chain_two {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R → (∀ x ∈ l, ∀ p q r, a x ≤ p → p ≤ q → q ≤ r → r ≤ b x → B x p → B x r → B x q) →
    (∀ x ∈ l, ∀ y ∈ l, R x y → ∀ p r, a x ≤ p → p ≤ b x → a y ≤ r → r ≤ b y → B x p → B y r → (∀ q, p ≤ q → q ≤ b x → B x q) ∧ ∀ q, a y ≤ q → q ≤ r → B y q) →
    (∀ x ∈ l, ∀ z ∈ l, ∀ y ∈ l, R x z → R z y → ∀ p r, a x ≤ p → p ≤ b x → a y ≤ r → r ≤ b y → B x p → B y r → ∀ q, a z ≤ q → q ≤ b z → B z q) →
    sumL l (fun x => vary (chi (B x)) (a x) (b x)) ≤ 2
  | [], _, _, _, _ => by rw [sumL_nil]; omega
  | x :: l, o, h1, h2, h3 => by
    obtain ⟨o1, o2⟩ := List.pairwise_cons.1 o
    have me : ∀ {y}, y ∈ l → y ∈ x :: l := fun hy => List.mem_cons_of_mem _ hy
    have mx : x ∈ x :: l := List.mem_cons_self
    have ih := chain_two o2 (fun y hy => h1 y (me hy)) (fun y hy z hz => h2 y (me hy) z (me hz)) fun y hy z hz w hw => h3 y (me hy) z (me hz) w (me hw)
    rw [sumL_cons]
    by_cases k : ∃ p, a x ≤ p ∧ p ≤ b x ∧ B x p
    · obtain ⟨p, p1, p2, p3⟩ := k
      by_cases k' : ∃ y ∈ l, ∃ q, a y ≤ q ∧ q ≤ b y ∧ B y q
      · obtain ⟨y, y1, q, q1, q2, q3⟩ := k'
        have c1 := chi_up (lo := a x) (hi := b x) (B := B x) fun p' q' u1 u2 u3 u4 => (h2 x mx y (me y1) (o1 y y1) p' q u1 (by omega) q1 q2 u4 q3).1 q' u2 u3
        have c2 : sumL l (fun x => vary (chi (B x)) (a x) (b x)) ≤ 1 := chain_one (fun z hz p' q' u1 u2 u3 u4 => (h2 x mx z (me hz) (o1 z hz) p q' p1 p2 (by omega) u3 p3 u4).2 p' u1 u2)
          (List.Pairwise.imp_of_mem (fun {z w} hz hw r q' u1 u2 u3 p' v1 v2 => h3 x mx z (me hz) w (me hw) (o1 z hz) r p q' p1 p2 u1 u2 p3 u3 p' v1 v2) o2)
        omega
      · have z : sumL l (fun x => vary (chi (B x)) (a x) (b x)) = 0 := by
          rw [sumL_congr (g := fun _ => 0) fun y hy => vary_flat (c := 0) fun p p1 p2 => chi_neg fun hb => k' ⟨y, hy, p, p1, p2, hb⟩, sumL_const, Nat.mul_zero]
        have := chi_two (h1 x mx)
        omega
    · rw [vary_flat (f := chi (B x)) (c := 0) fun p p1 p2 => chi_neg fun hb => k ⟨p, p1, p2, hb⟩]
      omega

/-! ### A product gains on a mask -/

/-- One segment of a list: the argument `i`, the window `[s0, s1]` of the sites, the pivots `[lo, hi]`. -/
structure Seg where
  (i s0 s1 lo hi : ℤ)

/-- The order of a list of segments; the windows do not go down, and may be equal. -/
def Seg.Le (q q' : Seg) : Prop := q.i ≤ q'.i ∧ (q.s0 ≤ q'.s0 ∧ q.s1 ≤ q'.s1) ∧ q.hi ≤ q'.lo

/-- `h'` is `h` with one more on a set `Δ` of triples (argument, site, pivot), and `h'` has the order of a product. `P`: the triples that exist. -/
structure Gain (P : ℤ → ℤ → ℤ → Prop) (h h' : ℤ → ℤ → ℤ → ℤ) (Δ : ℤ → ℤ → ℤ → Prop) : Prop where
  gain : ∀ i x p, P i x p → Δ i x p → h' i x p = h i x p + 1
  same : ∀ i x p, P i x p → ¬ Δ i x p → h' i x p = h i x p
  box : ∀ i x p i' x' p' i'' x'' p'', P i x p → P i' x' p' → P i'' x'' p'' → Δ i x p → Δ i' x' p' → i ≤ i'' → i'' ≤ i' → x ≤ x'' → x'' ≤ x' → p ≤ p'' → p'' ≤ p' → Δ i'' x'' p''
  rise : ∀ i i' x x' p p', P i x p → P i x' p → P i' x p' → P i' x' p' → i ≤ i' → x ≤ x' → p ≤ p' → h' i x' p + h' i' x p' ≤ h' i x p + h' i' x' p'

section gain

variable {P : ℤ → ℤ → ℤ → Prop} {h h' : ℤ → ℤ → ℤ → ℤ} {Δ : ℤ → ℤ → ℤ → Prop} (H : Gain P h h' Δ)
include H

/-- The value goes up by zero or one. -/
theorem Gain.unit {i s0 s1 p : ℤ} (s : s0 ≤ s1) (hp : ∀ x, s0 ≤ x → x ≤ s1 → P i x p) :
    mx s0 s1 (fun x => h i x p) ≤ mx s0 s1 (fun x => h' i x p) ∧ mx s0 s1 (fun x => h' i x p) ≤ mx s0 s1 (fun x => h i x p) + 1 := by
  have e : ∀ x, s0 ≤ x → x ≤ s1 → h i x p ≤ h' i x p ∧ h' i x p ≤ h i x p + 1 := fun x x1 x2 => by
    by_cases d : Δ i x p
    · have := H.gain i x p (hp x x1 x2) d; omega
    · have := H.same i x p (hp x x1 x2) d; omega
  exact ⟨mx_le s fun x x1 x2 => (e x x1 x2).1.trans (le_mx (f := fun x => h' i x p) x1 x2), mx_le s fun x x1 x2 => (e x x1 x2).2.trans (by have := le_mx (f := fun x => h i x p) x1 x2; omega)⟩

/-- "At a gaining pair **every** higher-state optimizer uses the mask", and conversely. -/
theorem Gain.iff {i s0 s1 p : ℤ} (s : s0 ≤ s1) (hp : ∀ x, s0 ≤ x → x ≤ s1 → P i x p) :
    mx s0 s1 (fun x => h' i x p) = mx s0 s1 (fun x => h i x p) + 1 ↔ ∀ x, Best s0 s1 (fun x => h' i x p) x → Δ i x p := by
  constructor
  · intro e x hx
    by_contra d
    have a := H.same i x p (hp x hx.1.1 hx.1.2) d
    have b := hx.eq
    have c := le_mx (f := fun x => h i x p) hx.1.1 hx.1.2
    try dsimp only at b c
    omega
  · intro k
    refine le_antisymm (H.unit s hp).2 ?_
    have : mx s0 s1 (fun x => h i x p) ≤ mx s0 s1 (fun x => h' i x p) - 1 := mx_le s fun x x1 x2 => by
      have a := le_mx (f := fun x => h' i x p) x1 x2
      try dsimp only at a
      by_cases b : h' i x p = mx s0 s1 fun x => h' i x p
      · have := H.gain i x p (hp x x1 x2) (k x (best_iff.2 ⟨⟨x1, x2⟩, b⟩)); omega
      · by_cases d : Δ i x p
        · have := H.gain i x p (hp x x1 x2) d; omega
        · have := H.same i x p (hp x x1 x2) d; omega
    omega

/-- **"Thus the product gains on the entire box."** -/
theorem Gain.between {i s0 s1 p i' s0' s1' p' i'' s0'' s1'' p'' : ℤ} (s : s0 ≤ s1) (s' : s0' ≤ s1') (s'' : s0'' ≤ s1'')
    (hp : ∀ x, s0 ≤ x → x ≤ s1 → P i x p) (hp' : ∀ x, s0' ≤ x → x ≤ s1' → P i' x p') (hp'' : ∀ x, s0'' ≤ x → x ≤ s1'' → P i'' x p'')
    (i1 : i ≤ i'') (i2 : i'' ≤ i') (a1 : s0 ≤ s0'') (a2 : s0'' ≤ s0') (b1 : s1 ≤ s1'') (b2 : s1'' ≤ s1') (p1 : p ≤ p'') (p2 : p'' ≤ p')
    (g : mx s0 s1 (fun x => h' i x p) = mx s0 s1 (fun x => h i x p) + 1) (g' : mx s0' s1' (fun x => h' i' x p') = mx s0' s1' (fun x => h i' x p') + 1) :
    mx s0'' s1'' (fun x => h' i'' x p'') = mx s0'' s1'' (fun x => h i'' x p'') + 1 := by
  refine (H.iff s'' hp'').2 fun y hy => ?_
  have y1 := hy.1.1
  have y2 := hy.1.2
  -- a winner to the left of `y` at the earlier argument, one to the right at the later
  have L : ∃ x, x ≤ y ∧ Best s0 s1 (fun x => h' i x p) x := by
    obtain ⟨x, hx⟩ := exists_first s fun x => h' i x p
    by_cases k : x ≤ y
    · exact ⟨x, k, hx.1⟩
    · have x1 := hx.1.1.1
      have x2 := hx.1.1.2
      have r := H.rise i i'' y x p p'' (hp y (by omega) (by omega)) (hp x x1 x2) (hp'' y y1 y2) (hp'' x (by omega) (by omega)) i1 (by omega) p1
      have q := hy.2 x (by omega) (by omega)
      try dsimp only at q
      refine ⟨y, le_rfl, ⟨by omega, by omega⟩, fun z z1 z2 => ?_⟩
      have := hx.1.2 z z1 z2
      try dsimp only at this ⊢
      omega
  have R : ∃ x, y ≤ x ∧ Best s0' s1' (fun x => h' i' x p') x := by
    obtain ⟨x, hx⟩ := exists_first s' fun x => h' i' x p'
    by_cases k : y ≤ x
    · exact ⟨x, k, hx.1⟩
    · have x1 := hx.1.1.1
      have x2 := hx.1.1.2
      have r := H.rise i'' i' x y p'' p' (hp'' x (by omega) (by omega)) (hp'' y y1 y2) (hp' x x1 x2) (hp' y (by omega) (by omega)) i2 (by omega) p2
      have q := hy.2 x (by omega) (by omega)
      try dsimp only at q
      refine ⟨y, le_rfl, ⟨by omega, by omega⟩, fun z z1 z2 => ?_⟩
      have := hx.1.2 z z1 z2
      try dsimp only at this ⊢
      omega
  obtain ⟨x, x1, x2⟩ := L
  obtain ⟨x', x3, x4⟩ := R
  exact H.box i x p i' x' p' i'' y p'' (hp x x2.1.1 x2.1.2) (hp' x' x4.1.1 x4.1.2) (hp'' y y1 y2) ((H.iff s hp).1 g x x2) ((H.iff s' hp').1 g' x' x4) i1 i2 x1 x3 p1 p2

/-- **One factor gains on a mask**: along an ordered list the change of the product has internal variation at most two in all. -/
theorem Gain.sum {l : List Seg} (o : l.Pairwise Seg.Le) (ok : ∀ q ∈ l, q.s0 ≤ q.s1 ∧ q.lo ≤ q.hi ∧ ∀ x p, q.s0 ≤ x → x ≤ q.s1 → q.lo ≤ p → p ≤ q.hi → P q.i x p) :
    sumL l (fun q => vary (fun p => mx q.s0 q.s1 (fun x => h' q.i x p) - mx q.s0 q.s1 fun x => h q.i x p) q.lo q.hi) ≤ 2 := by
  set B : Seg → ℤ → Prop := fun q p => mx q.s0 q.s1 (fun x => h' q.i x p) = mx q.s0 q.s1 (fun x => h q.i x p) + 1 with hB
  have e : ∀ q ∈ l, vary (fun p => mx q.s0 q.s1 (fun x => h' q.i x p) - mx q.s0 q.s1 fun x => h q.i x p) q.lo q.hi = vary (chi (B q)) q.lo q.hi := fun q hq => by
    obtain ⟨o1, -, o3⟩ := ok q hq
    refine vary_congr fun p p1 p2 => ?_
    have u := H.unit o1 fun x x1 x2 => o3 x p x1 x2 p1 p2
    unfold chi
    split_ifs with k
    · have k : mx q.s0 q.s1 (fun x => h' q.i x p) = mx q.s0 q.s1 (fun x => h q.i x p) + 1 := k
      omega
    · have k : ¬ mx q.s0 q.s1 (fun x => h' q.i x p) = mx q.s0 q.s1 (fun x => h q.i x p) + 1 := k
      omega
  rw [sumL_congr e]
  have w : ∀ q ∈ l, ∀ p, q.lo ≤ p → p ≤ q.hi → ∀ x, q.s0 ≤ x → x ≤ q.s1 → P q.i x p := fun q hq p p1 p2 x x1 x2 => (ok q hq).2.2 x p x1 x2 p1 p2
  refine chain_two o (fun q hq p p'' p' h1 h2 h3 h4 g g' => ?_) (fun q hq q' hq' r p p' h1 h2 h3 h4 g g' => ⟨fun p'' k1 k2 => ?_, fun p'' k1 k2 => ?_⟩) fun q hq z hz q' hq' r r' p p' h1 h2 h3 h4 g g' p'' k1 k2 => ?_
  · have s := (ok q hq).1
    exact H.between s s s (w q hq p h1 (by omega)) (w q hq p' (by omega) h4) (w q hq p'' (by omega) (by omega)) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl h2 h3 g g'
  · obtain ⟨r1, ⟨r2, r3⟩, r4⟩ := r
    exact H.between (ok q hq).1 (ok q' hq').1 (ok q hq).1 (w q hq p h1 h2) (w q' hq' p' h3 h4) (w q hq p'' (by omega) k2) le_rfl r1 le_rfl r2 le_rfl r3 k1 (by omega) g g'
  · obtain ⟨r1, ⟨r2, r3⟩, r4⟩ := r
    exact H.between (ok q hq).1 (ok q' hq').1 (ok q' hq').1 (w q hq p h1 h2) (w q' hq' p' h3 h4) (w q' hq' p'' k1 (by omega)) r1 le_rfl r2 le_rfl r3 le_rfl (by omega) k2 g g'
  · obtain ⟨r1, ⟨r2, r3⟩, r4⟩ := r
    obtain ⟨v1, ⟨v2, v3⟩, v4⟩ := r'
    exact H.between (ok q hq).1 (ok q' hq').1 (ok z hz).1 (w q hq p h1 h2) (w q' hq' p' h3 h4) (w z hz p'' k1 k2) r1 v1 r2 v2 r3 v3 (by omega) (by omega) g g'

end gain

end RangeLIS.Curve.High
