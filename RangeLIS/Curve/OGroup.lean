import RangeLIS.Curve.OSweep
import RangeLIS.Curve.RStripe

/-!
# O3, one group: the sweep over the names

**Paper:** `lem:opening`.

* `climb_spec`: "Find the first output profile by its initial value and its unit rises by bisection."
* `drops_spec`: "Visit each of at most `V` drop names in order, applying one signed prefix change to its predecessor … find the last decremented site at each drop name by bisection of the output difference."  The names between two drops have the same profile, and so the same output and the same version.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Store (Vec Table Table.Is tableGood vecGood)
open RangeLIS.Curve.High (mx le_mx mx_mem mx_le mx_congr)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock (K3.first K3.last)

variable {σ : Type}

/-! ### The rises of a profile -/

theorem steps_mono {G : ℤ → ℤ} {j e : ℤ} (h : ∀ x, j ≤ x → x < e → G x ≤ G (x + 1) ∧ G (x + 1) ≤ G x + 1) {x y : ℤ} (h1 : j ≤ x) (h2 : x ≤ y) (h3 : y ≤ e) : G x ≤ G y := by
  obtain ⟨k, rfl⟩ := Int.le.dest h2
  induction k with
  | zero => simp
  | succ k ih =>
    have := h (x + k) (by omega) (by omega)
    have := ih (by omega) (by omega)
    push_cast
    rw [← add_assoc]; omega

theorem climb_spec {e : ℤ} {g : ℤ → Steps ℤ} {G : ℤ → ℤ} {c n : ℕ} : ∀ (m : ℕ) (j v : ℤ), j ≤ e → e - j ≤ m → e - j ≤ n → (∀ x, j ≤ x → x ≤ e → (g x).val = G x ∧ (g x).cost ≤ c) → (∀ x, j ≤ x → x < e → G x ≤ G (x + 1) ∧ G (x + 1) ≤ G x + 1) → G j = v →
    let R := climbT e g m j v
    (R.val.Pairwise (· < ·) ∧ ∀ y ∈ R.val, j < y ∧ y ≤ e) ∧ (∀ x, j ≤ x → x ≤ e → G x = v + (R.val.countP fun y => decide (y ≤ x) : ℕ)) ∧ R.cost ≤ (R.val.length + 1) * (lg n * (c + 1) + 3) := by
  intro m
  induction m with
  | zero =>
    intro j v h1 h2 _ _ _ hv
    obtain rfl : j = e := by omega
    refine ⟨⟨List.Pairwise.nil, fun y hy => absurd hy List.not_mem_nil⟩, fun x x1 x2 => ?_, by simp [climbT]⟩
    obtain rfl : x = j := by omega
    simp [climbT, hv]
  | succ m ih =>
    intro j v h1 h2 h2' hg hs hv
    set p : ℤ → Steps Bool := fun x => do let u ← g x; return decide (v < u) with hp
    have pv : ∀ x, j ≤ x → x ≤ e → ((p x).val = true ↔ v < G x) := fun x x1 x2 => by simp only [hp, val_bind, val_pure, decide_eq_true_eq, (hg x x1 x2).1]
    have up : DynLIS.CubeBlock.K3.Up (j + 1) e p := fun x y x1 x2 x3 hx => (pv y (by omega) x3).2 (((pv x (by omega) (by omega)).1 hx).trans_le (steps_mono hs (by omega) x2 x3))
    have rg := DynLIS.CubeBlock.K3.first_range p (show j + 1 ≤ e + 1 by omega)
    have it := fun x x1 x2 => DynLIS.CubeBlock.K3.first_iff (i := x) up x1 x2
    have ct := DynLIS.CubeBlock.K3.first_cost_le (N := n) (κ := c) (p := p) (show e - (j + 1) ≤ n by omega) fun x x1 x2 => by simpa only [hp, cost_bind, cost_pure, add_zero] using (hg x (by omega) x2).2
    have e0 : (climbT e g (m + 1) j v).val = (if e < (K3.first (j + 1) e p).val then [] else (K3.first (j + 1) e p).val :: (climbT e g m (K3.first (j + 1) e p).val (v + 1)).val) ∧
        (climbT e g (m + 1) j v).cost = 1 + ((K3.first (j + 1) e p).cost + if e < (K3.first (j + 1) e p).val then 0 else (climbT e g m (K3.first (j + 1) e p).val (v + 1)).cost + 0) := by
      constructor
      · show (if e < (K3.first (j + 1) e p).val then (pure [] : Steps (List ℤ)) else (do let r ← climbT e g m (K3.first (j + 1) e p).val (v + 1); return (K3.first (j + 1) e p).val :: r)).val = _
        split_ifs <;> rfl
      · show 1 + ((K3.first (j + 1) e p).cost + (if e < (K3.first (j + 1) e p).val then (pure [] : Steps (List ℤ)) else (do let r ← climbT e g m (K3.first (j + 1) e p).val (v + 1); return (K3.first (j + 1) e p).val :: r)).cost) = _
        split_ifs <;> rfl
    intro R
    rw [show R.val = _ from e0.1, show R.cost = _ from e0.2]
    set y := (K3.first (j + 1) e p).val with hy
    by_cases hc : e < y
    · rw [ite_eq_left hc, ite_eq_left hc]
      refine ⟨⟨List.Pairwise.nil, fun y hy => absurd hy List.not_mem_nil⟩, fun x x1 x2 => ?_, by simp; omega⟩
      have a := steps_mono hs le_rfl x1 x2
      rcases eq_or_lt_of_le x1 with rfl | x1'
      · simp [hv]
      · have b : ¬ v < G x := fun h => by have := (it x x1' x2).1 ((pv x x1 x2).2 h); omega
        simp; omega
    · rw [ite_eq_right hc, ite_eq_right hc]
      have hye : y ≤ e := not_lt.1 hc
      have a1 : v < G y := (pv y (by omega) hye).1 ((it y rg.1 hye).2 le_rfl)
      have a2 : G (y - 1) ≤ v := by
        rcases eq_or_lt_of_le (show j ≤ y - 1 by omega) with h | h
        · rw [← h, hv]
        · by_contra hh
          have := (it (y - 1) (by omega) (by omega)).1 ((pv (y - 1) h.le (by omega)).2 (not_le.1 hh))
          omega
      have a3 := (hs (y - 1) (by omega) (by omega)).2
      rw [sub_add_cancel] at a3
      obtain ⟨⟨b1, b2⟩, b3, b4⟩ := ih y (v + 1) hye (by omega) (by omega) (fun x x1 x2 => hg x (by omega) x2) (fun x x1 x2 => hs x (by omega) x2) (by omega)
      set R' := climbT e g m y (v + 1)
      refine ⟨⟨List.pairwise_cons.2 ⟨fun z hz => (b2 z hz).1, b1⟩, fun z hz => ?_⟩, fun x x1 x2 => ?_, ?_⟩
      · rcases List.mem_cons.1 hz with rfl | hz
        · omega
        · have := b2 z hz; omega
      · rw [List.countP_cons]
        by_cases hx : y ≤ x
        · rw [b3 x hx x2]; simp [hx]; ring
        · have c1 : R'.val.countP (fun y => decide (y ≤ x)) = 0 := List.countP_eq_zero.2 fun z hz => by have := (b2 z hz).1; simp; omega
          have c2 := steps_mono hs le_rfl x1 x2
          have c3 := steps_mono hs x1 (show x ≤ y - 1 by omega) (by omega)
          rw [c1]; simp [hx]; omega
      · rw [List.length_cons, Nat.add_mul (R'.val.length + 1), one_mul]; omega

/-! ### The drop names -/

/-- `V` has a right version for every name in front of `q`, and the table `T` with the number `m` for the names from `q` on; at most `K` tables. -/
structure Upto (V : Versions σ) (B : Block σ) (I : ℕ → σ → (ℤ → ℤ) → Prop) (a n₁ : ℤ) (F : Mat) (K : ℕ) (m : ℕ) (T : Table σ) (q : ℤ) : Prop where
  ex : ∃ Num Tab, Vec.Is False (fun _ => 0) a n₁ V.num Num ∧ Table.Is 0 K V.tab Tab ∧ (∀ i, a ≤ i → i ≤ n₁ → 0 ≤ Num i ∧ Num i ≤ m) ∧ (∀ i, q ≤ i → i ≤ n₁ → Num i = m) ∧ Tab m = some T ∧
    ∀ i, a ≤ i → i < q → ∃ T', Tab (Num i) = some T' ∧ TIs B I T' (F i)

/-- What is lost at the site `x` up to the name `i`. -/
def lost (L : List (ℤ × ℤ)) (i x : ℤ) : ℤ := (L.countP fun p => decide (p.1 ≤ i ∧ x ≤ p.2) : ℕ)

theorem lost_cons (p : ℤ × ℤ) (L : List (ℤ × ℤ)) (i x : ℤ) : lost (p :: L) i x = lost L i x + if p.1 ≤ i ∧ x ≤ p.2 then 1 else 0 := by
  unfold lost; rw [List.countP_cons]; push_cast; simp

theorem lost_zero {L : List (ℤ × ℤ)} {i x : ℤ} (h : ∀ p ∈ L, i < p.1) : lost L i x = 0 := by
  unfold lost
  rw [List.countP_eq_zero.2 fun p hp => by have := h p hp; simp; omega]; rfl

variable {B : Block σ} {I : ℕ → σ → (ℤ → ℤ) → Prop} {cand : ℕ → ℤ → ℤ → ℤ → Prop} {M F F' : Mat} {a n₁ d e W : ℤ} {κ t n K : ℕ} {r : ℕ → ℕ} {f : Entry} {dr : ℤ → Prop}

/-- The price of a shift or of an output entry, per term. -/
def c₀ (n κ : ℕ) : ℕ := 2 + 2 * τ₀ n + 2 * κ

/-- The price of one drop name, per term. -/
def c₁ (n κ : ℕ) : ℕ := 2 + c₀ n κ + lg n * (2 * c₀ n κ + 1) + vecGood.1.unit n 0 + τ₀ n

/-- What is given for a group, without the sweep lists. -/
structure Setting (B : Block σ) (I : ℕ → σ → (ℤ → ℤ) → Prop) (cand : ℕ → ℤ → ℤ → ℤ → Prop) (M F F' : Mat) (a n₁ d e W : ℤ) (κ t n : ℕ) (r : ℕ → ℕ) (f : Entry) (dr : ℤ → Prop) : Prop where
  good : B.Good I cand M d e κ t r W
  few : B.N ≤ n
  names : a ≤ n₁ ∧ n₁ - a ≤ n
  sites : d ≤ e ∧ e - d ≤ n
  next : ∀ i j, a ≤ i → i ≤ n₁ → d ≤ j → j ≤ e → F' i j = mx d j fun x => F i x + M x j
  out : Shaped a n₁ d e dr F'
  range : ∀ i x y, a ≤ i → i ≤ n₁ → d ≤ x → x ≤ e → d ≤ y → y ≤ e → F i x - F i y ≤ W
  reads : f.Reads (full a n₁ d e) F κ

/-- An output entry at the name `i`, from the table for its profile. -/
theorem Setting.output (s : Setting B I cand M F F' a n₁ d e W κ t n r f dr) {T : Table σ} {i j : ℤ} (hi : a ≤ i ∧ i ≤ n₁) (h : TIs B I T (F i)) (h1 : d ≤ j) (h2 : j ≤ e) :
    (outputT B f T i j).val = F' i j ∧ (outputT B f T i j).cost ≤ (t + 1) * c₀ n κ := by
  obtain ⟨a1, a2⟩ := output_spec s.good s.few h (fun x y => s.range i x y hi.1 hi.2) (f := f) (i := i) (fun x x1 x2 => s.reads i x (feas_full.2 ⟨hi, x1, x2⟩)) h1 h2
  refine ⟨a1.trans (s.next i j hi.1 hi.2 h1 h2).symm, a2.trans ?_⟩
  unfold c₀
  have : t * (1 + τ₀ n + 2 * κ) ≤ t * (2 + 2 * τ₀ n + 2 * κ) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul, one_mul]; omega

theorem Setting.shift (s : Setting B I cand M F F' a n₁ d e W κ t n r f dr) {T : Table σ} {u : ℤ → ℤ} (h : TIs B I T u) {x : ℤ} (h1 : d < x) (h2 : x ≤ e) :
    TIs B I (shiftT B x T).val (fun y => u y + if x ≤ y then 1 else 0) ∧ (shiftT B x T).cost ≤ (t + 1) * c₀ n κ := by
  obtain ⟨a1, a2⟩ := shift_spec s.good s.few h h1 h2
  refine ⟨a1, a2.trans ?_⟩
  unfold c₀
  have : t * (1 + 2 * τ₀ n + κ) ≤ t * (2 + 2 * τ₀ n + 2 * κ) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul, one_mul]; omega

/-- **The drop names in order.** -/
theorem drops_spec (s : Setting B I cand M F F' a n₁ d e W κ t n r f dr) (hK : K ≤ n) : ∀ (L : List (ℤ × ℤ)) (m : ℕ) (T : Table σ) (V : Versions σ) (q : ℤ), a ≤ q → q ≤ n₁ → m + L.length ≤ K →
    Upto V B I a n₁ F K m T q → TIs B I T (F q) → L.Pairwise (fun p p' => p.1 < p'.1) → (∀ p ∈ L, (q < p.1 ∧ p.1 ≤ n₁) ∧ (d ≤ p.2 ∧ p.2 ≤ e) ∧ dr p.1) → (∀ i x, q ≤ i → i ≤ n₁ → d ≤ x → x ≤ e → F i x = F q x - lost L i x) →
    let R := dropsT B f n₁ d e L m T V
    (R.val.1.map Prod.fst = L.map Prod.fst ∧ (∀ p ∈ R.val.1, d ≤ p.2 ∧ p.2 ≤ e) ∧ ∀ i x, q ≤ i → i ≤ n₁ → d ≤ x → x ≤ e → F' i x = F' q x - lost R.val.1 i x) ∧
      (∃ Num Tab, Vec.Is False (fun _ => 0) a n₁ R.val.2.num Num ∧ Table.Is 0 K R.val.2.tab Tab ∧ ∀ i, a ≤ i → i ≤ n₁ → (0 ≤ Num i ∧ Num i ≤ K) ∧ ∃ T', Tab (Num i) = some T' ∧ TIs B I T' (F i)) ∧
      R.cost ≤ L.length * ((t + 1) * c₁ n κ) + 1 := by
  intro L
  -- names with the same profile have the same output
  have same : ∀ i i', a ≤ i → i ≤ n₁ → a ≤ i' → i' ≤ n₁ → (∀ x, d ≤ x → x ≤ e → F i x = F i' x) → ∀ x, d ≤ x → x ≤ e → F' i x = F' i' x := fun i i' h1 h2 h3 h4 h x x1 x2 => by
    rw [s.next i x h1 h2 x1 x2, s.next i' x h3 h4 x1 x2]
    exact mx_congr fun y y1 y2 => by rw [h y y1 (y2.trans x2)]
  induction L with
  | nil =>
    intro m T V q hq hq' hm hV hT _ _ hF
    obtain ⟨Num, Tab, v1, v2, v3, v4, v5, v6⟩ := hV.ex
    have hF' : ∀ i, q ≤ i → i ≤ n₁ → ∀ x, d ≤ x → x ≤ e → F i x = F q x := fun i i1 i2 x x1 x2 => by rw [hF i x i1 i2 x1 x2]; simp [lost]
    refine ⟨⟨rfl, fun p hp => absurd hp List.not_mem_nil, fun i x i1 i2 x1 x2 => ?_⟩, ⟨Num, Tab, v1, v2, fun i i1 i2 => ?_⟩, by simp [dropsT]⟩
    · rw [same i q (hq.trans i1) i2 hq hq' (hF' i i1 i2) x x1 x2]; simp [dropsT, lost]
    · refine ⟨⟨(v3 i i1 i2).1, by have := (v3 i i1 i2).2; simp at hm; omega⟩, ?_⟩
      by_cases hi : i < q
      · exact v6 i i1 hi
      · refine ⟨T, by rw [v4 i (not_lt.1 hi) i2]; exact v5, hT.congr s.good fun x y x1 x2 y1 y2 => ?_⟩
        rw [hF' i (not_lt.1 hi) i2 x x1 x2, hF' i (not_lt.1 hi) i2 y y1 y2]
  | cons p L ih =>
    intro m T V q hq hq' hm hV hT hL hp hF
    obtain ⟨⟨p1, p2⟩, ⟨p3, p4⟩, p5⟩ := hp p List.mem_cons_self
    obtain ⟨l1, l2⟩ := List.pairwise_cons.1 hL
    -- the profiles in front of the drop and at it
    have before : ∀ i, q ≤ i → i < p.1 → ∀ x, d ≤ x → x ≤ e → F i x = F q x := fun i i1 i2 x x1 x2 => by
      rw [hF i x i1 (by omega) x1 x2, lost_zero fun p' hp' => ?_, sub_zero]
      rcases List.mem_cons.1 hp' with rfl | h
      · exact i2
      · exact i2.trans (l1 p' h)
    have at_ : ∀ x, d ≤ x → x ≤ e → F p.1 x = F q x - if x ≤ p.2 then 1 else 0 := fun x x1 x2 => by
      rw [hF p.1 x p1.le p2 x1 x2, lost_cons, lost_zero fun p' hp' => l1 p' hp']; simp
    have after : ∀ i x, p.1 ≤ i → i ≤ n₁ → d ≤ x → x ≤ e → F i x = F p.1 x - lost L i x := fun i x i1 i2 x1 x2 => by
      rw [hF i x (by omega) i2 x1 x2, at_ x x1 x2, lost_cons]; simp only [i1, true_and]; ring
    -- the new table
    set T' : Steps (Table σ) := (if p.2 < e then shiftT B (p.2 + 1) T else pure T : Steps (Table σ)) with eT
    have t1 : TIs B I T'.val (F p.1) ∧ T'.cost ≤ (t + 1) * c₀ n κ := by
      rw [eT]
      split_ifs with hc
      · obtain ⟨a1, a2⟩ := s.shift hT (show d < p.2 + 1 by omega) (by omega)
        refine ⟨a1.congr s.good fun x y x1 x2 y1 y2 => ?_, a2⟩
        rw [at_ x x1 x2, at_ y y1 y2]; split_ifs <;> omega
      · refine ⟨hT.congr s.good fun x y x1 x2 y1 y2 => ?_, Nat.zero_le _⟩
        rw [at_ x x1 x2, at_ y y1 y2, ite_eq_left (show x ≤ p.2 by omega), ite_eq_left (show y ≤ p.2 by omega)]; ring
    have t0 : TIs B I T (F (p.1 - 1)) := hT.congr s.good fun x y x1 x2 y1 y2 => by rw [before (p.1 - 1) (by omega) (by omega) x x1 x2, before (p.1 - 1) (by omega) (by omega) y y1 y2]
    -- the last decremented terminal
    obtain ⟨w, ⟨w1, w2⟩, w3⟩ := s.out.drop p.1 (by omega) p2 p5
    set tst : ℤ → Steps Bool := fun j => do
      let u ← outputT B f T (p.1 - 1) j
      let u' ← outputT B f T'.val p.1 j
      return decide (u' < u) with et
    have tv : ∀ j, d ≤ j → j ≤ e → (tst j).val = decide (j ≤ w) := fun j j1 j2 => by
      simp only [et, val_bind, val_pure, (s.output ⟨by omega, by omega⟩ t0 j1 j2).1, (s.output ⟨by omega, p2⟩ t1.1 j1 j2).1, w3 j j1 j2]
      split_ifs with h <;> simp [h]
    have lv : (K3.last d e tst).val = w := DynLIS.CubeBlock.K3.last_eq (by omega) w2 (fun j j1 j2 => by rw [tv j j1 (by omega)]; simpa using j2) fun j j1 j2 => by rw [tv j (by omega) j2]; simpa using j1
    have lc := DynLIS.CubeBlock.K3.last_cost_le (N := n) (κ := 2 * ((t + 1) * c₀ n κ)) (p := tst) s.sites.2 fun j j1 j2 => by
      have a := (s.output ⟨by omega, by omega⟩ t0 j1 j2).2
      have b := (s.output ⟨by omega, p2⟩ t1.1 j1 j2).2
      simp only [et, cost_bind, cost_pure]; omega
    -- the new versions
    obtain ⟨Num, Tab, v1, v2, v3, v4, v5, v6⟩ := hV.ex
    rw [List.length_cons] at hm
    have Vc := ((vecGood.2 n 0 a n₁ zeroCold _ s.names.1 s.names.2 zero_reads).2 False V.num Num (fun h => h.elim) v1).2.2.1 p.1 n₁ ((m : ℤ) + 1)
    have Tb := ((tableGood.2 (Table σ) n 0 K (by omega) (by omega)).2 V.tab Tab v2 ((m : ℤ) + 1) (by omega) (by omega)).2 T'.val
    set N' := V.num.set zeroCold p.1 n₁ ((m : ℤ) + 1) with eN
    set A' := V.tab.put ((m : ℤ) + 1) T'.val with eA
    have hV' : Upto ⟨N'.val, A'.val⟩ B I a n₁ F K (m + 1) T'.val p.1 := by
      refine ⟨_, _, Vc.1, Tb.1, fun i i1 i2 => ?_, fun i i1 i2 => ?_, ?_, fun i i1 i2 => ?_⟩
      · have := v3 i i1 i2
        push_cast; beta_reduce; split_ifs <;> omega
      · beta_reduce; rw [ite_eq_left ⟨i1, i2⟩]; push_cast; rfl
      · beta_reduce; rw [ite_eq_left (by push_cast; rfl)]
      · beta_reduce
        rw [ite_eq_right (show ¬ (p.1 ≤ i ∧ i ≤ n₁) by omega), ite_eq_right (show ¬ Num i = (m : ℤ) + 1 by have := v3 i i1 (by omega); omega)]
        by_cases hi : i < q
        · exact v6 i i1 hi
        · refine ⟨T, by rw [v4 i (not_lt.1 hi) (by omega)]; exact v5, hT.congr s.good fun x y x1 x2 y1 y2 => ?_⟩
          rw [before i (not_lt.1 hi) i2 x x1 x2, before i (not_lt.1 hi) i2 y y1 y2]
    obtain ⟨⟨b1, b2, b3⟩, b4, b5⟩ := ih (m + 1) T'.val ⟨N'.val, A'.val⟩ p.1 (by omega) p2 (by omega) hV' t1.1 l2 (fun p' hp' => ⟨⟨l1 p' hp', (hp p' (List.mem_cons_of_mem _ hp')).1.2⟩, (hp p' (List.mem_cons_of_mem _ hp')).2⟩) after
    have em : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; rfl
    rw [em] at b1 b2 b3 b4 b5
    set R' := dropsT B f n₁ d e L ((m : ℤ) + 1) T'.val ⟨N'.val, A'.val⟩ with eR
    have ev : (dropsT B f n₁ d e (p :: L) m T V).val = ((p.1, w) :: R'.val.1, R'.val.2) := by
      show ((p.1, (K3.last d e tst).val) :: R'.val.1, R'.val.2) = _
      rw [lv]
    have ec : (dropsT B f n₁ d e (p :: L) m T V).cost = 1 + (T'.cost + ((K3.last d e tst).cost + (N'.cost + (A'.cost + (R'.cost + 0))))) := rfl
    intro R
    rw [show R.val = _ from ev, show R.cost = _ from ec]
    refine ⟨⟨by simp only [List.map_cons, b1], fun p' hp' => ?_, fun i x i1 i2 x1 x2 => ?_⟩, b4, ?_⟩
    · rcases List.mem_cons.1 hp' with rfl | h
      · exact ⟨w1, w2⟩
      · exact b2 p' h
    · beta_reduce
      rw [lost_cons]
      have c1 := same (p.1 - 1) q (by omega) (by omega) hq hq' (before (p.1 - 1) (by omega) (by omega)) x x1 x2
      by_cases hi : p.1 ≤ i
      · rw [b3 i x hi i2 x1 x2, w3 x x1 x2, c1]; simp only [hi, true_and]; ring
      · have c2 := same i q (by omega) i2 hq hq' (before i i1 (not_le.1 hi)) x x1 x2
        have c3 : lost R'.val.1 i x = 0 := lost_zero fun p' hp' => by
          have : p'.1 ∈ L.map Prod.fst := b1 ▸ List.mem_map_of_mem hp'
          obtain ⟨p'', h1, h2⟩ := List.mem_map.1 this
          have := l1 p'' h1; omega
        rw [c2, c3]; simp [hi]
    · have g1 := t1.2
      have g2 := Vc.2
      have g3 := Tb.2
      have g4 : lg n * (2 * ((t + 1) * c₀ n κ) + 1) ≤ (t + 1) * (lg n * (2 * c₀ n κ + 1)) := by
        calc _ ≤ lg n * ((t + 1) * (2 * c₀ n κ + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
          _ = _ := by ring
      have g5 : ∀ z, z ≤ (t + 1) * z := fun z => Nat.le_mul_of_pos_left _ (Nat.succ_pos t)
      have g6 := g5 (vecGood.1.unit n 0)
      have g7 := g5 (τ₀ n)
      have g8 := g5 2
      have g9 : (t + 1) * c₁ n κ = (t + 1) * 2 + (t + 1) * c₀ n κ + (t + 1) * (lg n * (2 * c₀ n κ + 1)) + (t + 1) * vecGood.1.unit n 0 + (t + 1) * τ₀ n := by unfold c₁; ring
      have g3' : A'.cost ≤ τ₀ n := g3
      rw [List.length_cons, Nat.add_mul, one_mul]
      omega

end RangeLIS.Curve.Low
