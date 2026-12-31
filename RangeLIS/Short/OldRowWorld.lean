import RangeLIS.Short.OldRowShift

/-!
# Old rows (lem:old-row), part 6: what the program is given, and the trials

**Paper (short proof):** `lem:old-row`, the trials of case 1 and case 2.
-/

set_option autoImplicit false

namespace RangeLIS.Short.OldRow

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve (Solver Piece full vary)
open RangeLIS.Curve.High (osc First Best Mono osc_le_vary)

variable {τ : Type}

/-- **The old state is right**: for every input `i0 ≤ i ≤ i1` a live maximum of `F°_i` and `σ°` (lem:live, as `Solver.Good`: maxima with the least best row, changes by one on intervals, new versions), and direct reads, each for at most `κ` steps. -/
structure Old.Good (E : Old τ) (r0 r1 c0 c1 i0 i1 : ℤ) (F S : Mat) (I : ℤ → τ → (ℤ → ℤ) → Prop) (κ : ℕ) : Prop where
  live : ∀ i, i0 ≤ i → i ≤ i1 → (E.live i).Good (full r0 r1 c0 c1) S κ (I i)
  start : ∀ i, i0 ≤ i → i ≤ i1 → I i (E.start i).val (F i) ∧ (E.start i).cost ≤ κ
  F : ∀ i s, i0 ≤ i → i ≤ i1 → r0 ≤ s → s ≤ r1 → (E.F i s).val = F i s ∧ (E.F i s).cost ≤ κ
  S : ∀ s z, r0 ≤ s → s ≤ r1 → c0 ≤ z → z ≤ c1 → (E.S s z).val = S s z ∧ (E.S s z).cost ≤ κ

/-- The request at the place `j`. -/
abbrev rq (A : Array Req) (j : ℕ) : Req := A.getD (j - 1) ⟨0, 0, 0, 0, []⟩

/-- Everything that is known during a run; `s j`, `q j`: the new and the old winner of the place `j`. -/
structure World (E : Old τ) (A : Array Req) (T : Data) (s q : ℕ → ℤ) (c0 c1 i0 i1 : ℤ) (F S : Mat) (I : ℤ → τ → (ℤ → ℤ) → Prop) (κ L : ℕ) : Prop where
  good : E.Good T.r0 T.r1 c0 c1 i0 i1 F S I κ
  ok : T.Ok s q
  req : ∀ j, 1 ≤ j → j ≤ T.len → (i0 ≤ (rq A j).i ∧ (rq A j).i ≤ i1) ∧ (c0 ≤ (rq A j).z ∧ (rq A j).z ≤ c1) ∧ (∀ x, T.H j x = F (rq A j).i x + S x (rq A j).z) ∧
    (rq A j).lo = T.lo j ∧ (rq A j).hi = T.hi j ∧ Splits (T.D j) (T.hi j) (T.lo j) (rq A j).runs
  wide : T.r1 - T.r0 ≤ 2 ^ L

variable {E : Old τ} {A : Array Req} {T : Data} {s q : ℕ → ℤ} {c0 c1 i0 i1 : ℤ} {F S : Mat} {I : ℤ → τ → (ℤ → ℤ) → Prop} {κ L : ℕ}

/-- (eq:guard): "`Y = H` on `P`, up to a stored number, and every row outside of `P` has a smaller `Y` than the nearer end of `P`." -/
def Guard (T : Data) (S : Mat) (B : ℕ) (z u v : ℤ) (w : ℤ → ℤ) : Prop :=
  ∃ c, (∀ p, u ≤ p → p ≤ v → w p + S p z = T.H B p + c) ∧ (∀ p, T.r0 ≤ p → p < u → w p + S p z < T.H B u + c) ∧ ∀ p, v < p → p ≤ T.r1 → w p + S p z < T.H B v + c

/-- What is kept for a block in case 2; `φ` is at least its potential. -/
def KeptOk (A : Array Req) (T : Data) (s : ℕ → ℤ) (S : Mat) (I : ℤ → τ → (ℤ → ℤ) → Prop) (a b : ℕ) (k : Kept τ) (φ : ℕ) : Prop :=
  ∃ B, Side T k.fwd B a b ∧ (k.i = (rq A B).i ∧ k.z = (rq A B).z) ∧ pot T s k.fwd B a b ≤ φ ∧ ∃ w, I k.i k.ver w ∧ Guard T S B k.z (s a) (s b) w

section
variable (W : World E A T s q c0 c1 i0 i1 F S I κ L)
include W

theorem World.at_spec {j : ℕ} (j1 : 1 ≤ j) (j2 : j ≤ T.len) {x : ℤ} (h1 : T.r0 ≤ x) (h2 : x ≤ T.r1) : (E.at (rq A j).i (rq A j).z x).val = T.H j x ∧ (E.at (rq A j).i (rq A j).z x).cost ≤ 2 * κ := by
  obtain ⟨a, b, d, -⟩ := W.req j j1 j2
  obtain ⟨e1, e2⟩ := W.good.F _ x a.1 a.2 h1 h2
  obtain ⟨f1, f2⟩ := W.good.S x _ h1 h2 b.1 b.2
  simp only [Old.at, val_bind, cost_bind, val_pure, cost_pure]
  exact ⟨by rw [e1, f1, d], by omega⟩

/-- **The trials of case 1**: `B = osc_j(P ∪ Q)`, as a variation. -/
theorem World.tryNear_spec {j : ℕ} (j1 : 1 ≤ j) (j2 : j ≤ T.len) {lo hi u v : ℤ} (hlo : lo ≤ s j) (hhi : s j ≤ hi) (u1 : u ≤ lo) (v1 : hi ≤ v) (u2 : u ≤ q j) (v2 : q j ≤ v)
    {P : List Piece} (hP : Splits (T.D j) hi lo P) {t : τ} (ht : I (rq A j).i t (F (rq A j).i)) : ∀ (n lam : ℕ), 2 * vary (T.D j) u v + 1 < lam * 2 ^ n → lam ≤ 2 * vary (T.D j) u v + 1 →
      let r := tryNear E T.r0 T.r1 (rq A j).i (rq A j).z lo hi P t n lam
      r.val = s j ∧ r.cost ≤ n * ((4 * vary (T.D j) u v + 2 + vary (T.D j) lo hi) * (κ + 1) + 2 * P.length + κ + 4) + 1
  | 0, lam, h1, h2 => by rw [pow_zero, Nat.mul_one] at h1; omega
  | n + 1, lam, h1, h2 => by
    obtain ⟨a, b, d, -⟩ := W.req j j1 j2
    have O := W.good.live _ a.1 a.2
    obtain ⟨w, e1, e2, e3⟩ := addD_spec O (hlo.trans hhi) hP lam ht
    obtain ⟨f1, f2⟩ := ask_first O W.ok.rows e1 b.1 b.2
    have tr := W.ok.trial_near j1 j2 hlo hhi (lam := lam) (c := -T.D j lo) (t := fun p => w p + S p (rq A j).z) (fun p p1 p2 => by rw [e2 p p1 p2, d]; ring) f1
    have m1 : (2 * lam + vary (T.D j) lo hi) * (κ + 1) ≤ (4 * vary (T.D j) u v + 2 + vary (T.D j) lo hi) * (κ + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [tryNear]
    simp only [val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
    split_ifs with k
    · refine ⟨tr.1 k, ?_⟩
      rw [Nat.succ_mul n]; omega
    · have l1 := tr.2 k u v u1 v1 u2 v2
      have l2 := osc_le_vary (f := T.D j) (lo := u) (hi := v) (by omega)
      obtain ⟨g1, g2⟩ := World.tryNear_spec j1 j2 hlo hhi u1 v1 u2 v2 hP ht n (2 * lam) (by rw [show 2 * lam * 2 ^ n = lam * 2 ^ (n + 1) by ring]; exact h1) (by omega)
      refine ⟨g1, ?_⟩
      rw [Nat.succ_mul n]; omega

/-- **The trials of case 2**: `β = Φ(a,b) + osc_j(P)`. -/
theorem World.tryFar_spec {k : Kept τ} {a b j φ : ℕ} (hk : KeptOk A T s S I a b k φ) (h1 : a < j) (h2 : j < b) {lo hi : ℤ} (hlo : lo ≤ s j) (hhi : s j ≤ hi) (alo : s a ≤ lo) (ahi : hi ≤ s b)
    {P : List Piece} (hP : Splits (T.D j) hi lo P) {e : ℤ} (he : ∀ B, k.i = (rq A B).i → k.z = (rq A B).z → 1 ≤ B → B ≤ T.len → e = T.H j (near s k.fwd a b) - T.H B (near s k.fwd a b)) :
    ∀ (n lam : ℕ), 2 * (φ + vary (T.D j) (s a) (s b)) + 1 < lam * 2 ^ n → lam ≤ 2 * (φ + vary (T.D j) (s a) (s b)) + 1 →
      let r := tryFar E T.r0 T.r1 c0 c1 L k (rq A j).i (rq A j).z lo hi e (s a) (s b) P n lam
      r.val = s j ∧ r.cost ≤ n * ((4 * (φ + vary (T.D j) (s a) (s b)) + 2 + vary (T.D j) lo hi) * (κ + 1) + (2 * (φ + vary (T.D j) (s a) (s b)) + 1) * (L * (4 * κ + 2) + κ + 2) + 2 * P.length + 13 * κ + 5) + 1
  | 0, lam, g1, g2 => by rw [pow_zero, Nat.mul_one] at g1; omega
  | n + 1, lam, g1, g2 => by
    have hk' := hk
    obtain ⟨B, Sd, ⟨ei, ez⟩, hp, w0, i0', c, y1, y2, y3⟩ := hk
    have ⟨o, l, tp, b1, b2, sd⟩ := Sd
    have he0 := he
    have he := he B ei ez b1 b2
    have ra := W.ok.s_rows (j := a) (by omega)
    have rb := W.ok.s_rows (j := b) (by omega)
    have mab := W.ok.s_mono l.le (by omega)
    have nm := near_mem (f := k.fwd) mab
    obtain ⟨a', b', d', -⟩ := W.req B b1 b2
    rw [← ei] at a'
    rw [← ez] at b'
    have O := W.good.live _ a'.1 a'.2
    obtain ⟨w1, e1, e2, e3⟩ := addD_spec O (hlo.trans hhi) hP lam i0'
    -- the capped difference
    have away := fun {x y : ℤ} (hx : s a ≤ x ∧ x ≤ s b) (hy : s a ≤ y ∧ y ≤ s b) => W.ok.away Sd h1.le h2.le (x := x) (y := y) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have capv : ∀ p, s a ≤ p → p ≤ s b → (cap E (rq A j).i (rq A j).z k.i k.z e lam p).val = max (T.H j p - T.H B p) (e - lam) ∧ (cap E (rq A j).i (rq A j).z k.i k.z e lam p).cost ≤ 4 * κ := fun p p1 p2 => by
      obtain ⟨u1, u2⟩ := W.at_spec (j := j) (by omega) (by omega) (x := p) (by omega) (by omega)
      obtain ⟨v1, v2⟩ := W.at_spec b1 b2 (x := p) (by omega) (by omega)
      rw [← ei, ← ez] at v1 v2
      simp only [cap, val_bind, cost_bind, val_pure, cost_pure, u1, v1]
      exact ⟨trivial, by omega⟩
    have mono : Mono (fun p => max (T.H j p - T.H B p) (e - lam)) (s a) (s b) := by
      cases hf : k.fwd
      · refine Or.inl fun x y x1 x2 x3 => max_le_max ?_ le_rfl
        exact away (x := y) (y := x) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by simp only [hf, Dir, Bool.false_eq_true, ↓reduceIte]; exact x2)
      · refine Or.inr fun x y x1 x2 x3 => max_le_max ?_ le_rfl
        exact away (x := x) (y := y) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by simp only [hf, Dir, ↓reduceIte]; exact x2)
    obtain ⟨w2, j1, j2, j3⟩ := addE_spec (L := L) E O mab (by have := W.wide; omega) mono capv e1
    have top : ∀ p, s a ≤ p → p ≤ s b → T.H j p - T.H B p ≤ e := fun p p1 p2 => by
      rw [he]; exact away nm ⟨p1, p2⟩ (by unfold Dir near; split_ifs <;> omega)
    have fall : (max (T.H j (s b) - T.H B (s b)) (e - lam) - max (T.H j (s a) - T.H B (s a)) (e - lam)).natAbs ≤ lam := by
      have := top (s a) le_rfl mab
      have := top (s b) mab le_rfl
      omega
    obtain ⟨f1, f2⟩ := ask_first O W.ok.rows j1 b'.1 b'.2
    have tr := W.ok.trial_far Sd h1 h2 (lam := lam) hlo hhi alo ahi (c := c) (c' := -T.D j lo - max (T.H j (s a) - T.H B (s a)) (e - lam)) (y := fun p => w0 p + S p k.z) (t := fun p => w2 p + S p k.z) y1
      (fun p p1 p2 => by have := y2 p p1 p2; have := y1 (s a) le_rfl mab;  omega) (fun p p1 p2 => by have := y3 p p1 p2; have := y1 (s b) mab le_rfl;  omega)
      (fun p p1 p2 => by  rw [j2 p p1 p2, e2 p p1 p2, ← he]; ring) f1
    obtain ⟨X, acc, rej⟩ := tr
    set x := ((E.live k.i).ask (addE E T.r0 T.r1 c0 c1 L (rq A j).i (rq A j).z k.i k.z e lam (s a) (s b) (addD T.r0 T.r1 (E.live k.i) lo hi P lam k.ver).val).val k.z).val.2.1 with hx
    obtain ⟨u1, u2⟩ := W.at_spec (j := j) (by omega) (by omega) (x := x) (by omega) (by omega)
    obtain ⟨v1, v2⟩ := W.at_spec b1 b2 (x := x) (by omega) (by omega)
    rw [← ei, ← ez] at v1 v2
    rw [← he] at acc rej
    have m1 : (2 * lam + vary (T.D j) lo hi) * (κ + 1) ≤ (4 * (φ + vary (T.D j) (s a) (s b)) + 2 + vary (T.D j) lo hi) * (κ + 1) := Nat.mul_le_mul_right _ (by omega)
    have m2 := Nat.mul_le_mul_right (L * (4 * κ + 2) + κ + 2) (fall.trans g2)
    rw [tryFar]
    simp only [val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, ← hx, u1, v1]
    split_ifs with q
    · refine ⟨acc q, ?_⟩
      rw [Nat.succ_mul n]; omega
    · have l1 := rej q
      have l2 := osc_le_vary (f := T.D j) mab
      obtain ⟨r1, r2⟩ := World.tryFar_spec hk' h1 h2 hlo hhi alo ahi hP (e := e) he0 n (2 * lam) (by rw [show 2 * lam * 2 ^ n = lam * 2 ^ (n + 1) by ring]; exact g1) (by omega)
      refine ⟨r1, ?_⟩
      rw [Nat.succ_mul n]; omega

end

end RangeLIS.Short.OldRow
