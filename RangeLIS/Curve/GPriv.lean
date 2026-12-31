import RangeLIS.Curve.GStatements
import RangeLIS.Curve.RShift

/-!
# One group: the private optimizer of one name (H3, steps 1 and 2)

**Paper:** `lem:peak`.

* `cutT_spec`: "On clipping a correction list, read its initial scalar and just the internal jumps, up to logarithmic search cost."
* `privateT_spec`: the new version has the weights `f_i^t` less the scalar, on the sites of the box, for one shift for each unit of the variation there.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Store (Splits)
open DynLIS.CubeOuter (lg)
open DynLIS.CubeBlock.K3 (last last_eq last_cost_le)

variable {g : ℤ → ℤ} {h l s t : ℤ} {P : List Piece}

/-! ### Cutting a list of pieces -/

/-- The piece number `k`. -/
abbrev nth (P : List Piece) (k : ℕ) : Piece := P.toArray.getD k (0, 0, 0)

theorem nth_eq {k : ℕ} (hk : k < P.length) : nth P k = P[k] := by simp [nth, Array.getD, hk]

/-- Neighbours touch. -/
theorem splits_next : ∀ {P : List Piece} {l : ℤ}, Splits g h l P → (∀ h0 : 0 < P.length, P[0].1 = l) ∧ ∀ (k : ℕ) (hk : k + 1 < P.length), P[k + 1].1 = P[k].2.1 + 1
  | [], _, _ => ⟨fun h0 => absurd h0 (by simp), fun _ hk => absurd hk (by simp)⟩
  | p :: P, l, H => by
    obtain ⟨h1, -, h3⟩ := H
    obtain ⟨a, b⟩ := splits_next h3
    refine ⟨fun _ => h1.1, fun k hk => ?_⟩
    cases k with
    | zero => exact a (by simpa using hk)
    | succ k => exact b k (by simpa using hk)

theorem splits_nth (H : Splits g h l P) {k : ℕ} (hk : k < P.length) : (l ≤ (nth P k).1 ∧ (nth P k).1 ≤ (nth P k).2.1 ∧ (nth P k).2.1 ≤ h) ∧ ∀ i, (nth P k).1 ≤ i → i ≤ (nth P k).2.1 → g i = (nth P k).2.2 := by
  rw [nth_eq hk]; exact splits_mem H _ (List.getElem_mem hk)

theorem nth_step (H : Splits g h l P) {k : ℕ} (hk : k + 1 < P.length) : (nth P (k + 1)).1 = (nth P k).2.1 + 1 := by
  rw [nth_eq hk, nth_eq (by omega : k < P.length)]; exact (splits_next H).2 k hk

theorem nth_lt (H : Splits g h l P) {a b : ℕ} (hab : a < b) (hb : b < P.length) : (nth P a).2.1 < (nth P b).1 := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [nth_step H hb]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with c | rfl
    · have := ih c (by omega)
      have := (splits_nth H (show b < P.length by omega)).1.2.1
      omega
    · omega

theorem partT_spec (H : Splits g h l P) (hc : P.IsChain fun a b => a.2.2 ≠ b.2.2) : ∀ (m a : ℕ), a + m < P.length → s ≤ (nth P a).2.1 → (nth P (a + m)).1 ≤ t → t ≤ (nth P (a + m)).2.1 → max (nth P a).1 s ≤ t →
    (Splits g t (max (nth P a).1 s) (partT P.toArray s t (m + 1) a).val ∧ (partT P.toArray s t (m + 1) a).val.IsChain fun a b => a.2.2 ≠ b.2.2) ∧
      ((partT P.toArray s t (m + 1) a).val.map fun p => p.2.2).head? = some (nth P a).2.2 ∧ (partT P.toArray s t (m + 1) a).val.length = m + 1 ∧ (partT P.toArray s t (m + 1) a).cost = m + 2
  | 0, a, h1, h2, h3, h4, h5 => by
    have p := splits_nth H (show a < P.length by omega)
    simp only [Nat.add_zero] at h3 h4
    simp only [partT, val_bind, val_pure, cost_bind, cost_pure, cost_tick]
    refine ⟨⟨⟨⟨rfl, ?_, min_le_right _ _⟩, fun i i1 i2 => p.2 i ((le_max_left _ _).trans i1) (i2.trans (min_le_left _ _)), ?_⟩, List.IsChain.singleton _⟩, rfl, by first | rfl | trivial, by first | rfl | trivial⟩
    · show max (nth P a).1 s ≤ min (nth P a).2.1 t
      rw [min_eq_right h4]; exact h5
    · show t < min (nth P a).2.1 t + 1
      rw [min_eq_right h4]; omega
  | m + 1, a, h1, h2, h3, h4, h5 => by
    have p := splits_nth H (show a < P.length by omega)
    have st := nth_step H (show a + 1 < P.length by omega)
    have p1 := splits_nth H (show a + 1 < P.length by omega)
    have lt : (nth P a).2.1 < t := by
      have := nth_lt H (show a < a + (m + 1) by omega) h1; omega
    have e : max (nth P (a + 1)).1 s = (nth P a).2.1 + 1 := by rw [st]; exact max_eq_left (by omega)
    obtain ⟨⟨i1, i2⟩, i3, i4, i5⟩ := partT_spec H hc m (a + 1) (by omega) (by omega) (by rw [show a + 1 + m = a + (m + 1) by ring]; exact h3) (by rw [show a + 1 + m = a + (m + 1) by ring]; exact h4) (by rw [e]; omega)
    rw [partT]
    simp only [val_bind, val_pure, cost_bind, cost_pure, cost_tick]
    set R := partT P.toArray s t (m + 1) (a + 1) with hR
    refine ⟨⟨⟨⟨rfl, ?_, min_le_right _ _⟩, fun i i1 i2 => p.2 i ((le_max_left _ _).trans i1) (i2.trans (min_le_left _ _)), ?_⟩, ?_⟩, rfl, by rw [List.length_cons, i4], by rw [i5]; omega⟩
    · show max (nth P a).1 s ≤ min (nth P a).2.1 t
      rw [min_eq_left lt.le]; exact max_le p.1.2.1 h2
    · show Splits g t (min (nth P a).2.1 t + 1) R.val
      rw [min_eq_left lt.le, ← e]; exact i1
    · refine List.isChain_cons.2 ⟨fun y hy => ?_, i2⟩
      rw [List.head?_map] at i3
      rw [Option.mem_def.1 hy] at i3
      have : y.2.2 = (nth P (a + 1)).2.2 := by simpa using i3
      show (nth P a).2.2 ≠ y.2.2
      rw [this, nth_eq (by omega : a < P.length), nth_eq (by omega : a + 1 < P.length)]
      exact List.isChain_iff_getElem.1 hc a (by omega)

/-- The last piece that begins at or before `x` is the one with `x`. -/
theorem find_piece (H : Splits g h l P) {x : ℤ} (h1 : l ≤ x) (h2 : x ≤ h) : ∃ k < P.length, ((nth P k).1 ≤ x ∧ x ≤ (nth P k).2.1) ∧
    (last 0 ((P.toArray.size : ℤ) - 1) fun k => return decide ((nth P k.toNat).1 ≤ x)).val = k := by
  obtain ⟨r, hr, r1, r2⟩ := splits_cover H x h1 h2
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  rw [← nth_eq hk] at r1 r2
  refine ⟨k, hk, ⟨r1, r2⟩, last_eq (by omega) (by rw [List.size_toArray]; omega) (fun i i1 i2 => ?_) fun i i1 i2 => ?_⟩
  · simp only [val_pure, decide_eq_true_eq]
    rcases (show i.toNat ≤ k by omega).lt_or_eq with c | c
    · have := nth_lt H c hk
      have := (splits_nth H (show i.toNat < P.length by omega)).1.2.1
      omega
    · rw [c]; exact r1
  · rw [List.size_toArray] at i2
    simp only [val_pure, decide_eq_false_iff_not, not_le]
    have := nth_lt H (show k < i.toNat by omega) (by omega)
    omega

/-- **Clipping**: the runs of `g` on `s … t`, for a bisection and the pieces there. -/
theorem cutT_spec {n : ℕ} (H : Runs g l h P) (hn : P.length ≤ n + 1) (h1 : l ≤ s) (h2 : s ≤ t) (h3 : t ≤ h) :
    Runs g s t (cutT P.toArray s t).val ∧ (cutT P.toArray s t).cost ≤ 2 * lg n + vary g s t + 4 := by
  obtain ⟨H, hc⟩ := H
  obtain ⟨a, a1, ⟨a2, a3⟩, a4⟩ := find_piece H h1 (h2.trans h3)
  obtain ⟨b, b1, ⟨b2, b3⟩, b4⟩ := find_piece H (h1.trans h2) h3
  have ab : a ≤ b := by
    by_contra c
    have := nth_lt H (show b < a by omega) a1; omega
  have key := partT_spec (s := s) (t := t) H hc (b - a) a (by omega) a3 (by rw [show a + (b - a) = b by omega]; exact b2) (by rw [show a + (b - a) = b by omega]; exact b3) (max_le (a2.trans h2) h2)
  rw [max_eq_right a2] at key
  obtain ⟨k1, -, k3, k4⟩ := key
  have cost : ∀ x : ℤ, (last 0 ((P.toArray.size : ℤ) - 1) fun k => return decide ((nth P k.toNat).1 ≤ x)).cost ≤ lg n + 1 := fun x => by
    have := last_cost_le (N := n) (κ := 0) (lo := 0) (hi := (P.toArray.size : ℤ) - 1) (p := fun k => return decide ((nth P k.toNat).1 ≤ x)) (by rw [List.size_toArray]; omega) (fun _ _ _ => by simp)
    simpa using this
  have e : (cutT P.toArray s t).val = (partT P.toArray s t (b - a + 1) a).val ∧ (cutT P.toArray s t).cost ≤ 2 * (lg n + 1) + (partT P.toArray s t (b - a + 1) a).cost := by
    have c1 := cost s
    have c2 := cost t
    dsimp only [nth] at c1 c2
    simp only [cutT, val_bind, cost_bind]
    rw [a4, b4, show ((b : ℤ) + 1 - (a : ℤ)).toNat = b - a + 1 by omega, Int.toNat_natCast]
    exact ⟨rfl, by omega⟩
  rw [e.1]
  have len := runs_length h2 k1
  rw [k3] at len
  exact ⟨k1, by have := e.2; omega⟩

/-! ### The private optimizer -/

variable {τ : Type}

/-- **What `privateT` returns** for the name `i` on the sites `s … t` and the columns `q … q'`: a subproblem for R3 with the weights `f'_i` less the scalar, the first version with the weights `f_i`, and the pieces of the correction. -/
structure Owned (U : Side τ) (S : Shape) (f f' A₀ : Mat) (κ d : ℕ) (id : ℕ) (i s t q q' : ℤ) (X : Own τ) : Prop where
  box : X.job.id = id ∧ X.job.r₀ = s ∧ X.job.r₁ = t ∧ X.job.c₀ = q ∧ X.job.c₁ = q'
  scalar : X.h = f' i s - f i s
  pieces : Runs (fun x => f' i x - f i x) s t X.R
  first : ∃ I, X.job.O.Good (full s t q q') A₀ κ I ∧ I X.w (f i) ∧ ∃ w, I X.job.s w ∧ ∀ x, x ≤ t → s ≤ x → w x = f' i x - X.h

theorem privateT_spec {U : Side τ} {S : Shape} {Name : ℤ → Prop} {f f' A₀ A : Mat} {κ w m n d id : ℕ} (hU : U.Good S Name f A₀ A κ w m) {i q q' : ℤ} (hi : Name i) (hb : (⟨s, t, q, q'⟩ : Box).In S)
    (H : Runs (fun x => f' i x - f i x) l h P) (hn : P.length ≤ n + 1) (h1 : l ≤ s) (h3 : t ≤ h) :
    let X := privateT U id i P.toArray s t q q'
    Owned U S f f' A₀ κ d id i s t q q' X.val ∧ X.cost ≤ 2 * lg n + κ + 7 + vary (fun x => f' i x - f i x) s t * (κ + 4) := by
  have h2 : s ≤ t := hb.1.1
  obtain ⟨c1, c2⟩ := cutT_spec H hn h1 h2 h3
  obtain ⟨I, g1, g2, g3⟩ := hU.line i s t q q' hi hb
  have j := jumpsT_spec (O := U.line i s t q q') (I := I) (κ := κ) (fun s w hs up v v' => g1.shift s w hs up v v') t false h2 c1.1 g2
  obtain ⟨⟨w', j1, j2⟩, j3⟩ := j
  have hd : headV (cutT P.toArray s t).val = f' i s - f i s := splits_head (g := fun x => f' i x - f i x) h2 c1.1
  have len := runs_length h2 c1
  intro X
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, hd, c1, I, g1, g2, w', j1, fun x x1 x2 => ?_⟩, ?_⟩
  · rw [j2 x x1]
    show _ = f' i x - headV (cutT P.toArray s t).val
    rw [hd, min_eq_left x1, max_eq_right x2]
    simp only [Bool.false_eq_true, if_false]; ring
  · show (privateT U id i P.toArray s t q q').cost ≤ _
    simp only [privateT, val_bind, cost_bind, val_pure, cost_pure]
    set v := vary (fun x => f' i x - f i x) s t
    have e : v * (κ + 4) = v * (κ + 1) + 3 * v := by ring
    omega

end RangeLIS.Curve.One
