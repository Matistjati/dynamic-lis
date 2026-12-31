import RangeLIS.Curve.RView

/-!
# R4, stripes: the change of the weights joined to a screen

**Paper:** `lem:renew`.

* `Stripe.IsFor`: the stores of a stripe stand for `w` and `-w`.
* `addAll_spec`: the pieces of a list, one after the other.
* `plusRows_good`: "The known `b' - b` adds site stripes to the matrix comparison. … At most `O(k)` ordered boxes meet an internal jump."  The screen of `D p j + w p` flags at most `φ + ` the variation of `w` boxes of a list.
* `turn_good`: "transposition preserves the screens".
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.BelowHalf.Store (Cold Vec VecGood IsLow Cold.Reads Cold.Mins Splits)
open DynLIS.CubeOuter (Price lg)

variable {lo hi : ℤ} {n : ℕ} {P₁ : Price}

theorem zero_reads : zeroCold.Reads 0 lo hi fun _ => 0 := ⟨fun _ _ _ => rfl, fun _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl⟩

theorem zero_mins : zeroCold.Mins lo hi fun _ => 0 := fun l h _ h2 _ => ⟨⟨l, le_rfl, h2, rfl⟩, fun _ _ _ => le_rfl⟩

/-- The stripe `W` on `lo … hi` stands for `w`. -/
structure Stripe.IsFor (W : Stripe) (lo hi : ℤ) (w : ℤ → ℤ) : Prop where
  lo_eq : W.lo = lo
  hi_eq : W.hi = hi
  p : Vec.Is True (fun _ => 0) lo hi W.p w
  m : Vec.Is True (fun _ => 0) lo hi W.m fun i => -w i

/-- The sum of `c` times the values of the pieces that contain `i`. -/
def rSumOf (c : ℤ) (P : List Piece) (i : ℤ) : ℤ := (P.map fun r => if r.1 ≤ i ∧ i ≤ r.2.1 then c * r.2.2 else 0).sum

theorem sumOf_cons (c : ℤ) (r : Piece) (P : List Piece) (i : ℤ) : rSumOf c (r :: P) i = (if r.1 ≤ i ∧ i ≤ r.2.1 then c * r.2.2 else 0) + rSumOf c P i := by
  simp only [rSumOf, List.map_cons, List.sum_cons]

theorem sumOf_neg (P : List Piece) (i : ℤ) : rSumOf (-1) P i = -rSumOf 1 P i := by
  induction P with
  | nil => rfl
  | cons r P ih => rw [sumOf_cons, sumOf_cons, ih]; split_ifs <;> ring

/-- The sum over all runs of `g` is `c * g`. -/
theorem sumOf_splits {g : ℤ → ℤ} {h : ℤ} (c : ℤ) : ∀ {P : List Piece} {l : ℤ}, Splits g h l P → (∀ i, l ≤ i → i ≤ h → rSumOf c P i = c * g i) ∧ ∀ i, i < l → rSumOf c P i = 0
  | [], l, H => ⟨fun i h1 h2 => by simp only [Splits] at H; omega, fun _ _ => rfl⟩
  | r :: P, l, ⟨h1, h2, h3⟩ => by
    obtain ⟨a1, a2⟩ := sumOf_splits c h3
    refine ⟨fun i h4 h5 => ?_, fun i h4 => ?_⟩ <;> rw [sumOf_cons]
    · rcases le_or_gt i r.2.1 with d | d
      · rw [ite_eq_left (by omega), a2 i (by omega), h2 i h4 d, add_zero]
      · rw [ite_eq_right (by omega), a1 i (by omega) h5, zero_add]
    · rw [ite_eq_right (by omega), a2 i (by omega), zero_add]

/-- The signed intervals as pieces. -/
theorem sumOf_total (ws : List (Bool × ℤ × ℤ)) (i : ℤ) : rSumOf 1 (ws.map fun x => ((x.2.1, x.2.2, BelowHalf.Dual.sign x.1) : Piece)) i = total ws i := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [List.map_cons, sumOf_cons, ih, total_cons, one_mul]

theorem zeroT_spec (h₁ : VecGood Vec.Is P₁) (hlo : lo ≤ hi) (hn : hi - lo ≤ n) : (Stripe.zeroT lo hi).val.IsFor lo hi (fun _ => 0) ∧ (Stripe.zeroT lo hi).cost ≤ 2 * P₁.unit n 0 := by
  obtain ⟨a, b⟩ := (h₁ n 0 lo hi zeroCold _ hlo hn zero_reads).1
  refine ⟨⟨rfl, rfl, a True, (a True).congr fun _ _ _ => neg_zero.symm⟩, ?_⟩
  simp only [Stripe.zeroT, cost_bind, cost_pure]; omega

theorem addAll_spec (h₁ : VecGood Vec.Is P₁) (hlo : lo ≤ hi) (hn : hi - lo ≤ n) (c : ℤ) : ∀ (P : List Piece) (W : Stripe) (w : ℤ → ℤ), W.IsFor lo hi w →
    (W.addAllT c P).val.IsFor lo hi (fun i => w i + rSumOf c P i) ∧ (W.addAllT c P).cost ≤ (2 * P₁.unit n 0 + 1) * P.length + 1
  | [], W, w, H => by simp only [Stripe.addAllT, val_bind, val_pure, rSumOf, List.map_nil, List.sum_nil, add_zero, cost_bind, cost_tick, cost_pure, List.length_nil]; exact ⟨H, by omega⟩
  | r :: P, W, w, H => by
    have g := (h₁ n 0 lo hi zeroCold _ hlo hn zero_reads).2 True
    obtain ⟨a1, a2⟩ := (g W.p w (fun _ => zero_mins) H.p).2.1 r.1 r.2.1 (c * r.2.2)
    obtain ⟨b1, b2⟩ := (g W.m _ (fun _ => zero_mins) H.m).2.1 r.1 r.2.1 (-(c * r.2.2))
    have H' : (W.addT r.1 r.2.1 (c * r.2.2)).val.IsFor lo hi fun i => w i + if r.1 ≤ i ∧ i ≤ r.2.1 then c * r.2.2 else 0 := by
      refine ⟨H.lo_eq, H.hi_eq, a1.congr fun i _ _ => ?_, b1.congr fun i _ _ => ?_⟩
      · split_ifs <;> ring
      · split_ifs <;> ring
    have hcost : (W.addT r.1 r.2.1 (c * r.2.2)).cost ≤ 2 * P₁.unit n 0 := by simp only [Stripe.addT, cost_bind, cost_pure]; omega
    obtain ⟨d1, d2⟩ := addAll_spec h₁ hlo hn c P _ _ H'
    simp only [Stripe.addAllT, val_bind, cost_bind, cost_tick, List.length_cons]
    refine ⟨?_, ?_⟩
    · have e : (fun i => w i + rSumOf c (r :: P) i) = fun i => (w i + if r.1 ≤ i ∧ i ≤ r.2.1 then c * r.2.2 else 0) + rSumOf c P i := by funext i; rw [sumOf_cons]; ring
      rw [e]; exact d1
    · have : (2 * P₁.unit n 0 + 1) * (P.length + 1) = (2 * P₁.unit n 0 + 1) * P.length + (2 * P₁.unit n 0 + 1) := by ring
      omega

/-! ### Reading -/

section
variable {W : Stripe} {w : ℤ → ℤ} (h₁ : VecGood Vec.Is P₁) (hn : hi - lo ≤ n) (H : W.IsFor lo hi w)
include h₁ hn H

theorem getT_spec {i : ℤ} (h1 : lo ≤ i) (h2 : i ≤ hi) : (W.getT i).val = w i ∧ (W.getT i).cost ≤ P₁.unit n 0 :=
  ((h₁ n 0 lo hi zeroCold _ (h1.trans h2) hn zero_reads).2 True W.p w (fun _ => zero_mins) H.p).1 i h1 h2

theorem flatT_stripe {l h : ℤ} (h1 : lo ≤ l) (h2 : l ≤ h) (h3 : h ≤ hi) : ((W.flatT l h).val = true ↔ ∀ i, l ≤ i → i ≤ h → w i = w l) ∧ (W.flatT l h).cost ≤ 2 * P₁.unit n 0 := by
  have g := (h₁ n 0 lo hi zeroCold _ (h1.trans (h2.trans h3)) hn zero_reads).2 True
  obtain ⟨a1, a2⟩ := ((g W.p w (fun _ => zero_mins) H.p).2.2.2 trivial).1 l h h1 h2 h3
  obtain ⟨b1, b2⟩ := ((g W.m _ (fun _ => zero_mins) H.m).2.2.2 trivial).1 l h h1 h2 h3
  simp only [Stripe.flatT, val_bind, val_pure, cost_bind, cost_pure, decide_eq_true_eq]
  refine ⟨?_, by omega⟩
  obtain ⟨⟨i, i1, i2, i3⟩, i4⟩ := a1
  obtain ⟨⟨j, j1, j2, j3⟩, j4⟩ := b1
  beta_reduce at j3 j4
  constructor
  · intro e i' h4 h5
    have := i4 i' h4 h5
    have := j4 i' h4 h5
    have := i4 l le_rfl h2
    have := j4 l le_rfl h2
    omega
  · intro e
    rw [← i3, ← j3, e i i1 i2, e j j1 j2]; ring

theorem addVals_spec {S : Shape} {D : Mat} (hS : ∀ p, S.Row p → lo ≤ p ∧ p ≤ hi) : ∀ L : List (ℤ × ℤ), (∀ x ∈ L, S.Feas x.1 x.2) →
    (addValsT W L (L.map fun x => D x.1 x.2)).val = L.map (fun x => D x.1 x.2 + w x.1) ∧ (addValsT W L (L.map fun x => D x.1 x.2)).cost ≤ (P₁.unit n 0 + 1) * L.length + 1
  | [], _ => by simp [addValsT]
  | x :: L, h => by
    obtain ⟨a, b⟩ := addVals_spec (D := D) hS L fun y hy => h y (List.mem_cons_of_mem _ hy)
    have r := hS x.1 (h x List.mem_cons_self).1
    obtain ⟨c, d⟩ := getT_spec h₁ hn H r.1 r.2
    simp only [List.map_cons, addValsT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a, c, List.length_cons]
    refine ⟨trivial, ?_⟩
    have : (P₁.unit n 0 + 1) * (L.length + 1) = (P₁.unit n 0 + 1) * L.length + (P₁.unit n 0 + 1) := by ring
    omega

theorem addFlags_spec {S : Shape} {D : Mat} (hS : ∀ p, S.Row p → lo ≤ p ∧ p ≤ hi) : ∀ (L : List Box) (T : List (Option ℤ)), (∀ b ∈ L, b.In S) →
    List.Forall₂ (fun b o => ∀ c ∈ o, ∀ p j, b.Has p j → D p j = c) L T → let r := addFlagsT W L T
      List.Forall₂ (fun b o => ∀ c ∈ o, ∀ p j, b.Has p j → D p j + w p = c) L r.val ∧
        r.val.countP Option.isNone ≤ T.countP Option.isNone + (L.map fun b => vary w b.r₁ b.r₂).sum ∧ r.cost ≤ (3 * P₁.unit n 0 + 1) * L.length + 1
  | [], [], _, _ => by simp [addFlagsT]
  | b :: L, t :: T, h, .cons h1 h2 => by
    obtain ⟨a1, a2, a3⟩ := addFlags_spec hS L T (fun b hb => h b (List.mem_cons_of_mem _ hb)) h2
    have box := h b List.mem_cons_self
    have ro := hS b.r₁ (box.2 b.r₁ b.c₁ ⟨⟨le_rfl, box.1.1⟩, le_rfl, box.1.2⟩).1
    have ro' := hS b.r₂ (box.2 b.r₂ b.c₁ ⟨⟨box.1.1, le_rfl⟩, le_rfl, box.1.2⟩).1
    obtain ⟨f1, f2⟩ := flatT_stripe h₁ hn H ro.1 box.1.1 ro'.2
    obtain ⟨g1, g2⟩ := getT_spec h₁ hn H ro.1 ro.2
    simp only [addFlagsT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons, g1, List.map_cons, List.sum_cons, List.countP_cons]
    refine ⟨List.Forall₂.cons ?_ a1, ?_, ?_⟩
    · intro c hc p j hp
      by_cases f : (W.flatT b.r₁ b.r₂).val = true
      · rw [ite_eq_left f] at hc
        simp only [Option.mem_def, Option.map_eq_some_iff] at hc
        obtain ⟨c', e1, rfl⟩ := hc
        rw [h1 c' e1 p j hp, f1.1 f p hp.1.1 hp.1.2]
      · rw [ite_eq_right f] at hc
        exact absurd hc (by simp)
    · by_cases f : (W.flatT b.r₁ b.r₂).val = true
      · rw [ite_eq_left f]
        cases t <;> simp only [Option.map_none, Option.map_some, Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] <;> omega
      · have : 0 < vary w b.r₁ b.r₂ := Nat.pos_of_ne_zero fun e => f (f1.2 fun i h3 h4 => flat_of_vary e h3 h4)
        split_ifs <;> omega
    · have : (3 * P₁.unit n 0 + 1) * (L.length + 1) = (3 * P₁.unit n 0 + 1) * L.length + (3 * P₁.unit n 0 + 1) := by ring
      omega

end

/-- The variations on the rows of ordered boxes are parts of one variation. -/
theorem vary_ordered (w : ℤ → ℤ) {hi : ℤ} : ∀ {L : List Box} {l : ℤ}, Ordered L → (∀ b ∈ L, l ≤ b.r₁ ∧ b.r₁ ≤ b.r₂ ∧ b.r₂ ≤ hi) → (L.map fun b => vary w b.r₁ b.r₂).sum ≤ vary w l hi
  | [], _, _, _ => by simp
  | b :: L, l, ho, hb => by
    have ho := List.pairwise_cons.1 ho
    have b0 := hb b List.mem_cons_self
    have ih := vary_ordered w (hi := hi) (l := b.r₂) ho.2 fun c hc => by
      have := ho.1 c hc
      have := hb c (List.mem_cons_of_mem _ hc)
      omega
    have a1 := vary_add (g := w) (l := b.r₁) (m := b.r₂) (h := hi) b0.2.1 b0.2.2
    have a2 := vary_mono (g := w) (l := l) (h := hi) (l' := b.r₁) (h' := hi) b0.1 le_rfl
    simp only [List.map_cons, List.sum_cons]; omega

/-- **The screen with stripes.** -/
theorem plusRows_good (h₁ : VecGood Vec.Is P₁) {S : Shape} {D : Mat} {Q : Screen} {κ φ ρ : ℕ} (hQ : Q.Good S D κ φ ρ) (hS : ∀ p, S.Row p → lo ≤ p ∧ p ≤ hi) (hn : hi - lo ≤ n)
    {W : Stripe} {w : ℤ → ℤ} (H : W.IsFor lo hi w) : (Q.plusRows W).Good S (fun p j => D p j + w p) (κ + 3 * P₁.unit n 0 + 1) (φ + vary w lo hi) ρ := by
  constructor
  · intro L hL ho
    obtain ⟨a, b⟩ := hQ.points L hL ho
    obtain ⟨c, d⟩ := addVals_spec (D := D) h₁ hn H hS L hL
    simp only [Screen.plusRows, val_bind, cost_bind, a]
    refine ⟨c, ?_⟩
    calc _ ≤ κ * (L.length + 1) + ρ + ((P₁.unit n 0 + 1) * L.length + 1) := Nat.add_le_add b d
      _ ≤ (κ + 3 * P₁.unit n 0 + 1) * (L.length + 1) + ρ := by nlinarith [Nat.zero_le (P₁.unit n 0 * L.length), Nat.zero_le (P₁.unit n 0)]
  · intro L hL ho
    obtain ⟨a, b, b'⟩ := hQ.test L hL ho
    obtain ⟨c, d, d'⟩ := addFlags_spec (D := D) h₁ hn H hS L _ hL a
    have v := vary_ordered w (l := lo) (hi := hi) ho fun b hb => by
      have box := hL b hb
      have ro := hS b.r₁ (box.2 b.r₁ b.c₁ ⟨⟨le_rfl, box.1.1⟩, le_rfl, box.1.2⟩).1
      have ro' := hS b.r₂ (box.2 b.r₂ b.c₁ ⟨⟨box.1.1, le_rfl⟩, le_rfl, box.1.2⟩).1
      exact ⟨ro.1, box.1.1, ro'.2⟩
    simp only [Screen.plusRows, val_bind, cost_bind]
    refine ⟨c, by omega, ?_⟩
    calc _ ≤ κ * (L.length + 1) + ρ + ((3 * P₁.unit n 0 + 1) * L.length + 1) := Nat.add_le_add b' d'
      _ ≤ (κ + 3 * P₁.unit n 0 + 1) * (L.length + 1) + ρ := by nlinarith [Nat.zero_le (P₁.unit n 0)]

/-- **The transposed screen.** -/
theorem turn_good {r₀ r₁ c₀ c₁ : ℤ} {D : Mat} {Q : Screen} {κ φ ρ : ℕ} (hQ : Q.Good (full r₀ r₁ c₀ c₁) D κ φ ρ) : Q.turn.Good (full c₀ c₁ r₀ r₁) (flip D) (κ + 1) φ ρ := by
  constructor
  · intro L hL ho
    obtain ⟨a, b⟩ := hQ.points (L.map fun x : ℤ × ℤ => (x.2, x.1)) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact feas_full.2 (feas_full.1 (hL y hy)).symm) (List.pairwise_map.2 (List.Pairwise.imp (fun h => ⟨h.2, h.1⟩) ho))
    rw [List.length_map] at b
    have ec : (Q.turn.points L).cost = L.length + 1 + (Q.points (L.map fun x : ℤ × ℤ => (x.2, x.1))).cost := rfl
    refine ⟨a.trans (by rw [List.map_map]; rfl), ?_⟩
    rw [ec]
    have : (κ + 1) * (L.length + 1) = κ * (L.length + 1) + (L.length + 1) := by ring
    omega
  · intro L hL ho
    obtain ⟨a, b, c⟩ := hQ.test (L.map Box.flip) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := box_full.1 (hL y hy)
      refine box_full.2 ?_
      simp only [Box.flip]; omega) (List.pairwise_map.2 (List.Pairwise.imp (fun h => ⟨h.2, h.1⟩) ho))
    rw [List.length_map] at c
    have ec : (Q.turn.test L).cost = L.length + 1 + (Q.test (L.map Box.flip)).cost := rfl
    refine ⟨(List.forall₂_map_left_iff.1 a).imp fun b o h c hc p j hp => h c hc j p ⟨hp.2, hp.1⟩, b, ?_⟩
    rw [ec]
    have : (κ + 1) * (L.length + 1) = κ * (L.length + 1) + (L.length + 1) := by ring
    omega

/-- A screen of a difference that is the same on all entries. -/
theorem Screen.Good.congr {S : Shape} {D D' : Mat} {Q : Screen} {κ φ ρ : ℕ} (hQ : Q.Good S D κ φ ρ) (e : ∀ p j, S.Feas p j → D' p j = D p j) : Q.Good S D' κ φ ρ := by
  constructor
  · intro L hL ho
    obtain ⟨a, b⟩ := hQ.points L hL ho
    exact ⟨a.trans (List.map_congr_left fun x hx => (e _ _ (hL x hx)).symm), b⟩
  · intro L hL ho
    obtain ⟨a, b, c⟩ := hQ.test L hL ho
    exact ⟨(forall₂_mem a).imp fun x o h c hc p j hp => (e p j ((hL x h.1).2 p j hp)).trans (h.2 c hc p j hp), b, c⟩

end RangeLIS.Curve
