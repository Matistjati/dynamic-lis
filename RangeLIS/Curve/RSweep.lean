import RangeLIS.Curve.RIndexStatements
import RangeLIS.Curve.RSwapParts
import RangeLIS.ProductIndex
import RangeLIS.BelowHalf.StoreArr

/-!
# The persistent sweep is right, and its price

**Paper:** `lem:signed`, `lem:history`.

`since E i`: the function that the events of the rows up to `i` have added.  `sweep_spec`: the version at row `i` stands for `since E i`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Store (Cold Vec Table VecGood TableGood)
open RangeLIS.Charges (msortS lenS msortS_val msortS_cost lenS_val lenS_cost)
open DynLIS.CubeOuter (Price lg)

/-- The sum of the events at rows up to `i`, at the place `j`. -/
def since (E : List (ℤ × Piece)) (i j : ℤ) : ℤ := (E.map fun x => if x.1 ≤ i ∧ x.2.1 ≤ j ∧ j ≤ x.2.2.1 then x.2.2.2 else 0).sum

theorem since_cons (x : ℤ × Piece) (E : List (ℤ × Piece)) (i j : ℤ) : since (x :: E) i j = (if x.1 ≤ i ∧ x.2.1 ≤ j ∧ j ≤ x.2.2.1 then x.2.2.2 else 0) + since E i j := by
  simp only [since, List.map_cons, List.sum_cons]

theorem since_perm {E E' : List (ℤ × Piece)} (h : E.Perm E') (i j : ℤ) : since E i j = since E' i j := (h.map _).sum_eq

/-- No event at rows up to `i`. -/
theorem since_none : ∀ {E : List (ℤ × Piece)} {i j : ℤ}, (∀ x ∈ E, i < x.1) → since E i j = 0
  | [], _, _, _ => rfl
  | x :: E, i, j, h => by
    rw [since_cons, since_none fun y hy => h y (List.mem_cons_of_mem _ hy), ite_eq_right (by have := h x List.mem_cons_self; omega), add_zero]

/-! ### Sorting -/

theorem sortT_spec {α : Type} (le : α → α → Bool) (L : List α) : (sortT le L).val.Perm L ∧
    ((∀ a b c, le a b = true → le b c = true → le a c = true) → (∀ a b, (le a b || le b a) = true) → (sortT le L).val.Pairwise fun a b => le a b = true) ∧
      ∀ N : ℕ, L.length ≤ N → (sortT le L).cost ≤ (12 * lg N + 13) * (L.length + 1) := by
  have ev : (sortT le L).val = (msort le L.length L).1 := by simp only [sortT, val_bind, lenS_val, msortS_val]
  refine ⟨by rw [ev]; exact msort_perm le _ L, fun h1 h2 => by rw [ev]; exact KP.msort_pairwise le h1 h2 _ L le_rfl, fun N hN => ?_⟩
  obtain ⟨w1, w2, w3, -⟩ := DynLIS.CubeBlock.K3.wide_spec L.length
  have pw : L.length ≤ 2 ^ (lg N + 1) := by
    have h : ((L.length : ℕ) : ℤ) < 2 ^ (DynLIS.CubeBlock.K3.wide L.length).val.1 := by omega
    have h' : L.length < 2 ^ (DynLIS.CubeBlock.K3.wide L.length).val.1 := by exact_mod_cast h
    exact h'.le.trans (Nat.pow_le_pow_right (by norm_num) (w3.trans (Nat.succ_le_succ (DynLIS.CubeBlock.K3.lg_mono hN))))
  have c1 := msortS_cost le L.length L
  have c2 := msort_cost le L.length _ L pw
  simp only [sortT, cost_bind, lenS_val, lenS_cost]
  have e : (12 * lg N + 13) * (L.length + 1) = 3 * (4 * L.length * (lg N + 1)) + L.length + 12 * lg N + 13 := by ring
  rw [e]; omega

/-! ### The sweep -/

/-- The sweep `A` stands for `F i j`, in the rows `lo … hi`. -/
def Sweep.IsFor (A : Sweep) (lo hi lo' hi' : ℤ) (F : ℤ → ℤ → ℤ) (c : ℕ) : Prop := ∀ i, lo ≤ i → i ≤ hi → ∃ W, (A.atT i).val = some W ∧ W.IsFor lo' hi' (F i) ∧ (A.atT i).cost ≤ c

variable {P₁ P₂ : Price} {n N : ℕ} {lo hi lo' hi' : ℤ}

theorem addT_spec (h₁ : VecGood Vec.Is P₁) (hlo : lo ≤ hi) (hn : hi - lo ≤ n) {W : Stripe} {w : ℤ → ℤ} (H : W.IsFor lo hi w) (l h c : ℤ) :
    (W.addT l h c).val.IsFor lo hi (fun i => w i + if l ≤ i ∧ i ≤ h then c else 0) ∧ (W.addT l h c).cost ≤ 2 * P₁.unit n 0 := by
  have g := (h₁ n 0 lo hi zeroCold _ hlo hn zero_reads).2 True
  obtain ⟨a1, a2⟩ := (g W.p w (fun _ => zero_mins) H.p).2.1 l h c
  obtain ⟨b1, b2⟩ := (g W.m _ (fun _ => zero_mins) H.m).2.1 l h (-c)
  refine ⟨⟨H.lo_eq, H.hi_eq, a1.congr fun i _ _ => ?_, b1.congr fun i _ _ => ?_⟩, by simp only [Stripe.addT, cost_bind, cost_pure]; omega⟩
  · split_ifs <;> ring
  · split_ifs <;> ring

/-- What the sweep knows before the event `e`: `done` are the events so far. -/
structure SweepInv (lo hi lo' hi' : ℤ) (n N : ℕ) (done : List (ℤ × Piece)) (e : ℤ) (W : Stripe) (A : Sweep) : Prop where
  now : W.IsFor lo' hi' fun j => (done.map fun x => if x.2.1 ≤ j ∧ j ≤ x.2.2.1 then x.2.2.2 else 0).sum
  data : ∃ (v : ℤ → ℤ) (T : ℤ → Option Stripe), Vec.Is False (fun _ => 0) lo hi A.ver v ∧ Table.Is 0 N A.tab T ∧
    ∀ i, lo ≤ i → i ≤ hi → (0 ≤ v i ∧ v i < e) ∧ ∃ W', T (v i) = some W' ∧ W'.IsFor lo' hi' (since done i)

theorem sweepGo_spec (h₁ : VecGood Vec.Is P₁) (h₂ : TableGood Table.Is P₂) (hr : lo ≤ hi) (hn : hi - lo ≤ n) (hc : lo' ≤ hi') (hn' : hi' - lo' ≤ n) :
    ∀ (E done : List (ℤ × Piece)) (e : ℤ) (W : Stripe) (A : Sweep), 0 < e → e + E.length ≤ N + 1 → SweepInv lo hi lo' hi' n N done e W A → (∀ x ∈ done, ∀ y ∈ E, x.1 ≤ y.1) →
      E.Pairwise (fun x y => x.1 ≤ y.1) →
      (∃ W' e', SweepInv lo hi lo' hi' n N (done ++ E) e' W' (sweepGoT hi E e W A).val ∧ e' ≤ N + 1) ∧ (sweepGoT hi E e W A).cost ≤ (3 * P₁.unit n 0 + P₂.unit N 0 + 1) * E.length + 1
  | [], done, e, W, A, h0, hN, H, _, _ => ⟨⟨W, e, by simpa [sweepGoT] using H, by simpa using hN⟩, by simp [sweepGoT]⟩
  | x :: E, done, e, W, A, h0, hN, H, hd, hE => by
    obtain ⟨now, v, T, hv, hT, both⟩ := H
    rw [List.pairwise_cons] at hE
    simp only [List.length_cons] at hN ⊢
    push_cast at hN
    obtain ⟨w1, w2⟩ := addT_spec h₁ hc hn' now x.2.1 x.2.2.1 x.2.2.2
    have t := ((h₂ Stripe N 0 N (by omega) (by omega)).2 A.tab T hT e (by omega) (by omega)).2 (W.addT x.2.1 x.2.2.1 x.2.2.2).val
    have s := ((h₁ n 0 lo hi zeroCold _ hr hn zero_reads).2 False A.ver v (fun h => h.elim) hv).2.2.1 x.1 hi e
    have inv : SweepInv lo hi lo' hi' n N (done ++ [x]) (e + 1) (W.addT x.2.1 x.2.2.1 x.2.2.2).val ⟨(A.ver.set zeroCold x.1 hi e).val, (A.tab.put e (W.addT x.2.1 x.2.2.1 x.2.2.2).val).val⟩ := by
      have e1 : (fun j => ((done ++ [x]).map fun x : ℤ × Piece => if x.2.1 ≤ j ∧ j ≤ x.2.2.1 then x.2.2.2 else 0).sum) =
          fun j => (done.map fun x : ℤ × Piece => if x.2.1 ≤ j ∧ j ≤ x.2.2.1 then x.2.2.2 else 0).sum + if x.2.1 ≤ j ∧ j ≤ x.2.2.1 then x.2.2.2 else 0 := by
        funext j; simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_singleton]
      refine ⟨by rw [e1]; exact w1, _, _, s.1, t.1, fun i i1 i2 => ?_⟩
      obtain ⟨b1, W', b2, b3⟩ := both i i1 i2
      by_cases c : x.1 ≤ i
      · have c' : x.1 ≤ i ∧ i ≤ hi := ⟨c, i2⟩
        simp only [ite_eq_left c', ↓reduceIte]
        refine ⟨by omega, _, rfl, ?_⟩
        have e2 : since (done ++ [x]) i = fun j => (done.map fun x : ℤ × Piece => if x.2.1 ≤ j ∧ j ≤ x.2.2.1 then x.2.2.2 else 0).sum + if x.2.1 ≤ j ∧ j ≤ x.2.2.1 then x.2.2.2 else 0 := by
          funext j
          simp only [since, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_singleton, c, true_and]
          congr 1
          refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
          have := hd y hy x List.mem_cons_self
          simp only [show y.1 ≤ i by omega, true_and]
        rw [e2]; exact w1
      · have c' : ¬ (x.1 ≤ i ∧ i ≤ hi) := fun h => c h.1
        simp only [ite_eq_right c', ite_eq_right (show ¬ v i = e by omega)]
        refine ⟨by omega, W', b2, ?_⟩
        have e2 : since (done ++ [x]) i = since done i := by
          funext j
          simp only [since, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_singleton, c, false_and, ↓reduceIte, add_zero]
        rw [e2]; exact b3
    obtain ⟨⟨W'', e'', r1, r2⟩, r3⟩ := sweepGo_spec h₁ h₂ hr hn hc hn' E (done ++ [x]) (e + 1) _ _ (by omega) (by omega) inv
      (fun y hy z hz => by
        rcases List.mem_append.1 hy with hy | hy
        · exact hd y hy z (List.mem_cons_of_mem _ hz)
        · obtain rfl := List.mem_singleton.1 hy; exact hE.1 z hz) hE.2
    simp only [sweepGoT, val_bind, cost_bind, cost_tick]
    refine ⟨⟨W'', e'', by simpa only [List.append_assoc, List.singleton_append] using r1, r2⟩, ?_⟩
    have e3 : (3 * P₁.unit n 0 + P₂.unit N 0 + 1) * (E.length + 1) = (3 * P₁.unit n 0 + P₂.unit N 0 + 1) * E.length + (3 * P₁.unit n 0 + P₂.unit N 0 + 1) := by ring
    have := s.2; have := t.2
    omega

/-- The price of a sweep, for each of `|E| + 1`. -/
def sweepF (P₁ P₂ : Price) (n N : ℕ) : ℕ := 12 * lg N + 16 + 6 * P₁.unit n 0 + 3 * P₂.unit N 0

/-- **"A persistent sweep in `i`."** -/
theorem sweep_spec (h₁ : VecGood Vec.Is P₁) (h₂ : TableGood Table.Is P₂) (hr : lo ≤ hi) (hn : hi - lo ≤ n) (hc : lo' ≤ hi') (hn' : hi' - lo' ≤ n) (E : List (ℤ × Piece)) :
    (rSweepT lo hi lo' hi' E).val.IsFor lo hi lo' hi' (since E) (P₁.unit n 0 + P₂.unit E.length 0) ∧ (rSweepT lo hi lo' hi' E).cost ≤ sweepF P₁ P₂ n E.length * (E.length + 1) := by
  obtain ⟨s1, s2, s3⟩ := sortT_spec (fun x y : ℤ × Piece => decide (x.1 ≤ y.1)) E
  have s3 := s3 E.length le_rfl
  have s2 := s2 (fun a b c h h' => by simp only [decide_eq_true_eq] at *; omega) fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  have sl := s1.length_eq
  obtain ⟨z1, z2⟩ := zeroT_spec h₁ hc hn'
  have v0 := (h₁ n 0 lo hi zeroCold _ hr hn zero_reads).1
  have t0 := h₂ Stripe E.length 0 E.length (by omega) (by omega)
  have t1 := (t0.2 _ _ t0.1.1 0 le_rfl (by omega)).2 (Stripe.zeroT lo' hi').val
  have inv : SweepInv lo hi lo' hi' n E.length [] 1 (Stripe.zeroT lo' hi').val ⟨(Vec.start lo hi).val, ((Table.start 0 (E.length : ℤ)).val.put 0 (Stripe.zeroT lo' hi').val).val⟩ :=
    ⟨z1, _, _, v0.1 False, t1.1, fun i _ _ => ⟨by simp, _, by simp, z1⟩⟩
  obtain ⟨⟨W', e', ⟨-, v, T, hv, hT, both⟩, g2⟩, g3⟩ := sweepGo_spec h₁ h₂ hr hn hc hn' (sortT (fun x y : ℤ × Piece => decide (x.1 ≤ y.1)) E).val [] 1 _ _ (by omega) (by rw [sl]; omega) inv
    (by simp) (s2.imp fun h => by simpa using h)
  have ev : (rSweepT lo hi lo' hi' E).val = (sweepGoT hi (sortT (fun x y : ℤ × Piece => decide (x.1 ≤ y.1)) E).val 1 (Stripe.zeroT lo' hi').val
      ⟨(Vec.start lo hi).val, ((Table.start 0 (E.length : ℤ)).val.put 0 (Stripe.zeroT lo' hi').val).val⟩).val := by simp only [rSweepT, val_bind, lenS_val, sl]
  have ec : (rSweepT lo hi lo' hi' E).cost = (sortT (fun x y : ℤ × Piece => decide (x.1 ≤ y.1)) E).cost + (E.length + 1 + ((Stripe.zeroT lo' hi').cost + ((Vec.start lo hi).cost +
      ((Table.start (α := Stripe) 0 (E.length : ℤ)).cost + (((Table.start 0 (E.length : ℤ)).val.put 0 (Stripe.zeroT lo' hi').val).cost +
        (sweepGoT hi (sortT (fun x y : ℤ × Piece => decide (x.1 ≤ y.1)) E).val 1 (Stripe.zeroT lo' hi').val
          ⟨(Vec.start lo hi).val, ((Table.start 0 (E.length : ℤ)).val.put 0 (Stripe.zeroT lo' hi').val).val⟩).cost))))) := by
    simp only [rSweepT, val_bind, cost_bind, lenS_val, lenS_cost, sl]
  refine ⟨fun i i1 i2 => ?_, ?_⟩
  · obtain ⟨b1, W, b2, b3⟩ := both i i1 i2
    have g := ((h₁ n 0 lo hi zeroCold _ hr hn zero_reads).2 False _ v (fun h => h.elim) hv).1 i i1 i2
    have t := ((h₂ Stripe E.length 0 E.length (by omega) (by omega)).2 _ T hT (v i) (by omega) (by omega)).1
    rw [ev]
    simp only [Sweep.atT, val_bind, cost_bind, g.1]
    refine ⟨W, t.1.trans b2, ?_, by omega⟩
    have : since ([] ++ (sortT (fun x y : ℤ × Piece => decide (x.1 ≤ y.1)) E).val) i = since E i := by funext j; exact since_perm s1 i j
    rw [← this]; exact b3
  · rw [ec]
    rw [sl] at g3
    have t2 := t0.1.2
    have t3 := t1.2
    have v2 := v0.2
    have e3 : sweepF P₁ P₂ n E.length * (E.length + 1) = (12 * lg E.length + 13) * (E.length + 1) + (3 * P₁.unit n 0 + P₂.unit E.length 0 + 1) * E.length +
      (3 * P₁.unit n 0 + 2 * P₂.unit E.length 0) * E.length + 2 * E.length + 6 * P₁.unit n 0 + 3 * P₂.unit E.length 0 + 3 := by unfold sweepF; ring
    rw [e3]; omega

end RangeLIS.Curve
