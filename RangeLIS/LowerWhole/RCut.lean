module

public import RangeLIS.LowerFinal.RBud
public import RangeLIS.LowerWhole.RDefs
public import RangeLIS.LowerWhole.Run

/-!
# Whole-array lower bound: a copy with a budget, and one tile with many copies

* `cutW_append`, `cutW_live`, `cutW_length`, `cutW_pot`: as in `LowerRand/Cut.lean`.
* `randTile_out`: if for each report the majority of the copies' answers is right, the outputs of
  the tile are the products.
* `vote_right`: this holds for a report if fewer than half of the copies fail (`Fails`).
* `randTile_cost`: a tile costs at most `k` times both budgets and the charges, for all coins.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

section Cut

variable (D : RWLStruct) (B : ℕ)

theorem cutW_none (sp : ℕ) (ops : List WOp) :
    cutW D B none sp ops = ((none, sp), List.replicate (nReport ops) none, 0) := by
  cases ops <;> rfl

theorem cutW_append : ∀ (o₁ o₂ : List WOp) (c : Option D.State) (sp : ℕ),
    cutW D B c sp (o₁ ++ o₂) =
      ((cutW D B (cutW D B c sp o₁).1.1 (cutW D B c sp o₁).1.2 o₂).1,
        (cutW D B c sp o₁).2.1 ++
          (cutW D B (cutW D B c sp o₁).1.1 (cutW D B c sp o₁).1.2 o₂).2.1,
        (cutW D B c sp o₁).2.2 +
          (cutW D B (cutW D B c sp o₁).1.1 (cutW D B c sp o₁).1.2 o₂).2.2)
  | o₁, o₂, none, sp => by
    simp only [cutW_none, nReport_append, List.replicate_add, Nat.add_zero]
  | [], o₂, some s, sp => by simp [cutW]
  | WOp.assign p y :: o₁, o₂, some s, sp => by
    by_cases h : sp + (D.assign s p y).2 ≤ B
    · simp only [List.cons_append, cutW, h, ite_true]
      rw [cutW_append o₁ o₂]; simp [Nat.add_assoc]
    · simp only [List.cons_append, cutW, h, ite_false, cutW_none, nReport_append,
        List.replicate_add, Nat.add_zero]
  | WOp.report :: o₁, o₂, some s, sp => by
    by_cases h : sp + (D.report s).2 ≤ B
    · simp only [List.cons_append, cutW, h, ite_true]
      rw [cutW_append o₁ o₂]; simp [Nat.add_assoc]
    · simp only [List.cons_append, cutW, h, ite_false, cutW_none, nReport_append,
        Nat.add_zero]
      rw [show nReport o₁ + nReport o₂ + 1 = (nReport o₁ + 1) + nReport o₂ by omega,
        List.replicate_add]

/-- A live copy whose uncut cost fits in the budget answers as the structure. -/
theorem cutW_live (h : ℕ) (ω : D.Coin h) : ∀ (ops : List WOp) (s : D.State) (sp : ℕ),
    sp + ((D.inst h ω).exec s ops).2.2 ≤ B →
    cutW D B (some s) sp ops =
      ((some ((D.inst h ω).exec s ops).1, sp + ((D.inst h ω).exec s ops).2.2),
        ((D.inst h ω).exec s ops).2.1.map some, ((D.inst h ω).exec s ops).2.2)
  | [], s, sp, _ => rfl
  | WOp.assign p y :: ops, s, sp, hb => by
    have e : ((D.inst h ω).exec s (WOp.assign p y :: ops)) =
        (((D.inst h ω).exec (D.assign s p y).1 ops).1,
          ((D.inst h ω).exec (D.assign s p y).1 ops).2.1,
          (D.assign s p y).2 + ((D.inst h ω).exec (D.assign s p y).1 ops).2.2) := rfl
    rw [e] at hb ⊢
    simp only at hb ⊢
    have h1 : sp + (D.assign s p y).2 ≤ B := by omega
    simp only [cutW, h1, ite_true]
    rw [cutW_live h ω ops _ _ (by omega)]
    simp only [Nat.add_assoc]
    rfl
  | WOp.report :: ops, s, sp, hb => by
    have e : ((D.inst h ω).exec s (WOp.report :: ops)) =
        (((D.inst h ω).exec (D.report s).1.2 ops).1,
          (D.report s).1.1 :: ((D.inst h ω).exec (D.report s).1.2 ops).2.1,
          (D.report s).2 + ((D.inst h ω).exec (D.report s).1.2 ops).2.2) := rfl
    rw [e] at hb ⊢
    simp only at hb ⊢
    have h1 : sp + (D.report s).2 ≤ B := by omega
    simp only [cutW, h1, ite_true]
    rw [cutW_live h ω ops _ _ (by omega)]
    simp only [Nat.add_assoc]
    rfl

theorem cutW_length : ∀ (ops : List WOp) (c : Option D.State) (sp : ℕ),
    (cutW D B c sp ops).2.1.length = nReport ops
  | ops, none, sp => by simp [cutW_none]
  | [], some s, sp => by simp [cutW, nReport]
  | WOp.assign p y :: ops, some s, sp => by
    by_cases h : sp + (D.assign s p y).2 ≤ B
    · simp only [cutW, h, ite_true]; rw [cutW_length ops]; rfl
    · simp [cutW, h, nReport]
  | WOp.report :: ops, some s, sp => by
    by_cases h : sp + (D.report s).2 ≤ B
    · simp only [cutW, h, ite_true, List.length_cons]
      rw [cutW_length ops]; rfl
    · simp [cutW, h, nReport]

/-- What a copy may still spend. -/
def left (c : Option D.State × ℕ) : ℕ := match c.1 with
  | none => 0
  | some _ => B - c.2

/-- The charged cost comes out of what is left. -/
theorem cutW_pot : ∀ (ops : List WOp) (c : Option D.State) (sp : ℕ),
    (cutW D B c sp ops).2.2 + left D B (cutW D B c sp ops).1 ≤ left D B (c, sp)
  | ops, none, sp => by simp [cutW_none, left]
  | [], some s, sp => by simp [cutW, left]
  | WOp.assign p y :: ops, some s, sp => by
    by_cases h1 : sp + (D.assign s p y).2 ≤ B
    · simp only [cutW, h1, ite_true]
      have ih := cutW_pot ops (some (D.assign s p y).1) (sp + (D.assign s p y).2)
      simp only [left] at ih ⊢
      omega
    · simp only [cutW, h1, ite_false]
      simp [left]
  | WOp.report :: ops, some s, sp => by
    by_cases h1 : sp + (D.report s).2 ≤ B
    · simp only [cutW, h1, ite_true]
      have ih := cutW_pot ops (some (D.report s).1.2) (sp + (D.report s).2)
      simp only [left] at ih ⊢
      omega
    · simp only [cutW, h1, ite_false]
      simp [left]

end Cut

section Tile

variable {P : Prog} {arr : Block → Vector → List ℤ} (hP : P.Good arr) (kb : ℕ) (D : RWLStruct)
  (h k : ℕ) (ω : Fin k → D.Coin h) (Bpre : ℕ → ℕ) (Brun : ℕ → ℕ → ℕ → ℕ)

/-- The vote for report `g` when the copies run `ops` from their states. -/
def vote (f : ℕ → ℕ) (bud : ℕ) (cps : Fin k → Option D.State × ℕ) (ops : List WOp) (g : ℕ) : ℕ :=
  majority ((List.finRange k).map
    (fun i => ((cutW D bud (cps i).1 (cps i).2 ops).2.1.getD g none).map f))

include hP in
theorem randTile_out : ∀ (vs : List Vector) (v₀ : Vector) (st : Copies D k),
    (∀ g < nReport (P.all st.b vs), some (vote D k P.mod st.bud st.cps (P.all st.b vs) g) =
      ((lengths (arr st.b v₀) (P.all st.b vs))[g]?).map P.mod) →
    ((randTile kb P D h k ω Bpre Brun).runFrom st vs).1 =
      vs.map (fun v => st.b.answers v st.b.C.toNat)
  | [], _, _, _ => rfl
  | v :: vs, v₀, st, hv => by
    have e : P.all st.b (v :: vs) = P.ops st.b v ++ P.all st.b vs := List.flatMap_cons
    rw [e] at hv
    set o₁ := P.ops st.b v
    set o₂ := P.all st.b vs
    set cps' : Fin k → Option D.State × ℕ := fun i =>
      (cutW D st.bud (st.cps i).1 (st.cps i).2 o₁).1
    have hlen : (lengths (arr st.b v₀) o₁).length = nReport o₁ := lengths_length _ _
    have hL : lengths (arr st.b v₀) (o₁ ++ o₂) =
        lengths (arr st.b v₀) o₁ ++ lengths (arr st.b v) o₂ := by
      rw [lengths_append, hP.final]
    -- the first vector
    have h1 : ∀ g < nReport o₁, some (vote D k P.mod st.bud st.cps o₁ g) =
        ((lengths (arr st.b v₀) o₁)[g]?).map P.mod := by
      intro g hg
      have := hv g (by rw [nReport_append]; omega)
      rw [hL, List.getElem?_append_left (by omega)] at this
      rw [← this]
      unfold vote
      congr 3
      funext i
      rw [cutW_append]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [cutW_length]; exact hg)]
    -- the others
    have h2 : ∀ g < nReport o₂, some (vote D k P.mod st.bud cps' o₂ g) =
        ((lengths (arr st.b v) o₂)[g]?).map P.mod := by
      intro g hg
      have := hv (nReport o₁ + g) (by rw [nReport_append]; omega)
      rw [hL, List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left] at this
      rw [← this]
      unfold vote
      congr 3
      funext i
      rw [cutW_append]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [cutW_length]; omega), cutW_length,
        Nat.add_sub_cancel_left]
    have ih := randTile_out vs v ⟨st.b, st.bud, cps'⟩ h2
    refine congrArg₂ List.cons ?_ ih
    change P.read st.b ((List.range (nReport o₁)).map (vote D k P.mod st.bud st.cps o₁)) =
      st.b.answers v st.b.C.toNat
    rw [← hP.bits st.b v₀ v]
    congr 1
    apply List.ext_getElem?
    intro g
    rw [List.getElem?_map, List.getElem?_map]
    by_cases hg : g < nReport o₁
    · rw [List.getElem?_range hg]
      exact h1 g hg
    · rw [List.getElem?_eq_none (by rw [List.length_range]; omega),
        List.getElem?_eq_none (by rw [hlen]; omega)]
      rfl

/-- The coins `x` of a copy fail report `g`: build over budget, or run over budget, or a wrong
answer. -/
def Fails (f : ℕ → ℕ) (Bp Br : ℕ) (a : List ℤ) (O : List WOp) (g : ℕ) (x : D.Coin h) : Prop :=
  ¬ ((D.build h x a).2 ≤ Bp ∧ ((D.inst h x).exec (D.build h x a).1 O).2.2 ≤ Br ∧
    ((((D.inst h x).exec (D.build h x a).1 O).2.1)[g]?).map f = ((lengths a O)[g]?).map f)

open Classical in
/-- Fewer than half of the copies fail: the vote is right. -/
theorem vote_right (f : ℕ → ℕ) (m : ℕ) (ω : Fin (2 * m) → D.Coin h) (Bp Br : ℕ) (a : List ℤ)
    (O : List WOp) (g : ℕ) (hg : g < nReport O)
    (hf : (univ.filter (fun i => Fails D h f Bp Br a O g (ω i))).card < m) :
    some (vote D (2 * m) f Br
        (fun i => (if (D.build h (ω i) a).2 ≤ Bp then some (D.build h (ω i) a).1 else none, 0))
        O g) = ((lengths a O)[g]?).map f := by
  have hl : g < (lengths a O).length := by rw [lengths_length]; exact hg
  rw [List.getElem?_eq_getElem hl, Option.map_some]
  congr 1
  apply majority_eq
  rw [List.length_map, List.length_finRange, count_map_finRange]
  have hsub : univ.filter (fun i => ¬ Fails D h f Bp Br a O g (ω i)) ⊆
      univ.filter (fun i => ((cutW D Br
        (if (D.build h (ω i) a).2 ≤ Bp then some (D.build h (ω i) a).1 else none) 0 O).2.1.getD g
          none).map f = some (f (lengths a O)[g])) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and, Fails, not_not] at hi ⊢
    obtain ⟨h1, h2, h3⟩ := hi
    rw [List.getElem?_eq_getElem hl, Option.map_some] at h3
    rw [ite_eq_left h1, cutW_live D Br h (ω i) O _ 0 (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_map]
    revert h3
    cases ((D.inst h (ω i)).exec (D.build h (ω i) a).1 O).2.1[g]? with
    | none => intro h3; simp at h3
    | some r => intro h3; simpa using h3
  have hc := card_le_card hsub
  have hs := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * m))))
    (fun i => Fails D h f Bp Br a O g (ω i))
  rw [card_univ, Fintype.card_fin] at hs
  convert (show 2 * m < 2 * (univ.filter (fun i => ((cutW D Br
        (if (D.build h (ω i) a).2 ≤ Bp then some (D.build h (ω i) a).1 else none) 0 O).2.1.getD g
          none).map f = some (f (lengths a O)[g]))).card by omega)

theorem randTile_run_cost : ∀ (vs : List Vector) (st : Copies D k),
    ((randTile kb P D h k ω Bpre Brun).runFrom st vs).2 ≤
      (∑ i, left D st.bud (st.cps i)) + kb * k * ((P.all st.b vs).length + vs.length)
  | [], st => by simp [TileAlg.runFrom]
  | v :: vs, st => by
    have ih := randTile_run_cost vs
      ⟨st.b, st.bud, fun i => (cutW D st.bud (st.cps i).1 (st.cps i).2 (P.ops st.b v)).1⟩
    have e : P.all st.b (v :: vs) = P.ops st.b v ++ P.all st.b vs := List.flatMap_cons
    have hp : (∑ i, (cutW D st.bud (st.cps i).1 (st.cps i).2 (P.ops st.b v)).2.2) +
        (∑ i, left D st.bud (cutW D st.bud (st.cps i).1 (st.cps i).2 (P.ops st.b v)).1) ≤
        ∑ i, left D st.bud (st.cps i) := by
      rw [← sum_add_distrib]
      exact sum_le_sum (fun i _ => cutW_pot D st.bud _ _ _)
    have er : ((randTile kb P D h k ω Bpre Brun).runFrom st (v :: vs)).2 =
        (∑ i, (cutW D st.bud (st.cps i).1 (st.cps i).2 (P.ops st.b v)).2.2) +
          kb * k * ((P.ops st.b v).length + 1) +
        ((randTile kb P D h k ω Bpre Brun).runFrom ⟨st.b, st.bud, fun i =>
          (cutW D st.bud (st.cps i).1 (st.cps i).2 (P.ops st.b v)).1⟩ vs).2 := rfl
    rw [er, e, List.length_append, List.length_cons]
    dsimp only at ih
    refine (Nat.add_le_add_left ih _).trans ?_
    have e2 : kb * k * ((P.ops st.b v).length + (P.all st.b vs).length + (vs.length + 1)) =
        kb * k * ((P.ops st.b v).length + 1) + kb * k * ((P.all st.b vs).length + vs.length) := by
      ring
    rw [e2]
    omega

include hP in
/-- **The cost of a tile**, preprocessing and all vectors, for all coins. -/
theorem randTile_cost (b : Block) (h1 : b.A = b.C) (h2 : b.C * b.C ≤ b.B) (vs : List Vector)
    (n : ℕ) (hn : vs.length = n) :
    let N := (P.init b).length
    let A := P.nA b.C.toNat b.B.toNat
    let R := P.nR b.C.toNat b.B.toNat
    ((randTile kb P D h k ω Bpre Brun).pre b).2 +
        ((randTile kb P D h k ω Bpre Brun).runFrom
          ((randTile kb P D h k ω Bpre Brun).pre b).1 vs).2 ≤
      k * (Bpre N + Brun N A R + kb * (N + 1) ^ 2 + kb * (n * (A + R + 1))) := by
  intro N A R
  have hr := randTile_run_cost (P := P) kb D h k ω Bpre Brun vs
    ((randTile kb P D h k ω Bpre Brun).pre b).1
  have e : ((randTile kb P D h k ω Bpre Brun).pre b).2 =
      (∑ i, min (D.build h (ω i) (P.init b)).2 (Bpre N)) + kb * k * (N + 1) ^ 2 := rfl
  have s1 : (∑ i, min (D.build h (ω i) (P.init b)).2 (Bpre N)) ≤ k * Bpre N := by
    refine (sum_le_sum (fun i _ => min_le_right _ _)).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have s2 : (∑ i, left D ((randTile kb P D h k ω Bpre Brun).pre b).1.bud
      (((randTile kb P D h k ω Bpre Brun).pre b).1.cps i)) ≤ k * Brun N A R := by
    refine (sum_le_sum (g := fun _ => Brun N A R) (fun i _ => ?_)).trans (le_of_eq ?_)
    · change left D (Brun N A R) (_, 0) ≤ _
      unfold left
      split <;> omega
    · rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨hA, hR⟩ := all_nums hP b h1 h2 vs
  have hl := length_eq_nums (P.all b vs)
  rw [hn] at hA hR
  have s3 : (P.all b vs).length + vs.length ≤ n * (A + R + 1) := by
    rw [hl, hn]
    have : n * (A + R + 1) = n * A + n * R + n := by ring
    rw [this]
    simp only [A, R]
    omega
  have s4 := Nat.mul_le_mul_left (kb * k) s3
  change _ ≤ _ + kb * k * ((P.all b vs).length + vs.length) at hr
  rw [e]
  have e3 : k * (Bpre N + Brun N A R + kb * (N + 1) ^ 2 + kb * (n * (A + R + 1))) =
      k * Bpre N + k * Brun N A R + kb * k * (N + 1) ^ 2 + kb * k * (n * (A + R + 1)) := by ring
  rw [e3]
  omega

end Tile

end RangeLIS.Lower.Whole
