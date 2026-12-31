import RangeLIS.Curve.PNest

/-!
# P5, (16): the true changes at the end of a node, from its own sources

**Paper:** `lem:sources`.

`solve_spec`: induction on the tree.  A call of the row of a node calls the solver of every starting child once for each depth of the bisection, with one ordered list; the lists of one depth are disjoint parts of the middle requests.  So one level multiplies the price by `2 (h + 1)`, and `P.unit` is a common factor of all levels.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open RangeLIS.PaperText.Below
open RangeLIS.Curve.Net (Role Visit)
open RangeLIS.Curve.Low (scores)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)
open Steps

/-- One level of the recursion. -/
theorem solve_price {E U Lv X κ g f b D h S Sal row V : ℕ} (hE : h + 1 ≤ E) (hU : 12102 * E ^ 3 ≤ U) (hL : 1 ≤ Lv) (hX : κ + 1 ≤ X) (hb : 1 ≤ b)
    (hrow : row ≤ 6048 * E ^ 3 * (X * ((g + 1) * (b + D + 1)) + S) + (h + 1) * (U * Lv * (X * f) * (b + 1) + V)) (hV : V ≤ U * Lv * (X * (f * D) + Sal) + (g + 1)) :
    1 + (((κ + 1) * b + 1) + (row + (b + 1))) ≤ U * (2 * E * Lv) * (X * ((1 + g + f) * (b + D)) + (S + Sal)) + 1 := by
  have e0 : 1 ≤ E := by omega
  have x0 : 1 ≤ X := by omega
  set A := U * Lv with hA
  set G := X * ((g + 1) * (b + D)) with hG
  have g1 : (g + 1) * (b + D) ≤ G := Nat.le_mul_of_pos_left _ x0
  have g2 : b + D ≤ (g + 1) * (b + D) := Nat.le_mul_of_pos_left _ (Nat.succ_pos g)
  have g3 : g + 1 ≤ (g + 1) * (b + D) := Nat.le_mul_of_pos_right _ (by omega)
  have g4 : (κ + 1) * b ≤ G := Nat.mul_le_mul hX (by omega)
  have g5 : X * ((g + 1) * (b + D + 1)) ≤ 2 * G := by
    calc _ ≤ X * ((g + 1) * (2 * (b + D))) := by gcongr; omega
      _ = _ := by rw [hG]; ring
  have e1 : E ≤ E ^ 3 := Nat.le_self_pow (by norm_num) _
  have e2 : 1 ≤ E ^ 3 := e0.trans e1
  -- the row itself
  have r1 : 6048 * E ^ 3 * (X * ((g + 1) * (b + D + 1)) + S) ≤ 12096 * (E ^ 3 * (G + S)) := by
    calc _ ≤ 6048 * E ^ 3 * (2 * (G + S)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have r2 : E * (g + 1) ≤ E ^ 3 * (G + S) := Nat.mul_le_mul e1 (by omega)
  have r3 : G + S ≤ E ^ 3 * (G + S) := Nat.le_mul_of_pos_left _ e2
  have r4 : 12102 * (E ^ 3 * (G + S)) ≤ 2 * E * A * (G + S) := by
    calc _ = 12102 * E ^ 3 * (G + S) := by ring
      _ ≤ U * (G + S) := Nat.mul_le_mul_right _ hU
      _ ≤ 2 * E * A * (G + S) := Nat.mul_le_mul_right _ (by
        calc U = 1 * (U * 1) := by ring
          _ ≤ 2 * E * (U * Lv) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hL))
  -- the starting children
  have c1 : (h + 1) * (A * (X * f) * (b + 1) + V) ≤ 2 * E * A * (X * (f * (b + D)) + Sal) + E * (g + 1) := by
    calc _ ≤ E * (A * (X * f) * (2 * b) + (A * (X * (f * D) + Sal) + (g + 1))) := Nat.mul_le_mul hE (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) hV)
      _ = 2 * E * A * (X * (f * b)) + E * A * (X * (f * D) + Sal) + E * (g + 1) := by ring
      _ ≤ 2 * E * A * (X * (f * b)) + 2 * E * A * (X * (f * D) + Sal) + E * (g + 1) := by gcongr; omega
      _ = _ := by ring
  have goal : U * (2 * E * Lv) * (X * ((1 + g + f) * (b + D)) + (S + Sal)) = 2 * E * A * (G + S) + 2 * E * A * (X * (f * (b + D)) + Sal) := by rw [hA, hG]; ring
  rw [goal]
  omega

theorem levels_succ (n m : ℕ) : levels n (m + 1) = 2 * (lg n + 2) * levels n m := by unfold levels; rw [pow_succ]; ring

theorem levels_pos (n m : ℕ) : 1 ≤ levels n m := Nat.one_le_pow _ _ (by omega)

/-- Behind its own slot a source has nothing. -/
theorem scores_start {P : Finset Pt} {p : ℤ → Pt} {y i x : ℤ} (h : (p i).1 = y) : scores P p y i x = 0 := by
  unfold scores; rw [ch_zero fun z => by have := z.1; simp only at this; omega]; rfl

variable {ν : Type} [Inhabited ν] {W : Field} {T : Tools ν} {Note : Role → ℤ → ℤ → ν → Prop} {PG : Role → ℕ} {κ φ n b h F U : ℕ}

/-- A right list of requests at the end `y` of a node. -/
structure Wants (W : Field) (lo hi : ℤ) (L : List (ℤ × ℤ × ℤ)) : Prop where
  order : L.Pairwise fun p q => p.1 ≤ q.1 ∧ p.2.2 ≤ q.2.1
  mem : ∀ q ∈ L, (lo ≤ q.1 ∧ q.1 ≤ hi) ∧ (W.p q.1).2 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ W.e

/-- What `solveT` must give. -/
def Solved (W : Field) (y : ℤ) (L : List (ℤ × ℤ × ℤ)) (A : List (List Piece)) : Prop :=
  List.Forall₂ (fun q A => Runs (fun x => scores W.now W.p y q.1 x - scores W.P W.p y q.1 x) q.2.1 q.2.2 A) L A

/-- The price at a node. -/
def solveC (W : Field) (PG : Role → ℕ) (U κ φ n m F : ℕ) (N : Nest m) (w y : ℤ) (l : ℕ) : ℕ := U * levels n m * ((κ + 1) * (φ + 1) * ((1 + N.width + m * F) * (l + W.count w y)) + N.allow PG) + 1

/-- **The services of the row of a node**, if its children are solved. -/
theorem crew_fine {m g : ℕ} {cut a : ℕ → ℤ} {n₁ w w' : ℤ} {id : ℕ → ℕ} {kid : ℕ → Nest m} (hF : 1 ≤ F) (hW : W.Good (a g) n₁) (hN : (Nest.row w' g cut a n₁ id kid).Ok W w (cut g) (a g) n₁) (hB : ∀ k ≤ g, (kid k).Tight F)
    (hT : T.Good W (a g) n₁ κ) (hS : (Nest.row w' g cut a n₁ id kid).Served W Note κ φ T.desk PG) {l : ℕ}
    (ih : ∀ k ≤ g, ∀ L, L.length ≤ l → Wants W (a k) (top n₁ a k) L → Solved W (cut k) L ((kid k).solveT T b h L).val ∧ ((kid k).solveT T b h L).cost ≤ solveC W PG U κ φ n m F (kid k) (west w cut k) (cut k) L.length) :
    (T.crew cut a n₁ id fun k => (kid k).solveT T b h).Fine (W.src g cut a n₁).row (fun k => Note (roleOf cut a n₁ id k)) κ (U * levels n m * ((κ + 1) * (φ + 1) * ((m + 1) * F))) φ (W.count w (cut g)) l
      (fun k => W.count (cut k) (cut (k + 1))) (fun k => PG (roleOf cut a n₁ id k))
      (fun k => U * levels n m * ((κ + 1) * (φ + 1) * ((m + 1) * F * W.count (west w cut k) (cut k)) + (kid k).allow PG) + 1) where
  ends := hT.ends
  first _ _ := rfl
  init k hk L hl ho hm := by
    have hk : k ≤ g := hk
    have w1 : Wants W (a k) (top n₁ a k) L := ⟨ho, fun q hq => by
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hm q hq
      refine ⟨⟨h1, ?_⟩, h4⟩
      cases k with
      | zero => exact h2
      | succ k => have : q.1 < a k := h3 k (Nat.lt_succ_self k); show q.1 ≤ a k - 1; omega⟩
    obtain ⟨h1, h2⟩ := ih k hk L hl w1
    refine ⟨h1, h2.trans ?_⟩
    have wd := (hB k hk).width hF
    have f1 : 1 + (kid k).width + m * F ≤ (m + 1) * F := by rw [add_mul, one_mul]; omega
    unfold solveC
    calc _ ≤ U * levels n m * ((κ + 1) * (φ + 1) * ((m + 1) * F * (L.length + W.count (west w cut k) (cut k))) + (kid k).allow PG) + 1 := by gcongr
      _ = _ := by ring
  desk k hk := by
    have hk : k < g := hk
    obtain rfl : w' = w := hN.1.1
    exact (hS.1 k hk).desk (Field.count_mono le_rfl (up_all (c := cut) hN.cuts.cuts (Nat.succ_le_of_lt hk) le_rfl))

/-- **(16), with the common factor `U` of all levels.** -/
theorem solve_spec (hF : 1 ≤ F) (hU : 12102 * (lg n + 2) ^ 3 ≤ U) (hd : W.e - W.d < 2 ^ b) (hbn : b ≤ lg n + 1) (hh : h ≤ lg n + 1) : ∀ {m : ℕ} (N : Nest m) {w y lo hi : ℤ}, W.Good lo hi → N.Ok W w y lo hi → N.Below F →
    T.Good W lo hi κ → N.Served W Note κ φ T.desk PG → ∀ L : List (ℤ × ℤ × ℤ), L.length < 2 ^ h → Wants W lo hi L →
    Solved W y L (N.solveT T b h L).val ∧ (N.solveT T b h L).cost ≤ solveC W PG U κ φ n m F N w y L.length
  | m, .zero, w, y, lo, hi, hW, hN, hB, hT, hS, L, hl, hL => by
    obtain ⟨a1, a2, a3⟩ := hN
    have ev : ((Nest.zero : Nest m).solveT T b h L).val = L.map fun q => [(q.2.1, q.2.2, 0)] := by cases m <;> rfl
    have ec : ((Nest.zero : Nest m).solveT T b h L).cost = L.length + 1 := by cases m <;> rfl
    rw [ev, ec]
    constructor
    · refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun q hq => ?_)
      obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hL.mem q hq
      have e : q.1 = lo := le_antisymm (h2.trans a2) h1
      have s : (W.p q.1).1 = y := by rw [e]; exact a3 (le_antisymm (h1.trans h2) a2)
      exact ⟨⟨⟨rfl, h4, le_rfl⟩, fun x _ _ => by dsimp only; rw [scores_start s, scores_start s]; rfl, by change q.2.2 < q.2.2 + 1; omega⟩, List.isChain_singleton _⟩
    · unfold solveC
      have u1 : 1 ≤ U := le_trans (Nat.succ_le_of_lt (by positivity)) hU
      have : L.length ≤ (κ + 1) * (φ + 1) * ((1 + (Nest.zero : Nest m).width + m * F) * (L.length + W.count w y)) :=
        (Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_left _ (by positivity)))
      refine Nat.add_le_add_right (this.trans ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos u1 (levels_pos n m))))) _
  | m + 1, .row w' g cut a n₁ id kid, w, y, lo, hi, hW, hN, hB, hT, hS, [], hl, hL => ⟨.nil, Nat.le_add_left _ _⟩
  | m + 1, .row w' g cut a n₁ id kid, w, y, lo, hi, hW, hN, hB, hT, hS, q :: L, hl, hL => by
    have cs := hN.cuts
    have hN' := hN
    obtain ⟨⟨-, rfl, rfl, rfl, -⟩, h3, h4⟩ := hN'
    set L₀ := q :: L with hL₀
    set R := (W.src g cut a n₁).row with hR
    have C := crew_fine (b := b) (h := h) (U := U) (n := n) hF hW hN hB hT hS (l := L₀.length) fun k hk L' l1 l2 =>
      solve_spec hF hU hd hbn hh (kid k) (hW.sub (down_all (a := a) cs.names hk le_rfl) (top_le cs.names cs.last hk)) (h4 k hk) (hB k hk).below (hT.sub (down_all (a := a) cs.names hk le_rfl) (top_le cs.names cs.last hk)) (hS.2 k hk) L' (l1.trans_lt hl) l2
    set f : ℤ × ℤ × ℤ → Req := fun q => ⟨q.1, (T.low q.1).val, q.2.1, q.2.2⟩ with hf
    set A := L₀.map f with hA
    have Al : A.length = L₀.length := List.length_map _
    have Ar : R.Reqs A := ⟨List.pairwise_map.2 hL.order, fun r hr => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hr
      obtain ⟨h1, h2⟩ := hL.mem q' hq'
      exact ⟨h1, (hT.low _ h1.1 h1.2).1, h2⟩⟩
    rw [← Al] at C
    obtain ⟨p1, p2⟩ := rowT_fine (cs.good hW) C (fun k hk => Field.count_mono (cs.first.trans (up_all (c := cut) cs.cuts (Nat.zero_le k) (le_of_lt hk))) (up_all (c := cut) cs.cuts (Nat.succ_le_of_lt hk) le_rfl)) hd hbn hh (by rw [Al]; exact hl) Ar
    set Y := rowT (T.crew cut a n₁ id fun k => (kid k).solveT T b h) g b h A with hY
    have ev : ((Nest.row w' g cut a n₁ id kid).solveT T b h L₀).val = Y.val.map Way.runs := by
      simp only [hL₀, Nest.solveT, val_bind, val_traverseL, val_mapL]; rfl
    have ec : ((Nest.row w' g cut a n₁ id kid).solveT T b h L₀).cost ≤ 1 + (((κ + 1) * L₀.length + 1) + (Y.cost + (L₀.length + 1))) := by
      have c1 := cost_traverseL_le (fun q : ℤ × ℤ × ℤ => (do let l ← T.low q.1; return (⟨q.1, l, q.2.1, q.2.2⟩ : Req) : Steps Req)) L₀ κ fun x hx => by
        simp only [cost_bind, cost_pure]; exact (hT.low _ (hL.mem x hx).1.1 (hL.mem x hx).1.2).2
      have c2 : Y.val.length = L₀.length := p1.length_eq.symm.trans Al
      have c3 : ((Nest.row w' g cut a n₁ id kid).solveT T b h L₀).cost = 1 + ((traverseL (fun q : ℤ × ℤ × ℤ => (do let l ← T.low q.1; return (⟨q.1, l, q.2.1, q.2.2⟩ : Req) : Steps Req)) L₀).cost + (Y.cost + (Y.val.length + 1))) := by
        simp only [hL₀, Nest.solveT, cost_bind, val_traverseL, cost_mapL]; rfl
      rw [c3, c2]; omega
    constructor
    · rw [ev]
      exact List.forall₂_map_right_iff.2 ((List.forall₂_map_left_iff.1 p1).imp fun q w h => h.parts.1)
    · refine ec.trans ?_
      unfold solveC
      have wd : (Nest.row w' g cut a n₁ id kid).width = g := rfl
      rw [levels_succ, Nest.allow_row, wd]
      rw [Al] at p2
      refine solve_price (h := h) (f := (m + 1) * F) (by omega) hU (levels_pos n m) (Nat.le_mul_of_pos_right _ (Nat.succ_pos φ)) (by rw [hL₀, List.length_cons]; omega) p2 ?_
      change ∑ k ∈ Finset.range (g + 1), _ ≤ _
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      gcongr
      exact counts_le g cs.first cs.cuts

/-- **One call of the row of a node**, with the work for the list itself. -/
theorem row_call (hF : 1 ≤ F) (hU : 12102 * (lg n + 2) ^ 3 ≤ U) (hd : W.e - W.d < 2 ^ b) (hbn : b ≤ lg n + 1) (hh : h ≤ lg n + 1) {m g : ℕ} {cut a : ℕ → ℤ} {n₁ w w' : ℤ} {id : ℕ → ℕ} {kid : ℕ → Nest m} (hW : W.Good (a g) n₁)
    (hN : (Nest.row w' g cut a n₁ id kid).Ok W w (cut g) (a g) n₁) (hB : (Nest.row w' g cut a n₁ id kid).Below F) (hT : T.Good W (a g) n₁ κ) (hS : (Nest.row w' g cut a n₁ id kid).Served W Note κ φ T.desk PG) {A : List Req} (h0 : 1 ≤ A.length) (hl : A.length < 2 ^ h)
    (hA : (W.src g cut a n₁).row.Reqs A) : let Y := rowT (T.crew cut a n₁ id fun k => (kid k).solveT T b h) g b h A
    List.Forall₂ (Req.Ok (W.src g cut a n₁).row fun k => Note (roleOf cut a n₁ id k)) A Y.val ∧ 1 + (((κ + 1) * A.length + 1) + (Y.cost + (A.length + 1))) ≤ solveC W PG U κ φ n (m + 1) F (Nest.row w' g cut a n₁ id kid) w (cut g) A.length := by
  have cs := hN.cuts
  have C := crew_fine (b := b) (h := h) (U := U) (n := n) hF hW hN hB hT hS (l := A.length) fun k hk L' l1 l2 =>
    solve_spec hF hU hd hbn hh (kid k) (hW.sub (down_all (a := a) cs.names hk le_rfl) (top_le cs.names cs.last hk)) (hN.2.2 k hk) (hB k hk).below (hT.sub (down_all (a := a) cs.names hk le_rfl) (top_le cs.names cs.last hk)) (hS.2 k hk) L' (l1.trans_lt hl) l2
  obtain ⟨p1, p2⟩ := rowT_fine (cs.good hW) C (fun k hk => Field.count_mono (cs.first.trans (up_all (c := cut) cs.cuts (Nat.zero_le k) (le_of_lt hk))) (up_all (c := cut) cs.cuts (Nat.succ_le_of_lt hk) le_rfl)) hd hbn hh hl hA
  refine ⟨p1, ?_⟩
  unfold solveC
  have wd : (Nest.row w' g cut a n₁ id kid).width = g := rfl
  rw [levels_succ, Nest.allow_row, wd]
  refine solve_price (h := h) (f := (m + 1) * F) (by omega) hU (levels_pos n m) (Nat.le_mul_of_pos_right _ (Nat.succ_pos φ)) h0 p2 ?_
  change ∑ k ∈ Finset.range (g + 1), _ ≤ _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  gcongr
  exact counts_le g cs.first cs.cuts

/-- **P5, (16).** -/
def solveGood : {P // SolveGood P} := by
  obtain ⟨P, hP⟩ : Cheap fun n _ => 12103 * (lg n + 2) ^ 3 := by cheap
  refine ⟨P, fun ν _ W T Note PG κ φ n b h m F N w y lo hi hF hW hN hB hT hS hd hbn hh L hl ho hm => ?_⟩
  obtain ⟨h1, h2⟩ := solve_spec (n := n) (U := P.unit n 0) hF (le_trans (Nat.mul_le_mul_right _ (by norm_num)) (hP n 0)) hd hbn hh N hW hN hB hT hS L hl ⟨ho, hm⟩
  refine ⟨h1, h2.trans ?_⟩
  unfold solveC
  have u : 1 ≤ P.unit n 0 * levels n m := Nat.mul_pos (le_trans (Nat.succ_le_of_lt (by positivity)) (hP n 0)) (levels_pos n m)
  have v : 1 ≤ (κ + 1) * (φ + 1) * (1 + N.width + m * F) := Nat.mul_pos (by positivity) (by omega)
  calc _ ≤ P.unit n 0 * levels n m * ((κ + 1) * (φ + 1) * ((1 + N.width + m * F) * (L.length + W.count w y)) + N.allow PG) + P.unit n 0 * levels n m * ((κ + 1) * (φ + 1) * (1 + N.width + m * F)) := Nat.add_le_add_left (Nat.mul_pos u v) _
    _ = _ := by ring

end RangeLIS.Curve.Pass
