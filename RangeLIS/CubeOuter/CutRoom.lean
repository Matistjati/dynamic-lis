module

public import RangeLIS.CubeOuter.CutParts

/-!
# One window: points, values, ranks, sampled layers

`room_val`: from the keys of a window `room` gives its points by position, its distinct values in order, and for each number `x` of the tape row the
points of rank `x` sorted by key, or nothing if they are too many: exactly `Win.layer`. The rank that `ranks` reads off the tails of the points
before is `Win.rank` (`ranks_val`). `room_cost`: `O(lg N)` steps for each point and repetition.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O2

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps RangeLIS.SqrtAlg
open CubeBlock.K3 (two_le_lg)

variable {S K E ks : List Point} {t : Ordnode ℤ} {l r : ℤ} {T c k N : ℕ} {u : Option ℤ × Option ℤ}

theorem distinct_val (h : Rising ks) : (distinct ks).val.Pairwise (· < ·) ∧ ∀ v, v ∈ (distinct ks).val ↔ v ∈ ks.map Prod.snd := by
  induction ks with
  | nil => simp [distinct]
  | cons p ks ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    obtain ⟨s, mem⟩ := ih h2
    simp only [distinct, val_bind]
    cases e : (distinct ks).val with
    | nil =>
      rw [e] at mem
      refine ⟨by simp, fun v => ?_⟩
      have := mem v
      simp only [List.not_mem_nil, false_iff] at this
      simp [this]
    | cons y ys =>
      rw [e] at mem s
      have le : p.2 ≤ y := by
        obtain ⟨q, mq, rfl⟩ := List.mem_map.mp ((mem y).mp (by simp))
        exact h1 q mq
      dsimp only
      split_ifs with c
      · refine ⟨s, fun v => ?_⟩
        simp only [val_pure, List.map_cons]
        rw [mem v, List.mem_cons]
        exact ⟨Or.inr, fun h => h.elim (fun h => by rw [h, ← c]; exact (mem y).mp (by simp)) id⟩
      · refine ⟨List.pairwise_cons.mpr ⟨fun x m => ?_, s⟩, fun v => ?_⟩
        · rcases List.mem_cons.mp m with rfl | m
          · omega
          · have := (List.pairwise_cons.mp s).1 x m; omega
        · simp only [val_pure, List.map_cons]
          rw [List.mem_cons, List.mem_cons (l := ks.map Prod.snd), ← mem v]

theorem distinct_cost (ks : List Point) : (distinct ks).cost = ks.length + 1 := by
  induction ks with
  | nil => simp [distinct]
  | cons p ks ih =>
    simp only [distinct, cost_bind, cost_tick, ih, List.length_cons]
    cases (distinct ks).val with
    | nil => simp only [cost_pure]; omega
    | cons y ys => dsimp only; split_ifs <;> simp only [cost_pure] <;> omega

/-- The ranks are the longest chains below and to the left, plus one. -/
theorem ranks_val : ∀ (ps pre : List Point) (t : Ordnode ℤ), Sorted (pre ++ ps) → Tails t (pre.map Prod.snd) →
    (ranks t ps).val.map Prod.fst = ps ∧ ∀ q ∈ (ranks t ps).val,
      q.2 = lis (((pre ++ ps).filter fun p => decide (p.1 ≤ q.1.1 ∧ p.2 < q.1.2)).map Prod.snd) + 1 := by
  intro ps
  induction ps with
  | nil => intro pre t _ _; simp [ranks]
  | cons p ps ih =>
    intro pre t s ht
    obtain ⟨h1, h2⟩ := ih (pre ++ [p]) _ (by simpa using s) (by simpa using ht.push p.2)
    simp only [ranks, val_bind, val_pure]
    refine ⟨by rw [List.map_cons, h1], fun q m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · obtain ⟨_, s2, cross⟩ := List.pairwise_append.mp s
      dsimp only
      rw [ht.rank, List.filter_append, filter_none (ks := p :: ps) fun z m => ?_, List.append_nil]
      · congr 2
        rw [List.filter_map]
        congr 1
        refine List.filter_congr fun z m => ?_
        have := cross z m p (by simp)
        simp only [Function.comp_apply]
        exact decide_eq_decide.mpr (by omega)
      · rcases List.mem_cons.mp m with rfl | m
        · simp
        · have := (List.pairwise_cons.mp s2).1 z m
          simp; omega
    · rw [h2 q m]; simp

theorem ranks_cost : ∀ (ps pre : List Point) (t : Ordnode ℤ), Tails t (pre.map Prod.snd) → pre.length + ps.length ≤ N →
    (ranks t ps).cost ≤ 27 * lg N * ps.length + 1 := by
  intro ps
  induction ps with
  | nil => intro pre t _ _; simp [ranks]
  | cons p ps ih =>
    intro pre t ht le
    rw [List.length_cons] at le
    have h0 := two_le_lg N
    have h1 := ht.push_cost (N := N) (by simp; omega) p.2
    have h2 := ht.rank_cost (N := N) (by simp; omega) (p.2 - 1)
    have h3 := ih (pre ++ [p]) _ (by simpa using ht.push p.2) (by simp; omega)
    simp only [ranks, cost_bind, cost_tick, cost_pure, List.length_cons, Nat.mul_succ]
    omega

/-- Sorting back by position. -/
theorem sort_pos {n : ℕ} (hS : Sorted S) (perm : ∀ z, z ∈ E ↔ z ∈ S) (hE : E.Nodup) (fuel : E.length ≤ n) : (msort byPos n E).1 = S := by
  have h := KP.msort_pairwise byPos (by simp only [byPos, decide_eq_true_eq]; omega)
    (by simp only [byPos, Bool.or_eq_true, decide_eq_true_eq]; omega) n E fuel
  have p1 := msort_perm byPos n E
  have p2 : (msort byPos n E).1.Perm S := p1.trans ((List.perm_ext_iff_of_nodup hE (nodup_of hS)).mpr perm)
  refine List.Perm.eq_of_pairwise (le := fun p q => p.1 ≤ q.1)
    (fun a b ma mb h h' => ?_) (h.imp fun h => of_decide_eq_true h) (hS.imp fun h => h.le) p2
  rcases pairwise_total hS (p2.mem_iff.mp ma) mb with e | s | s
  · exact e
  · omega
  · omega

/-- A sampled layer from the ranked keys. -/
theorem oneLayer_val {rs : List (Point × ℕ)} {f : Point → ℕ} {ℓ m x : ℕ} (hk : Keyed (rs.map Prod.fst)) (hf : ∀ q ∈ rs, q.2 = f q.1) :
    let L := (rs.map Prod.fst).toFinset.filter fun z => f z = x
    Keyed (oneLayer ℓ c m rs x).val ∧ ∀ p, p ∈ (oneLayer ℓ c m rs x).val ↔ p ∈ if L.card * ℓ ≤ c * m then L else ∅ := by
  intro L
  have e : (rs.filter fun q => decide (q.2 = x)).map Prod.fst = (rs.map Prod.fst).filter fun z => decide (f z = x) := by
    rw [List.filter_map]
    congr 1
    exact List.filter_congr fun q m => by simp only [Function.comp_apply, hf q m]
  have card : L.card = (rs.filter fun q => decide (q.2 = x)).length := by
    rw [← List.length_map (f := Prod.fst), e, ← List.toFinset_card_of_nodup ((keyed_nodup hk).filter _), List.toFinset_filter]
    simp [L]
  have sorted : Keyed ((rs.filter fun q => decide (q.2 = x)).map Prod.fst) := by rw [e]; exact hk.filter _
  simp only [oneLayer, val_bind, val_filterL]
  by_cases h : L.card * ℓ ≤ c * m
  · have h' : (lenL (rs.filter fun q => decide (q.2 = x))).val * ℓ ≤ c * m := by rw [val_lenL, ← card]; exact h
    rw [ite_eq_left h, ite_eq_left h', val_mapL]
    refine ⟨sorted, fun p => ?_⟩
    rw [e]
    simp [L]
  · have h' : ¬ (lenL (rs.filter fun q => decide (q.2 = x))).val * ℓ ≤ c * m := by rw [val_lenL, ← card]; exact h
    rw [ite_eq_right h, ite_eq_right h', val_pure]
    simp

theorem oneLayer_cost (ℓ c m : ℕ) (rs : List (Point × ℕ)) (x : ℕ) : (oneLayer ℓ c m rs x).cost ≤ 3 * rs.length + 3 := by
  have : (rs.filter fun q => decide (q.2 = x)).length ≤ rs.length := List.length_filter_le _ _
  simp only [oneLayer, cost_bind, cost_filterL, cost_lenL, cost_ite, cost_mapL, cost_pure, val_filterL]
  split_ifs <;> omega

/-- What the contract says about one window. -/
def RoomOk (S : List Point) (l r : ℤ) (T c k : ℕ) (u : Option ℤ × Option ℤ) (xs : List ℕ) (d : WinData) : Prop :=
  d.win = mkWin k u ∧ d.pts = (mkWin k u).pts S l r ∧ d.vals.Pairwise (· < ·) ∧ (∀ v, v ∈ d.vals ↔ v ∈ d.pts.map Prod.snd) ∧
    d.layers.length = xs.length ∧ ∀ (q : ℕ) (ps : List Point), d.layers[q]? = some ps →
      ∃ x, xs[q]? = some x ∧ Keyed ps ∧ ∀ p, p ∈ ps ↔ p ∈ (mkWin k u).layer S l r T c x

theorem room_val (hS : Sorted S) (mem : ∀ z, z ∈ K ↔ z ∈ S) (hK : Keyed K) (inside : ∀ z ∈ S, l < z.1 ∧ z.1 ≤ r) (T c k : ℕ)
    (u : Option ℤ × Option ℤ) (xs : List ℕ) : RoomOk S l r T c k u xs (room (T * 2 ^ k) c k xs (u, keysOf K u)).val := by
  have memE : ∀ z, z ∈ keysOf K u ↔ z ∈ (mkWin k u).pts S l r := fun z => by
    simp only [keysOf, Win.pts, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, mem z]
    exact ⟨fun h => ⟨h.1, inside z h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have keyedE : Keyed (keysOf K u) := hK.filter _
  have sortedP : Sorted ((mkWin k u).pts S l r) := hS.filter _
  have pos := sort_pos sortedP memE (keyed_nodup keyedE) le_rfl
  have len : (keysOf K u).length = ((mkWin k u).pts S l r).length := by rw [← pos, msort_length]
  obtain ⟨d1, d2⟩ := distinct_val (rising_of_keyed keyedE)
  obtain ⟨r1, r2⟩ := ranks_val ((mkWin k u).pts S l r) [] .nil sortedP tails_nil
  have perm := msort_perm byKeyR (keysOf K u).length (ranks .nil ((mkWin k u).pts S l r)).val
  have perm' := perm.map Prod.fst
  rw [r1] at perm'
  have keyed : Keyed ((msort byKeyR (keysOf K u).length (ranks .nil ((mkWin k u).pts S l r)).val).1.map Prod.fst) := by
    refine keyed_of (List.pairwise_map.mpr ?_) (perm'.nodup_iff.mpr (nodup_of sortedP))
    refine KP.msort_pairwise byKeyR (fun a b c => byKey_trans a.1 b.1 c.1) (fun a b => byKey_total a.1 b.1) _ _ ?_
    rw [← List.length_map (f := Prod.fst), r1, len]
  simp only [room, val_bind, val_lenL, val_ofPair, val_traverseL, val_pure, pos]
  refine ⟨rfl, rfl, d1, fun v => ?_, by simp, fun q ps h => ?_⟩
  · rw [d2 v, List.mem_map, List.mem_map]
    exact exists_congr fun z => and_congr_left' (memE z)
  · rw [List.getElem?_map] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨x, hx, ?_⟩
    have := oneLayer_val (c := c) (ℓ := T * 2 ^ k) (m := (keysOf K u).length) (x := x) (f := (mkWin k u).rank S l r) keyed
      fun q m => r2 q (perm.mem_iff.mp m)
    rw [List.toFinset_eq_of_perm _ _ perm'] at this
    refine ⟨this.1, fun p => (this.2 p).trans ?_⟩
    rw [len]
    rfl

theorem room_cost (ℓ c k : ℕ) (xs : List ℕ) (u : Option ℤ × Option ℤ) (h : E.length ≤ N) :
    (room ℓ c k xs (u, E)).cost ≤ 41 * lg N * (xs.length + 1) * (E.length + 1) := by
  have h0 := two_le_lg N
  have c1 := msort_steps byPos E.length E h
  have l1 := msort_length byPos E.length E
  have c2 := distinct_cost E
  have c3 := ranks_cost (N := N) (msort byPos E.length E).1 [] .nil tails_nil (by simpa [l1] using h)
  have l2 : (ranks .nil (msort byPos E.length E).1).val.length = E.length := by
    have : ∀ (ps : List Point) (t : Ordnode ℤ), (ranks t ps).val.length = ps.length := by
      intro ps
      induction ps with
      | nil => intro t; rfl
      | cons p ps ih => intro t; simp [ranks, ih]
    rw [this, l1]
  have c4 := msort_steps (N := N) byKeyR E.length (ranks .nil (msort byPos E.length E).1).val (by rw [l2]; exact h)
  have l3 := msort_length byKeyR E.length (ranks .nil (msort byPos E.length E).1).val
  have c5 := cost_traverseL_le (oneLayer ℓ c E.length (msort byKeyR E.length (ranks .nil (msort byPos E.length E).1).val).1) xs (3 * E.length + 3)
    fun x _ => (oneLayer_cost _ _ _ _ x).trans (by rw [l3, l2])
  rw [l1] at c3
  rw [l2] at c4
  simp only [room, cost_bind, cost_lenL, val_lenL, val_ofPair, cost_ofPair, cost_pure, c2]
  have a1 : E.length + 1 ≤ lg N * (E.length + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have a2 : (3 * E.length + 3 + 1) * xs.length ≤ 4 * (lg N * (E.length + 1)) * xs.length := Nat.mul_le_mul_right _ (by omega)
  have a3 : 41 * lg N * (xs.length + 1) * (E.length + 1) = 41 * (lg N * (E.length + 1)) * xs.length + 41 * (lg N * (E.length + 1)) := by ring
  have a4 : 4 * (lg N * (E.length + 1)) * xs.length ≤ 41 * (lg N * (E.length + 1)) * xs.length := by gcongr; omega
  have a5 : lg N * (E.length + 1) = lg N * E.length + lg N := by ring
  have a6 : 4 * lg N * E.length = 4 * (lg N * E.length) := by ring
  have a7 : 27 * lg N * E.length = 27 * (lg N * E.length) := by ring
  rw [a3]
  rw [a6] at c1 c4
  rw [a7] at c3
  omega

end DynLIS.CubeOuter.O2
