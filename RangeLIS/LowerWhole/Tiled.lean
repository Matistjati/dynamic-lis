module

public import RangeLIS.LowerWhole.Run

/-!
# Whole-array lower bound: the square matrix in tiles

* `tiles_mv`: the OR over the tiles in a row of the bits of their products is a bit of `M v`.
* `tiled_correct`: if every tile outputs the bits of its products, `tiled` outputs `M v`.
* `tiled_cost`: if every tile costs at most `T`, preprocessing included, `tiled` costs at most
  `X·Y·T` plus its own charges, for `X·Y` tiles.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer Finset

theorem nBlk_ge {n k : ℕ} (hk : 1 ≤ k) : n ≤ nBlk n k * k := by
  unfold nBlk
  have h := Nat.div_add_mod (n + k - 1) k
  have h2 := Nat.mod_lt (n + k - 1) (show 0 < k by omega)
  rw [Nat.mul_comm] at h
  omega

theorem div_lt_nBlk {n k i : ℕ} (hk : 1 ≤ k) (hi : i < n) : i / k < nBlk n k := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  exact lt_of_lt_of_le hi (nBlk_ge hk)

/-- The tiles as a `Grid` (`Band/Square.lean`). -/
def gridOf (n : ℕ) (z : Sizes) (hn : 1 ≤ n) : Grid where
  n := n
  C := z.c
  A := z.c
  B := z.b
  X := nBlk n z.c
  Y := nBlk n (z.c * z.b)
  np := by omega
  cp := by have := z.hc; omega
  ap := by have := z.hc; omega
  bp := by have := z.hb; omega
  rows := by exact_mod_cast nBlk_ge z.hc
  cols := by exact_mod_cast nBlk_ge (Nat.mul_pos z.hc z.hb)

section Tiles

variable (n : ℕ) (z : Sizes) (M : ℕ → ℕ → Bool) (v : ℕ → Bool)

theorem product_inM {i : ℕ} (hi : i < n) :
    Product n (inM n M) (inV v) ((i : ℤ) + 1) ↔
      (List.range n).any (fun j => M i j && v j) = true := by
  simp only [Product, inM, inV, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, hkn, ⟨-, hM⟩, hv⟩
    refine ⟨k.toNat - 1, by omega, ?_, hv⟩
    have e : ((i : ℤ) + 1).toNat - 1 = i := by omega
    rwa [e] at hM
  · rintro ⟨j, hj, hM, hv⟩
    have e : ((i : ℤ) + 1).toNat - 1 = i := by omega
    have e' : ((j : ℤ) + 1).toNat - 1 = j := by omega
    refine ⟨(j : ℤ) + 1, by omega, by omega, ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ?_⟩, ?_⟩
    · rwa [e, e']
    · rwa [e']

theorem tiles_mv (hn : 1 ≤ n) {i : ℕ} (hi : i < n) :
    (List.range (nBlk n (z.c * z.b))).any (fun y =>
        ((tileBlock n z M (i / z.c) y).answers (tileVec n z v y) z.c).getD (i % z.c) false) =
      (List.range n).any (fun j => M i j && v j) := by
  set g := gridOf n z hn
  have hc := z.hc
  apply Bool.eq_iff_iff.mpr
  rw [← product_inM n M v hi]
  have h := g.product_iff (inM n M) ((i : ℤ) + 1) [inV v] (t := 0) (by simp) (by omega)
    (by change (i : ℤ) + 1 ≤ n; omega)
  change _ ↔ Product n (inM n M) (inV v) ((i : ℤ) + 1) at h
  rw [← h, Grid.answer]
  have eY : ints 0 (g.Y - 1) = (List.range (nBlk n (z.c * z.b))).map (fun y : ℕ => (y : ℤ)) := by
    have : (g.Y - 1 + 1 - 0).toNat = nBlk n (z.c * z.b) := by
      change ((nBlk n (z.c * z.b) : ℤ) - 1 + 1 - 0).toNat = _
      omega
    unfold ints
    rw [this]
    exact List.map_congr_left (fun y _ => by omega)
  rw [eY, List.any_map]
  have eo : ∀ y : ℕ, g.observed (inM n M) y ((i : ℤ) + 1) [inV v] 0 =
      ((tileBlock n z M (i / z.c) y).answers (tileVec n z v y) z.c).getD (i % z.c) false := by
    intro y
    have e1 : tile g.C ((i : ℤ) + 1) = ((i / z.c : ℕ) : ℤ) := by
      change ((i : ℤ) + 1 - 1) / (z.c : ℤ) = _
      rw [add_sub_cancel_right]; push_cast; rfl
    have e2 : (localId g.C ((i : ℤ) + 1) - 1).toNat = i % z.c := by
      change (((i : ℤ) + 1 - 1) % (z.c : ℤ) + 1 - 1).toNat = _
      rw [add_sub_cancel_right, add_sub_cancel_right, ← Int.natCast_mod, Int.toNat_natCast]
    have e3 : g.C.toNat = z.c := Int.toNat_natCast _
    rw [Grid.observed, Grid.stream, e1, e2, e3, List.map_cons, List.getElem?_cons_zero,
      Option.getD_some, List.getD_eq_getElem?_getD]
    rfl
  rw [Bool.eq_iff_iff.mp (congrArg (List.any (List.range (nBlk n (z.c * z.b))))
    (funext fun y => (eo y).symm))]
  rfl

end Tiles

section Run

variable (kb : ℕ) (z : ℕ → Sizes) (T : TileAlg)

theorem tiled_out (n : ℕ) (f : ℕ → ℕ → (ℕ → Bool) → List Bool) :
    ∀ (vs : List (ℕ → Bool)) (S : ℕ → ℕ → T.State),
      (∀ x < nBlk n (z n).c, ∀ y < nBlk n ((z n).c * (z n).b),
        (T.runFrom (S x y) (vs.map (fun v => tileVec n (z n) v y))).1 = vs.map (f x y)) →
      ((tiled kb z T).runFrom (n, S) vs).1 = vs.map (fun v => (List.range n).map (fun i =>
        (List.range (nBlk n ((z n).c * (z n).b))).any
          (fun y => (f (i / (z n).c) y v).getD (i % (z n).c) false)))
  | [], _, _ => rfl
  | v :: vs, S, h => by
    have h1 : ∀ x < nBlk n (z n).c, ∀ y < nBlk n ((z n).c * (z n).b),
        (T.step (S x y) (tileVec n (z n) v y)).1.1 = f x y v ∧
        (T.runFrom (T.step (S x y) (tileVec n (z n) v y)).1.2
          (vs.map (fun v => tileVec n (z n) v y))).1 = vs.map (f x y) :=
      fun x hx y hy => List.cons_eq_cons.mp (h x hx y hy)
    have ih := tiled_out n f vs (fun x y => (T.step (S x y) (tileVec n (z n) v y)).1.2)
      (fun x hx y hy => (h1 x hx y hy).2)
    refine congrArg₂ List.cons ?_ ih
    refine List.map_congr_left (fun i hi => ?_)
    have hx := div_lt_nBlk (z n).hc (List.mem_range.mp hi)
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨y, hy, hb⟩; exact ⟨y, hy, by rw [← (h1 _ hx y hy).1]; exact hb⟩
    · rintro ⟨y, hy, hb⟩; exact ⟨y, hy, by rw [← (h1 _ hx y hy).1] at hb; exact hb⟩

/-- **Correctness of the tiling** at dimension `n`, for one matrix and one sequence of vectors. -/
theorem tiled_correct (n : ℕ) (hn : 1 ≤ n) (M : ℕ → ℕ → Bool) (vs : List (ℕ → Bool))
    (h : ∀ x < nBlk n (z n).c, ∀ y < nBlk n ((z n).c * (z n).b),
      (T.runFrom (T.pre (tileBlock n (z n) M x y)).1
        (vs.map (fun v => tileVec n (z n) v y))).1 =
        (vs.map (fun v => tileVec n (z n) v y)).map
          (fun v => (tileBlock n (z n) M x y).answers v (tileBlock n (z n) M x y).C.toNat)) :
    ((tiled kb z T).runFrom ((tiled kb z T).pre n M).1 vs).1 = vs.map (mv n M) := by
  have h' := tiled_out kb z T n
    (fun x y v => (tileBlock n (z n) M x y).answers (tileVec n (z n) v y) (z n).c) vs
    (fun x y => (T.pre (tileBlock n (z n) M x y)).1) (by
      intro x hx y hy
      rw [h x hx y hy, List.map_map]
      rfl)
  refine Eq.trans h' (List.map_congr_left (fun v _ => List.map_congr_left (fun i hi => ?_)))
  exact tiles_mv n (z n) M v hn (List.mem_range.mp hi)

theorem tiled_run_cost (n : ℕ) : ∀ (vs : List (ℕ → Bool)) (S : ℕ → ℕ → T.State),
    ((tiled kb z T).runFrom (n, S) vs).2 =
      (∑ x ∈ range (nBlk n (z n).c), ∑ y ∈ range (nBlk n ((z n).c * (z n).b)),
        (T.runFrom (S x y) (vs.map (fun v => tileVec n (z n) v y))).2) +
      vs.length * (kb * (((z n).c + 1) * (nBlk n (z n).c * nBlk n ((z n).c * (z n).b)) + n + 1))
  | [], S => by simp [OMvAlg.runFrom, TileAlg.runFrom]
  | v :: vs, S => by
    have ih := tiled_run_cost n vs (fun x y => (T.step (S x y) (tileVec n (z n) v y)).1.2)
    have e : ((tiled kb z T).runFrom (n, S) (v :: vs)).2 =
        ((∑ x ∈ range (nBlk n (z n).c), ∑ y ∈ range (nBlk n ((z n).c * (z n).b)),
          (T.step (S x y) (tileVec n (z n) v y)).2) +
          kb * (((z n).c + 1) * (nBlk n (z n).c * nBlk n ((z n).c * (z n).b)) + n + 1)) +
        ((tiled kb z T).runFrom (n, fun x y => (T.step (S x y) (tileVec n (z n) v y)).1.2) vs).2 :=
      rfl
    have e2 : (∑ x ∈ range (nBlk n (z n).c), ∑ y ∈ range (nBlk n ((z n).c * (z n).b)),
        (T.runFrom (S x y) ((v :: vs).map (fun v => tileVec n (z n) v y))).2) =
        (∑ x ∈ range (nBlk n (z n).c), ∑ y ∈ range (nBlk n ((z n).c * (z n).b)),
          (T.step (S x y) (tileVec n (z n) v y)).2) +
        (∑ x ∈ range (nBlk n (z n).c), ∑ y ∈ range (nBlk n ((z n).c * (z n).b)),
          (T.runFrom (T.step (S x y) (tileVec n (z n) v y)).1.2
            (vs.map (fun v => tileVec n (z n) v y))).2) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun x _ => ?_)
      rw [← sum_add_distrib]
      rfl
    rw [e, ih, e2, List.length_cons]
    ring

/-- **Cost of the tiling**, from a bound `K` for each tile. -/
theorem tiled_cost (n : ℕ) (M : ℕ → ℕ → Bool) (vs : List (ℕ → Bool)) (hvs : vs.length = n)
    (K : ℝ)
    (h : ∀ x y, ((T.pre (tileBlock n (z n) M x y)).2 : ℝ) +
      ((T.runFrom (T.pre (tileBlock n (z n) M x y)).1
        (vs.map (fun v => tileVec n (z n) v y))).2 : ℝ) ≤ K) :
    (((tiled kb z T).pre n M).2 : ℝ) +
        (((tiled kb z T).runFrom ((tiled kb z T).pre n M).1 vs).2 : ℝ) ≤
      (nBlk n (z n).c : ℝ) * nBlk n ((z n).c * (z n).b) * K +
        kb * ((n : ℝ) * n + (nBlk n (z n).c : ℝ) * nBlk n ((z n).c * (z n).b) + 1) +
        n * (kb * ((((z n).c : ℝ) + 1) *
          ((nBlk n (z n).c : ℝ) * nBlk n ((z n).c * (z n).b)) + n + 1)) := by
  have e1 : ((tiled kb z T).pre n M).2 =
      (∑ x ∈ range (nBlk n (z n).c), ∑ y ∈ range (nBlk n ((z n).c * (z n).b)),
        (T.pre (tileBlock n (z n) M x y)).2) +
      kb * (n * n + nBlk n (z n).c * nBlk n ((z n).c * (z n).b) + 1) := rfl
  have e2 := tiled_run_cost kb z T n vs (fun x y => (T.pre (tileBlock n (z n) M x y)).1)
  change ((tiled kb z T).runFrom ((tiled kb z T).pre n M).1 vs).2 = _ at e2
  rw [e1, e2, hvs]
  push_cast
  have hs : (∑ x ∈ range (nBlk n (z n).c), ∑ y ∈ range (nBlk n ((z n).c * (z n).b)),
      ((T.pre (tileBlock n (z n) M x y)).2 : ℝ)) +
      (∑ x ∈ range (nBlk n (z n).c), ∑ y ∈ range (nBlk n ((z n).c * (z n).b)),
        ((T.runFrom (T.pre (tileBlock n (z n) M x y)).1
          (vs.map (fun v => tileVec n (z n) v y))).2 : ℝ)) ≤
      (nBlk n (z n).c : ℝ) * nBlk n ((z n).c * (z n).b) * K := by
    rw [← sum_add_distrib]
    calc _ ≤ ∑ x ∈ range (nBlk n (z n).c), (nBlk n ((z n).c * (z n).b) : ℝ) * K := by
          refine sum_le_sum (fun x _ => ?_)
          rw [← sum_add_distrib]
          refine (sum_le_sum (fun y _ => h x y)).trans (le_of_eq ?_)
          rw [sum_const, card_range, nsmul_eq_mul]
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  linarith

end Run

end RangeLIS.Lower.Whole
