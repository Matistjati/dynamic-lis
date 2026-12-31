import RangeLIS.Short.OldRowSolve
import RangeLIS.Curve.LTextCost

/-!
# Old rows: **`lem_old_row`** (lem:old-row), word for word

**Paper (short proof):** `lem:old-row`.

"Let `F°_i` be an ordered family and `σ°` ordered scores, with a live maximum of lem:live for each `F°_i`.  Let `(i_j, z_j)`, `j = 1, …, ℓ`, be an ordered list of requests, and `H_j(s) = F°_{i_j}(s) + σ°(s, z_j)`, `K_j(s) = H_j(s) + D_j(s)` with integer functions `D_j`.  Let `s_j` be the least best row of `K_j`.  Suppose that the `s_j` do not decrease, and that intervals `I_j ∋ s_j` are given which form an ordered list, together with `D_j` on `I_j` by `ν_j` runs.  Then all `s_j` and all maxima `K_j(s_j)` are found in `≲ 1 + ℓ + ∑ ν_j + Θ` time, where `Θ` is the largest possible sum of variations of `D_j` on `U` over an ordered list of segments `{j} × U`."

In Lean the requests are the list `rs`, and `D j` belongs to `rs[j]` (from `0`).  Differences, all of them in the direction of a stronger theorem:
* "the `s_j` do not decrease" is no hypothesis: it follows from `s_j ∈ I_j` and the order of the intervals;
* only segments with **different** `j` count in `Θ`, and `Θ` may be any upper bound; the program does not get it ("the number `Θ` need not be known");
* `D_j` is a function on all rows for the statement; the program sees the runs on `I_j` only ("`D_j` is never read outside of `I_j`").

`n` bounds the numbers of rows and of requests and `Θ`; in the text all of them are polynomial in `n`, and there one takes a power of `n`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.OldRow

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve (full vary)
open RangeLIS.Curve.High (First Best sumL exists_first Rising.use)

variable {τ : Type}

/-- What is assumed of the list of requests. -/
structure Asked (rs : List Req) (D : ℕ → ℤ → ℤ) (F S : Mat) (r0 r1 c0 c1 i0 i1 : ℤ) (Θ : ℕ) : Prop where
  /-- "an ordered list of requests", and "intervals `I_j` … which form an ordered list" -/
  ord : rs.Pairwise fun R R' => R.i ≤ R'.i ∧ R.z ≤ R'.z ∧ R.hi ≤ R'.lo
  range : ∀ R ∈ rs, (i0 ≤ R.i ∧ R.i ≤ i1) ∧ (c0 ≤ R.z ∧ R.z ≤ c1) ∧ r0 ≤ R.lo ∧ R.hi ≤ r1
  /-- "`D_j` on `I_j` by `ν_j` runs" -/
  runs : ∀ j (h : j < rs.length), Splits (D j) rs[j].hi rs[j].lo rs[j].runs
  /-- "`I_j ∋ s_j`" -/
  mem : ∀ j (h : j < rs.length), ∀ x, First r0 r1 (fun x => F rs[j].i x + S x rs[j].z + D j x) x → rs[j].lo ≤ x ∧ x ≤ rs[j].hi
  /-- the bound `Θ` -/
  budget : ∀ l : List Piece1, l.Pairwise (fun x y => x.j < y.j ∧ x.hi ≤ y.lo) → (∀ x ∈ l, x.j < rs.length ∧ r0 ≤ x.lo ∧ x.lo ≤ x.hi ∧ x.hi ≤ r1) → sumL l (fun x => vary (D x.j) x.lo x.hi) ≤ Θ

/-- The places of part 1. -/
def dataOf (rs : List Req) (D : ℕ → ℤ → ℤ) (F S : Mat) (r0 r1 : ℤ) : Data where
  r0 := r0
  r1 := r1
  len := rs.length
  H j x := F (rq rs.toArray j).i x + S x (rq rs.toArray j).z
  D j x := if 1 ≤ j ∧ j ≤ rs.length then D (j - 1) x else 0
  lo j := (rq rs.toArray j).lo
  hi j := (rq rs.toArray j).hi

theorem rq_eq {rs : List Req} {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ rs.length) : rq rs.toArray j = rs[j - 1]'(by omega) := by
  simp [rq, Array.getD, show j - 1 < rs.length by omega]

section
variable {E : Old τ} {rs : List Req} {D : ℕ → ℤ → ℤ} {F S : Mat} {r0 r1 c0 c1 i0 i1 : ℤ} {I : ℤ → τ → (ℤ → ℤ) → Prop} {κ Θ L : ℕ}

theorem Asked.world (hE : E.Good r0 r1 c0 c1 i0 i1 F S I κ) (hr : r0 ≤ r1) (hF : Rising (full i0 i1 r0 r1) F) (hS : Rising (full r0 r1 c0 c1) S) (h : Asked rs D F S r0 r1 c0 c1 i0 i1 Θ) (hL : r1 - r0 ≤ 2 ^ L) :
    ∃ s q : ℕ → ℤ, World E rs.toArray (dataOf rs D F S r0 r1) s q c0 c1 i0 i1 F S I κ L ∧ Budget (dataOf rs D F S r0 r1) Θ := by
  set T := dataOf rs D F S r0 r1 with hT
  have gD : ∀ j, 1 ≤ j → j ≤ rs.length → T.D j = D (j - 1) := fun j a b => by funext x; exact if_pos ⟨a, b⟩
  have gm : ∀ j (a : 1 ≤ j) (b : j ≤ rs.length), rq rs.toArray j ∈ rs := fun j a b => by rw [rq_eq a b]; exact List.getElem_mem _
  have ex : ∀ (f : ℕ → ℤ → ℤ) (j : ℕ), ∃ x, (j = 0 → x = r0) ∧ (j = rs.length + 1 → x = r1) ∧ (1 ≤ j → j ≤ rs.length → First r0 r1 (f j) x) := fun f j => by
    obtain ⟨x, hx⟩ := exists_first hr (f j)
    rcases Nat.eq_zero_or_pos j with z | z
    · exact ⟨r0, fun _ => rfl, fun _ => by omega, fun _ => by omega⟩
    · rcases Nat.lt_or_ge rs.length j with y | y
      · exact ⟨r1, fun _ => by omega, fun _ => rfl, fun _ _ => by omega⟩
      · exact ⟨x, fun _ => by omega, fun _ => by omega, fun _ _ => hx⟩
  choose s s0 s1 s2 using ex T.K
  choose q q0 q1 q2 using ex T.H
  have pw : ∀ j j', 1 ≤ j → j < j' → j' ≤ rs.length → (rq rs.toArray j).i ≤ (rq rs.toArray j').i ∧ (rq rs.toArray j).z ≤ (rq rs.toArray j').z ∧ (rq rs.toArray j).hi ≤ (rq rs.toArray j').lo := fun j j' a b d => by
    rw [rq_eq a (by omega), rq_eq (by omega) d]
    exact List.pairwise_iff_getElem.1 h.ord (j - 1) (j' - 1) (by omega) (by omega) (by omega)
  refine ⟨s, q, ⟨hE, ⟨hr, fun j j' x y a b d x1 x2 x3 => ?_, fun j a b => (h.range _ (gm j a b)).2.2, fun j a b => ?_, fun j j' a b d => (pw j j' a b d).2.2, fun j a b => s2 j a b, fun j a b => q2 j a b,
    ⟨s0 0 rfl, q0 0 rfl, by funext x; simp [hT, dataOf]⟩, ⟨s1 _ rfl, q1 _ rfl, by funext x; simp [hT, dataOf]⟩⟩,
    fun j a b => ⟨(h.range _ (gm j a b)).1, (h.range _ (gm j a b)).2.1, fun _ => rfl, rfl, rfl, ?_⟩, hL⟩, fun l hl => ?_⟩
  · have r := (h.range _ (gm j a (by have : j' ≤ rs.length := d; omega)))
    have r' := (h.range _ (gm j' (by omega) d))
    have o : (rq rs.toArray j).i ≤ (rq rs.toArray j').i ∧ (rq rs.toArray j).z ≤ (rq rs.toArray j').z := by
      rcases b.eq_or_lt with rfl | b
      · exact ⟨le_rfl, le_rfl⟩
      · exact ⟨(pw j j' a b d).1, (pw j j' a b d).2.1⟩
    have u := Rising.use hF r.1.1 o.1 r'.1.2 x1 x2 x3
    have v := Rising.use hS x1 x2 x3 r.2.1.1 o.2 r'.2.1.2
    show F _ x + S x _ - (F _ x + S x _) ≤ F _ y + S y _ - (F _ y + S y _)
    omega
  · have m := h.mem (j - 1) (by have : j ≤ rs.length := b; omega) (s j) (by
      have := s2 j a b
      rw [← rq_eq a b, ← gD j a b]; exact this)
    rw [← rq_eq a b] at m; exact m
  · have := h.runs (j - 1) (by have : j ≤ rs.length := b; omega)
    rw [← rq_eq a b] at this
    rw [gD j a b]; exact this
  · have := h.budget (l.map fun x => ⟨x.j - 1, x.lo, x.hi⟩) (by
      rw [List.pairwise_map]
      exact List.Pairwise.imp_of_mem (fun {x y} hx hy o => ⟨by have := (hl.2 x hx).1.1; have := o.1; dsimp only; omega, o.2⟩) hl.1) (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      have := hl.2 x hx
      exact ⟨by have : x.j ≤ rs.length := this.1.2; have := (hl.2 x hx).1.1; dsimp only; omega, this.2⟩)
    rw [Curve.High.sumL_map] at this
    refine le_trans (le_of_eq (Curve.High.sumL_congr fun x hx => ?_)) this
    rw [gD x.j (hl.2 x hx).1.1 (hl.2 x hx).1.2]

/-- The places `1 … ℓ` are the list. -/
theorem sum_own (hB : Budget (dataOf rs D F S r0 r1) Θ) {s q : ℕ → ℤ} (ok : (dataOf rs D F S r0 r1).Ok s q) :
    ∑ j ∈ Finset.Ioo 0 (rs.length + 1), own rs.toArray (dataOf rs D F S r0 r1) j ≤ rs.length + (rs.map fun R => R.runs.length).sum + Θ := by
  set T := dataOf rs D F S r0 r1 with hT
  have e : ∀ f : ℕ → ℕ, ∑ j ∈ Finset.Ioo 0 (rs.length + 1), f j = sumL (List.range' 1 rs.length) f := fun f => by
    rw [sumL, ← List.sum_toFinset f (List.nodup_range' (step := 1))]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp only [Finset.mem_Ioo, List.mem_toFinset, List.mem_range'_1]; omega
  rw [e]
  unfold own
  rw [Curve.High.sumL_add, Curve.High.sumL_add, Curve.High.sumL_const, List.length_range', Nat.mul_one]
  have a : sumL (List.range' 1 rs.length) (fun j => (rq rs.toArray j).runs.length) = (rs.map fun R => R.runs.length).sum := by
    unfold sumL
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have : i < rs.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
    rw [rq_eq (by omega) (by omega)]
    simp only [show 1 + i - 1 = i by omega]
  have b := hB ((List.range' 1 rs.length).map fun j => ⟨j, T.lo j, T.hi j⟩) ⟨by
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {x y} hx hy o => ⟨o, ?_⟩) (List.pairwise_lt_range' (s := 1) (n := rs.length))
      have := List.mem_range'_1.1 hx; have := List.mem_range'_1.1 hy
      exact ok.ord x y (by omega) o (by show y ≤ rs.length; omega), fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      have := List.mem_range'_1.1 hx
      have l : x ≤ T.len := by show x ≤ rs.length; omega
      have m := ok.mem x (by omega) l
      exact ⟨⟨show 1 ≤ x by omega, l⟩, (ok.inside x (by omega) l).1, m.1.trans m.2, (ok.inside x (by omega) l).2⟩⟩
  rw [Curve.High.sumL_map] at b
  dsimp only at b
  omega

/-- **lem:old-row, with explicit numbers.** -/
theorem old_row (hE : E.Good r0 r1 c0 c1 i0 i1 F S I κ) (hr : r0 ≤ r1) (hF : Rising (full i0 i1 r0 r1) F) (hS : Rising (full r0 r1 c0 c1) S) (h : Asked rs D F S r0 r1 c0 c1 i0 i1 Θ)
    (h1 : r1 - r0 ≤ 2 ^ L) (h2 : rs.length + 1 ≤ 2 ^ L) (h3 : 18 * L * Θ + 1 < 2 ^ L) :
    let r := oldRows E r0 r1 c0 c1 L rs
    r.val.length = rs.length ∧
      (∀ j (h : j < rs.length), ∃ x, r.val[j]? = some (x, F rs[j].i x + S x rs[j].z + D j x) ∧ First r0 r1 (fun x => F rs[j].i x + S x rs[j].z + D j x) x) ∧
      r.cost ≤ fac κ L * (rs.length + (rs.map fun R => R.runs.length).sum + Θ + L * (L * (9 * Θ))) + rs.length + 2 := by
  obtain ⟨s, q, W, hB⟩ := h.world hE hr hF hS h1
  have ld := W.ok.load_le hB L
  have sp := W.solve_spec L 0 (rs.length + 1) none 0 [] (by omega) le_rfl (by omega) (by
    refine ⟨?_, ?_⟩
    · rw [W.ok.left.2.1, show s (rs.length + 1) = r1 from W.ok.right.1]; exact hr
    · rw [W.ok.left.1, show q (rs.length + 1) = r1 from W.ok.right.2.1]; exact hr) (by
    have : L * (9 * Θ) * 2 = 18 * L * Θ := by ring
    have : load (dataOf rs D F S r0 r1) s q L 0 (rs.length + 1) ≤ L * (9 * Θ) := ld
    omega)
  have n1 : sepAt rs.toArray (dataOf rs D F S r0 r1) s q 0 = none := by rw [sepAt, if_neg (by omega)]
  have n2 : sepAt rs.toArray (dataOf rs D F S r0 r1) s q (rs.length + 1) = none := by rw [sepAt, if_neg (by simp only [dataOf]; omega)]
  rw [n1, n2] at sp
  obtain ⟨v, c⟩ := sp
  have e : oldRows E r0 r1 c0 c1 L rs = (do let A ← toArrayL rs; solve E r0 r1 c0 c1 L A L 0 (A.size + 1) none none none []) := rfl
  dsimp only
  rw [e]
  simp only [val_bind, cost_bind, val_toArrayL, cost_toArrayL, List.size_toArray]
  rw [show solve E r0 r1 c0 c1 L rs.toArray L 0 (rs.length + 1) none none none [] = solve E (dataOf rs D F S r0 r1).r0 (dataOf rs D F S r0 r1).r1 c0 c1 L rs.toArray L 0 (rs.length + 1) none none none [] from rfl, v]
  refine ⟨by simp, fun j hj => ⟨s (j + 1), ?_, ?_⟩, ?_⟩
  · simp only [List.append_nil, Nat.zero_add, Nat.add_sub_cancel, Nat.sub_zero, List.getElem?_map, List.getElem?_range' (show j < rs.length from hj), Option.map_some, Nat.one_mul]
    rw [show 1 + j = j + 1 by omega, ans, Data.K]
    have a : (dataOf rs D F S r0 r1).D (j + 1) = D j := by funext x; exact if_pos (by omega)
    rw [a]
    simp only [dataOf, rq_eq (rs := rs) (j := j + 1) (by omega) (by omega), Nat.add_sub_cancel]
  · have := W.ok.new (j + 1) (by omega) (show j + 1 ≤ rs.length by omega)
    have a : (dataOf rs D F S r0 r1).K (j + 1) = fun x => F rs[j].i x + S x rs[j].z + D j x := by
      funext x
      rw [Data.K, show (dataOf rs D F S r0 r1).D (j + 1) x = D j x from if_pos (by omega)]
      simp only [dataOf, rq_eq (rs := rs) (j := j + 1) (by omega) (by omega), Nat.add_sub_cancel]
    rwa [a] at this
  · have o := sum_own hB W.ok
    have ld : load (dataOf rs D F S r0 r1) s q L 0 (rs.length + 1) ≤ L * (9 * Θ) := ld
    have m := Nat.mul_le_mul_left (fac κ L) (Nat.add_le_add (Nat.add_le_add o (le_refl (L * 0))) (Nat.mul_le_mul_left L ld))
    simp only [Nat.mul_zero, Nat.add_zero] at m c
    omega

end

end RangeLIS.Short.OldRow
