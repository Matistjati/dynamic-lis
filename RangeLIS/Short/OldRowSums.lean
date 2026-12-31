import RangeLIS.Short.OldRowMath

/-!
# Old rows (lem:old-row), part 3: the sums over the blocks of a depth

**Paper (short proof):** `lem:old-row`, the paragraph behind case 1, and *Sum*.

`lev d a b`: the blocks of depth `d` below the block `(a, b)`.  `wt a b`: what a block pays: `osc_j(P)` in case 2, and in case 1 `osc_j(U)` twice (its trials, and the potential that it may create) and `osc_a(U) + osc_b(U)`.  Everything is written with variations, which are at least the oscillations.
-/

set_option autoImplicit false

namespace RangeLIS.Short.OldRow

open RangeLIS.Curve (vary)
open RangeLIS.Curve.High (osc First Best sumL sumL_nil sumL_cons sumL_append sumL_add sumL_le sumL_map sumL_filter sumL_sublist halves halves_sum halves_sub halves_pairwise)

/-- The blocks of depth `d`. -/
def lev : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, a, b => if b ≤ a + 1 then [] else [(a, b)]
  | d + 1, a, b => if b ≤ a + 1 then [] else lev d a ((a + b) / 2) ++ lev d ((a + b) / 2) b

/-- The middle request of a block. -/
abbrev mid (x : ℕ × ℕ) : ℕ := (x.1 + x.2) / 2

theorem lev_mem : ∀ (d a b : ℕ), ∀ x ∈ lev d a b, a ≤ x.1 ∧ x.1 + 1 < x.2 ∧ x.2 ≤ b
  | 0, a, b, x, hx => by
    unfold lev at hx
    split_ifs at hx with k
    · simp at hx
    · rw [List.mem_singleton.1 hx]; exact ⟨le_rfl, by dsimp only; omega, le_rfl⟩
  | d + 1, a, b, x, hx => by
    unfold lev at hx
    split_ifs at hx with k
    · simp at hx
    · rcases List.mem_append.1 hx with hx | hx
      · have := lev_mem d _ _ x hx; omega
      · have := lev_mem d _ _ x hx; omega

/-- "For the blocks of one depth the intervals form an ordered list." -/
theorem lev_ord : ∀ (d a b : ℕ), (lev d a b).Pairwise fun x y => x.2 ≤ y.1
  | 0, a, b => by unfold lev; split_ifs <;> simp
  | d + 1, a, b => by
    unfold lev
    split_ifs
    · simp
    · exact List.pairwise_append.2 ⟨lev_ord d _ _, lev_ord d _ _, fun x hx y hy => (lev_mem d _ _ x hx).2.2.trans (lev_mem d _ _ y hy).1⟩

variable {T : Data} {s q : ℕ → ℤ} {Θ : ℕ}

open Classical in
/-- What a block pays. -/
noncomputable def wt (T : Data) (s q : ℕ → ℤ) (a b : ℕ) : ℕ :=
  if Meets s q a b then vary (T.D a) (uL s q a) (uR s q b) + 2 * vary (T.D ((a + b) / 2)) (uL s q a) (uR s q b) + vary (T.D b) (uL s q a) (uR s q b)
  else vary (T.D ((a + b) / 2)) (s a) (s b)

/-- The sum of `wt` over `d` depths, along the recursion. -/
noncomputable def load (T : Data) (s q : ℕ → ℤ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d + 1, a, b => if b ≤ a + 1 then 0 else wt T s q a b + (load T s q d a ((a + b) / 2) + load T s q d ((a + b) / 2) b)

theorem load_small {d a b : ℕ} (h : b ≤ a + 1) : load T s q d a b = 0 := by cases d <;> simp [load, h]

theorem lev_small {d a b : ℕ} (h : b ≤ a + 1) : lev d a b = [] := by cases d <;> simp [lev, h]

/-- The same sum, depth by depth. -/
theorem load_eq : ∀ (d a b : ℕ), load T s q d a b = ∑ e ∈ Finset.range d, sumL (lev e a b) fun x => wt T s q x.1 x.2
  | 0, a, b => by simp [load]
  | d + 1, a, b => by
    rw [Finset.sum_range_succ']
    by_cases k : b ≤ a + 1
    · rw [load_small k, Finset.sum_eq_zero fun e _ => by rw [lev_small k, sumL_nil], lev_small k, sumL_nil]
    · have e : ∀ e, sumL (lev (e + 1) a b) (fun x => wt T s q x.1 x.2) = sumL (lev e a ((a + b) / 2)) (fun x => wt T s q x.1 x.2) + sumL (lev e ((a + b) / 2) b) fun x => wt T s q x.1 x.2 := fun e => by
        rw [show lev (e + 1) a b = lev e a ((a + b) / 2) ++ lev e ((a + b) / 2) b by rw [lev, if_neg k], sumL_append]
      simp only [e, Finset.sum_add_distrib]
      rw [load, if_neg k, load_eq d, load_eq d, show lev 0 a b = [(a, b)] by rw [lev, if_neg k], sumL_cons, sumL_nil]
      dsimp only
      omega

section
variable (h : T.Ok s q) (hB : Budget T Θ)
include h hB

/-- The budget for a list with places at both ends: the missing neighbours have no variation. -/
theorem Data.Ok.places {l : List (ℕ × ℕ)} (j : ℕ × ℕ → ℕ) (u v : ℕ × ℕ → ℤ) (hl : l.Pairwise fun x y => j x < j y ∧ v x ≤ u y)
    (ok : ∀ x ∈ l, j x ≤ T.len + 1 ∧ T.r0 ≤ u x ∧ u x ≤ v x ∧ v x ≤ T.r1) : sumL l (fun x => vary (T.D (j x)) (u x) (v x)) ≤ Θ := by
  have e : sumL l (fun x => vary (T.D (j x)) (u x) (v x)) = sumL (l.filter fun x => 1 ≤ j x ∧ j x ≤ T.len) fun x => vary (T.D (j x)) (u x) (v x) := by
    rw [sumL_filter]
    refine RangeLIS.Curve.High.sumL_congr fun x hx => ?_
    split_ifs with k
    · rfl
    · have := (ok x hx).1
      have : T.D (j x) = fun _ => 0 := by
        rcases Nat.eq_zero_or_pos (j x) with z | z
        · rw [z]; exact h.left.2.2
        · rw [show j x = T.len + 1 by omega]; exact h.right.2.2
      rw [this]
      exact RangeLIS.Curve.High.vary_flat (c := 0) fun _ _ _ => rfl
  rw [e]
  have := hB ((l.filter fun x => 1 ≤ j x ∧ j x ≤ T.len).map fun x => ⟨j x, u x, v x⟩) ⟨by
      rw [List.pairwise_map]; exact hl.sublist List.filter_sublist, fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      obtain ⟨x1, x2⟩ := List.mem_filter.1 hx
      exact ⟨of_decide_eq_true x2, (ok x x1).2⟩⟩
  rwa [sumL_map] at this

/-- "Look at three blocks `β < β' < β''` in case 1 … So the intervals `P ∪ Q` of every second block form an ordered list." -/
theorem Data.Ok.second {x y z : ℕ × ℕ} (y1 : y.1 < y.2) (z1 : z.1 < z.2) (z2 : z.2 ≤ T.len + 1) (xy : x.2 ≤ y.1) (yz : y.2 ≤ z.1) (m : Meets s q y.1 y.2) : uR s q x.2 ≤ uL s q z.1 := by
  have a1 := h.s_mono xy (by omega)
  have a2 := h.q_mono xy (by omega)
  have b1 := h.s_mono yz (by omega)
  have b2 := h.q_mono yz (by omega)
  have c1 := h.s_mono y1.le (by omega)
  have c2 := h.q_mono y1.le (by omega)
  unfold Meets at m
  unfold uR uL; omega

/-- **"The numbers of a depth have the sum `≤ 2Θ`"**, for each of the four terms of `wt`; with the blocks in case 2 at most `9Θ`. -/
theorem Data.Ok.depth_sum (d : ℕ) : sumL (lev d 0 (T.len + 1)) (fun x => wt T s q x.1 x.2) ≤ 9 * Θ := by
  classical
  set l := lev d 0 (T.len + 1) with hl
  have mem : ∀ x ∈ l, x.1 + 1 < x.2 ∧ x.2 ≤ T.len + 1 := fun x hx => (lev_mem d _ _ x hx).2
  have ord : l.Pairwise fun x y => x.2 ≤ y.1 := lev_ord d _ _
  -- the blocks in case 2
  have two : sumL (l.filter fun x => ¬Meets s q x.1 x.2) (fun x => vary (T.D (mid x)) (s x.1) (s x.2)) ≤ Θ := by
    refine h.places hB mid (fun x => s x.1) (fun x => s x.2) ?_ fun x hx => ?_
    · refine List.Pairwise.imp_of_mem (fun {x y} hx hy o => ?_) (ord.sublist List.filter_sublist)
      have := mem x (List.mem_filter.1 hx).1
      have := mem y (List.mem_filter.1 hy).1
      exact ⟨by simp only [mid]; omega, h.s_mono o (by omega)⟩
    · have := mem x (List.mem_filter.1 hx).1
      exact ⟨by simp only [mid]; omega, (h.s_rows (by omega)).1, h.s_mono (by omega) (by omega), (h.s_rows (by omega)).2⟩
  -- every second block in case 1
  have half : ∀ l' : List (ℕ × ℕ), l'.Sublist (l.filter fun x => Meets s q x.1 x.2) → (l'.Pairwise fun x z => x.2 ≤ z.1 ∧ uR s q x.2 ≤ uL s q z.1) → ∀ j : ℕ × ℕ → ℕ, (∀ x, x.1 < x.2 → x.1 ≤ j x ∧ j x ≤ x.2) → (∀ x y : ℕ × ℕ, x.1 + 1 < x.2 → y.1 + 1 < y.2 → x.2 ≤ y.1 → j x < j y) →
      sumL l' (fun x => vary (T.D (j x)) (uL s q x.1) (uR s q x.2)) ≤ Θ := fun l' s' o j j1 j2 => by
    have mem' : ∀ x ∈ l', x.1 + 1 < x.2 ∧ x.2 ≤ T.len + 1 := fun x hx => mem x (List.mem_filter.1 (s'.subset hx)).1
    refine h.places hB j (fun x => uL s q x.1) (fun x => uR s q x.2) ?_ fun x hx => ?_
    · exact List.Pairwise.imp_of_mem (fun {x y} hx hy o => ⟨j2 x y (mem' x hx).1 (mem' y hy).1 o.1, o.2⟩) o
    · have := mem' x hx
      have := j1 x (by omega)
      have a1 := h.s_rows (j := x.1) (by omega)
      have a2 := h.s_rows (j := x.2) (by omega)
      have a3 := h.q_rows (j := x.1) (by omega)
      have a4 := h.q_rows (j := x.2) (by omega)
      have := h.s_mono (j := x.1) (j' := x.2) (by omega) (by omega)
      unfold uL uR
      exact ⟨by omega, by omega, by omega, by omega⟩
  have hv := halves_pairwise (R := fun x z : ℕ × ℕ => x.2 ≤ z.1 ∧ uR s q x.2 ≤ uL s q z.1) (l.filter fun x => Meets s q x.1 x.2) fun x y z t => by
    have t' := (ord.sublist (t.trans List.filter_sublist))
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at t'
    have ty := List.mem_filter.1 (t.subset (by simp : y ∈ [x, y, z]))
    have tz := List.mem_filter.1 (t.subset (by simp : z ∈ [x, y, z]))
    have := mem y ty.1
    have := mem z tz.1
    exact ⟨t'.1.2, h.second hB (y := y) (by omega) (by omega) (by omega) t'.1.1 t'.2.1 (of_decide_eq_true ty.2)⟩
  have hs := halves_sub (l.filter fun x => Meets s q x.1 x.2)
  have one : ∀ j : ℕ × ℕ → ℕ, (∀ x, x.1 < x.2 → x.1 ≤ j x ∧ j x ≤ x.2) → (∀ x y : ℕ × ℕ, x.1 + 1 < x.2 → y.1 + 1 < y.2 → x.2 ≤ y.1 → j x < j y) →
      sumL (l.filter fun x => Meets s q x.1 x.2) (fun x => vary (T.D (j x)) (uL s q x.1) (uR s q x.2)) ≤ 2 * Θ := fun j j1 j2 => by
    rw [halves_sum]
    have := half _ hs.1 hv.1 j j1 j2
    have := half _ hs.2 hv.2 j j1 j2
    omega
  have a1 := one (fun x => x.1) (fun x _ => by omega) fun x y _ _ _ => by omega
  have a2 := one mid (fun x _ => by simp only [mid]; omega) fun x y _ _ _ => by simp only [mid]; omega
  have a3 := one (fun x => x.2) (fun x _ => by omega) fun x y _ _ _ => by omega
  have e : sumL l (fun x => wt T s q x.1 x.2) = sumL (l.filter fun x => Meets s q x.1 x.2) (fun x => vary (T.D x.1) (uL s q x.1) (uR s q x.2)) + 2 * sumL (l.filter fun x => Meets s q x.1 x.2) (fun x => vary (T.D (mid x)) (uL s q x.1) (uR s q x.2)) +
      sumL (l.filter fun x => Meets s q x.1 x.2) (fun x => vary (T.D x.2) (uL s q x.1) (uR s q x.2)) + sumL (l.filter fun x => ¬Meets s q x.1 x.2) (fun x => vary (T.D (mid x)) (s x.1) (s x.2)) := by
    rw [sumL_filter, sumL_filter, sumL_filter, sumL_filter, Nat.two_mul, ← sumL_add, ← sumL_add, ← sumL_add, ← sumL_add]
    refine RangeLIS.Curve.High.sumL_congr fun x _ => ?_
    unfold wt
    simp only [mid]
    split_ifs <;> omega
  omega

/-- **The sum over all depths.** -/
theorem Data.Ok.load_le (d : ℕ) : load T s q d 0 (T.len + 1) ≤ d * (9 * Θ) := by
  rw [load_eq]
  refine (Finset.sum_le_sum fun e _ => h.depth_sum hB e).trans ?_
  simp

end

end RangeLIS.Short.OldRow
