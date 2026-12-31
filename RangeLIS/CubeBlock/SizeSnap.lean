module

public import RangeLIS.CubeBlock.SizeStores

/-!
# The numbers of the static scores

`K4.build_nums`: for any sources and points with coordinates between `-C` and `C`, all numbers of the oracle are at most `B`, if `2 C + 2 ≤ B` and `(s + 2 m) (n + 2) ≤ B` for `s` sources and `m` points.
It is only read after its build.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K4

open WaveLIS CubeOuter RangeLIS RangeLIS.Steps

variable {B : ℤ}

theorem halves_nums {N : ℕ} (hN : (N : ℤ) ≤ B) : ∀ (H : Halves), (∀ x ∈ H.nums, |x| ≤ B) → H.Links N → Nums.halves B H
  | .nil, _, _ => trivial
  | .node m arr lo hi, h, ⟨h1, h2, h3, h4⟩ => by
    have tgt : ∀ {r : Ref}, Ref.To N r → ∀ t, r.1 = some t → (t : ℤ) ≤ B := fun h t e => le_trans (by exact_mod_cast h t e) hN
    refine ⟨le_trans (by exact_mod_cast h1) hN, fun c hc => ?_, halves_nums hN lo (fun x hx => h x ?_) h3, halves_nums hN hi (fun x hx => h x ?_) h4⟩
    · have m : ∀ x ∈ [c.val, c.lo.2, c.hi.2], |x| ≤ B := fun x hx => h x (by
        simp only [Halves.nums, List.mem_append, List.mem_flatMap]
        exact Or.inl ⟨c, by simpa using hc, hx⟩)
      exact ⟨m _ (by simp), ⟨tgt (h2 c hc).1, m _ (by simp)⟩, tgt (h2 c hc).2, m _ (by simp)⟩
    all_goals simp only [Halves.nums, List.mem_append]; simp [hx]

theorem snap_nums {N Y : ℤ} {S : Snap} (h : S.Box Y) (t : S.tree.In N) (hY : Y ≤ B) (hN : N ≤ B) (h2 : 2 ≤ B) (hs : (S.spots.size : ℤ) ≤ B) : Nums.snap B S := by
  obtain ⟨t1, ⟨m, t2, t3⟩, t4⟩ := t
  exact ⟨h.top.trans hY, fun p hp => ⟨(h.src p hp).1.trans hY, (h.src p hp).2.trans hY⟩, fun s hs => by
    obtain ⟨a, b, c, d⟩ := h.spots s hs; exact ⟨a.trans hY, b.trans hY, c.trans hY, by omega⟩, halves_nums (t2.trans hN) _ (fun x hx => (t1 x hx).trans hN) t3, t4.trans hN, hs⟩

/-- **A new oracle**, for any sources and points. -/
theorem build_nums {n : ℕ} {C : ℤ} {src Z : List Point} (hn : (n : ℤ) ≤ C) (hb : ∀ p ∈ src ++ Z, Nums.pt C p) (h1 : 2 * C + 2 ≤ B) (h2 : ((src.length + 2 * Z.length) * (n + 2) : ℕ) ≤ B) : Nums.snap B (build n src Z).val := by
  have two : 2 * n + 2 < 2 ^ (n + 2) := by have := Nat.lt_two_pow_self (n := n + 1); rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]; omega
  obtain ⟨b, s⟩ := build_box hn hb two
  have s' : ((build n src Z).val.spots.size : ℤ) ≤ B := le_trans (by exact_mod_cast s) h2
  have l : (src.length : ℤ) ≤ B := le_trans (by exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by omega))) h2
  exact snap_nums b (build_tree l s') h1 le_rfl (by omega) s'

end DynLIS.CubeBlock.K4
