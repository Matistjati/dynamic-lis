import RangeLIS.PaperText.EStart

/-!
# `E*.lean`, part 19: `lem:shared` (a section of an earlier version of the text, "A selector for many inputs"): inputs, `Δ`, and the claims of the proof

The answers and the time are in `ESharedMain.lean`, from the counted selector of the library, which is the same procedure.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

instance (F : Frame) (s : ℤ) : Decidable (F.Row s) := inferInstanceAs (Decidable (_ ∧ _))
instance (F : Frame) (z : ℤ) : Decidable (F.Col z) := inferInstanceAs (Decidable (_ ∧ _))
instance (F : Frame) (s z : ℤ) : Decidable (F.Feas s z) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- "Let the *inputs* `i = 1, …, K` have weights `ω_i(s)` for the rows `s ≥ l_i`, where `l_i` does not decrease with `i`. We demand the crossing condition also for inputs and rows" (`eq:inputs`). -/
structure Inputs (F : Frame) (K : ℤ) (l : ℤ → ℤ) (ω : ℤ → ℤ → ℤ) : Prop where
  mono : ∀ i i', 1 ≤ i → i ≤ i' → i' ≤ K → l i ≤ l i'
  cross : ∀ i i' s s', 1 ≤ i → i < i' → i' ≤ K → F.Row s → F.Row s' → l i' ≤ s → s < s' → ω i s' + ω i' s ≤ ω i s + ω i' s'

/-- "the difference between the largest and the smallest value of `σ(s,z) - σ(s+1,z)` for `z ≥ a(s+1)`" (`0` if there is no such column) -/
noncomputable def osc (F : Frame) (σ : ℤ → ℤ → ℤ) (s : ℤ) : ℕ :=
  (sSup {d | ∃ z z', F.Feas (s + 1) z ∧ F.Feas (s + 1) z' ∧ d = (σ s z - σ (s + 1) z) - (σ s z' - σ (s + 1) z')}).toNat

/-- `Δ`: "the sum, over all pairs of neighbouring rows `s, s+1`" -/
noncomputable def Delta (F : Frame) (σ : ℤ → ℤ → ℤ) : ℕ := ∑ s ∈ Finset.Ico F.r₀ F.r₁, osc F σ s

variable {F : Frame} {σ : ℤ → ℤ → ℤ} {K : ℤ} {l : ℤ → ℤ} {ω : ℤ → ℤ → ℤ} {x y t s z z' : ℤ}

/-- `osc` is an upper bound of all differences -/
theorem le_osc (h : F.Feas (s + 1) z) (h' : F.Feas (s + 1) z') : (σ s z - σ (s + 1) z) - (σ s z' - σ (s + 1) z') ≤ osc F σ s := by
  set D := {d | ∃ z z', F.Feas (s + 1) z ∧ F.Feas (s + 1) z' ∧ d = (σ s z - σ (s + 1) z) - (σ s z' - σ (s + 1) z')}
  have fin : D.Finite := by
    refine ((Finset.Icc F.c₀ F.c₁ ×ˢ Finset.Icc F.c₀ F.c₁).image fun q => (σ s q.1 - σ (s + 1) q.1) - (σ s q.2 - σ (s + 1) q.2)).finite_toSet.subset ?_
    rintro d ⟨u, v, hu, hv, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(u, v), Finset.mem_product.2 ⟨Finset.mem_Icc.2 hu.2.1, Finset.mem_Icc.2 hv.2.1⟩, rfl⟩)
  have := le_csSup fin.bddAbove (show _ ∈ D from ⟨z, z', h, h', rfl⟩)
  exact this.trans (Int.self_le_toNat _)

/-- … and it is attained: `osc` is the difference between the largest and the smallest value. -/
theorem osc_attained (hσ : F.Crossing σ) (hr : F.Row s) (h : ∃ z, F.Feas (s + 1) z) : ∃ z z', F.Feas (s + 1) z ∧ F.Feas (s + 1) z' ∧ (σ s z - σ (s + 1) z) - (σ s z' - σ (s + 1) z') = osc F σ s := by
  obtain ⟨v, hv⟩ := h
  have ne : (Finset.Icc (max (F.a (s + 1)) F.c₀) F.c₁).Nonempty := ⟨v, Finset.mem_Icc.2 ⟨max_le hv.2.2 hv.2.1.1, hv.2.1.2⟩⟩
  have mem : ∀ z, z ∈ Finset.Icc (max (F.a (s + 1)) F.c₀) F.c₁ ↔ F.Feas (s + 1) z := fun z => by
    rw [Finset.mem_Icc, max_le_iff]; exact ⟨fun q => ⟨hv.1, ⟨q.1.2, q.2⟩, q.1.1⟩, fun q => ⟨⟨q.2.2, q.2.1.1⟩, q.2.1.2⟩⟩
  have _ := hσ
  have _ := hr
  obtain ⟨z, hz, m1⟩ := Finset.exists_max_image _ (fun z => σ s z - σ (s + 1) z) ne
  obtain ⟨z', hz', m2⟩ := Finset.exists_min_image _ (fun z => σ s z - σ (s + 1) z) ne
  refine ⟨z, z', (mem z).1 hz, (mem z').1 hz', ?_⟩
  have g : IsGreatest {d | ∃ z z', F.Feas (s + 1) z ∧ F.Feas (s + 1) z' ∧ d = (σ s z - σ (s + 1) z) - (σ s z' - σ (s + 1) z')} ((σ s z - σ (s + 1) z) - (σ s z' - σ (s + 1) z')) := by
    refine ⟨⟨z, z', (mem z).1 hz, (mem z').1 hz', rfl⟩, ?_⟩
    rintro d ⟨u, w, hu, hw, rfl⟩
    have := m1 u ((mem u).2 hu)
    have := m2 w ((mem w).2 hw)
    omega
  have := m1 z' hz'
  rw [osc, g.csSup_eq, Int.toNat_of_nonneg (by omega)]

/-! ### The claims of the proof, for a node with the rows `[x,y]` and halves `[x,t]` and `[t+1,y]`

`(cut F x t).g (ω i) σ z` is the best value of input `i` in `[x,t]`. "We use it only for inputs with `l_i ≤ s₁` and for columns `z ≥ a(s₂)`, so that all its rows can be used": `l i ≤ x` and `F.Feas y z`. -/

theorem node_feas (hF : F.Mono) (hx : F.r₀ ≤ x) (hz : F.Feas y z) (hs : x ≤ s) (hsy : s ≤ y) : F.Feas s z := hz.down hF ⟨hx.trans hs, hsy.trans hz.1.2⟩ hsy

/-- "By `eq:inputs`, for fixed `z` there is a first input `θ_κ(z)` from which on the best value in `κ''` is at least the one in `κ'`": if this is so for `i`, then for all later inputs. -/
theorem first_input (hF : F.Mono) (hI : Inputs F K l ω) (hx : F.r₀ ≤ x) (hz : F.Feas y z) (h1 : x ≤ t) (h2 : t < y) {i i' : ℤ} (hi : 1 ≤ i) (hii : i ≤ i') (hK : i' ≤ K) (hl : l i' ≤ x)
    (h : (cut F x t).g (ω i) σ z ≤ (cut F (t + 1) y).g (ω i) σ z) : (cut F x t).g (ω i') σ z ≤ (cut F (t + 1) y).g (ω i') σ z := by
  rcases hii.eq_or_lt with rfl | hii
  · exact h
  have fe := fun s => node_feas (s := s) hF hx hz
  obtain ⟨u, hu⟩ := Frame.exists_best (cut_has h1 (fe x le_rfl (by omega))) (ω i') σ
  obtain ⟨v, hv⟩ := Frame.exists_best (cut_has (x := t + 1) (y := y) (by omega) (fe (t + 1) (by omega) (by omega))) (ω i) σ
  have cu := (cut_feas hx (by have := hz.1.2; omega)).1 hu.1
  have cv := (cut_feas (by omega) hz.1.2).1 hv.1
  have a1 := hI.cross i i' u v hi hii hK cu.1.1 cv.1.1 (hl.trans cu.2.1) (by omega)
  have a2 := Frame.le_g (ω := ω i) (σ := σ) hu.1
  have a3 := Frame.le_g (ω := ω i') (σ := σ) hv.1
  have a4 := hu.g_eq
  have a5 := hv.g_eq
  omega

/-- "The numbers `σ(s,z) - σ(s+1,z)` for neighbouring rows in `κ` do not increase with `z`, by `eq:crossing`. Their sum is `δ_κ(z) = σ(s₁,z) - σ(s₂,z)`. So if `δ_κ` is the same at two columns, then all of them
are the same" -/
theorem delta_same (hF : F.Mono) (hσ : F.Crossing σ) (hx : F.r₀ ≤ x) (hz : F.Feas y z) (hzz : z ≤ z') (hz' : F.Col z') (h : σ x z - σ y z = σ x z' - σ y z') {s s' : ℤ}
    (h1 : x ≤ s) (h2 : s ≤ s') (h3 : s' ≤ y) : σ s z - σ s' z = σ s z' - σ s' z' := by
  have fe := fun s => node_feas (s := s) hF hx hz
  have a1 := hσ.drop h1 hzz (fe x le_rfl (by omega)) (fe s h1 (by omega)) hz'
  have a2 := hσ.drop h2 hzz (fe s h1 (by omega)) (fe s' (by omega) h3) hz'
  have a3 := hσ.drop h3 hzz (fe s' (by omega) h3) hz hz'
  omega

/-- "… all comparisons between rows of `κ` have the same results for every input, and `θ_κ` is the same." -/
theorem theta_same (hF : F.Mono) (hσ : F.Crossing σ) (hx : F.r₀ ≤ x) (hz : F.Feas y z) (hzz : z ≤ z') (hz' : F.Col z') (h : σ x z - σ y z = σ x z' - σ y z') (h1 : x ≤ t) (h2 : t < y) (w : ℤ → ℤ) :
    (cut F x t).g w σ z ≤ (cut F (t + 1) y).g w σ z ↔ (cut F x t).g w σ z' ≤ (cut F (t + 1) y).g w σ z' := by
  have hx' : F.r₀ ≤ t + 1 := by omega
  have hy' : t ≤ F.r₁ := by have := hz.1.2; omega
  -- the best values of a part change by the same number
  have same : ∀ p q, x ≤ p → p ≤ q → q ≤ y → (cut F p q).g w σ z' = (cut F p q).g w σ z + (σ y z' - σ y z) := by
    intro p q k1 k2 k3
    have p1 : F.r₀ ≤ p := hx.trans k1
    have q1 : q ≤ F.r₁ := k3.trans hz.1.2
    obtain ⟨u, hu⟩ := Frame.exists_best (cut_has k2 (node_feas hF hx hz k1 (by omega))) w σ
    have cu := (cut_feas p1 q1).1 hu.1
    have : (cut F p q).Best w σ u z' := ⟨(cut_feas p1 q1).2 ⟨cu.1.later hzz hz', cu.2⟩, fun r hr => by
      have cr := (cut_feas p1 q1).1 hr
      have fr : (cut F p q).Feas r z := (cut_feas p1 q1).2 ⟨node_feas hF hx hz (by omega) (by omega), cr.2⟩
      have b := hu.2 r fr
      have d1 := delta_same hF hσ hx hz hzz hz' h (s := r) (s' := y) (by omega) (by omega) le_rfl
      have d2 := delta_same hF hσ hx hz hzz hz' h (s := u) (s' := y) (by omega) (by omega) le_rfl
      omega⟩
    have d2 := delta_same hF hσ hx hz hzz hz' h (s := u) (s' := y) (by omega) (by omega) le_rfl
    have := this.g_eq
    have := hu.g_eq
    omega
  rw [same x t le_rfl h1 (by omega), same (t + 1) y (by omega) (by omega) le_rfl]
  omega

/-- "So `θ_κ` has at most one piece more than `δ_κ` has drops": the columns of the node (from `a(s₂)` on) at which `δ_κ` differs from the column before are the only ones at which `θ_κ` can change, and there are
at most as many as the sum of the `osc` of the pairs of neighbours in the node. -/
theorem node_drops (hF : F.Mono) (hσ : F.Crossing σ) (hx : F.r₀ ≤ x) (hxy : x ≤ y) (hy : y ≤ F.r₁) :
    ((Finset.Icc F.c₀ F.c₁).filter fun z => F.Feas y (z - 1) ∧ σ x (z - 1) - σ y (z - 1) ≠ σ x z - σ y z).card ≤ ∑ s ∈ Finset.Ico x y, osc F σ s := by
  classical
  set D := (Finset.Icc F.c₀ F.c₁).filter fun z => F.Feas y (z - 1) ∧ σ x (z - 1) - σ y (z - 1) ≠ σ x z - σ y z
  rcases D.eq_empty_or_nonempty with e | ⟨d, hd⟩
  · rw [e]; exact Nat.zero_le _
  have hd := (Finset.mem_filter.1 hd).2.1
  have hc : F.Col F.c₁ := ⟨hd.2.1.1.trans hd.2.1.2, le_rfl⟩
  -- the first column of the node
  set z₀ := max (F.a y) F.c₀
  have f₀ : F.Feas y z₀ := ⟨hd.1, ⟨le_max_right _ _, max_le (hd.2.2.trans hd.2.1.2) hc.1⟩, le_max_left _ _⟩
  have ge : ∀ {z}, F.Feas y z → z₀ ≤ z := fun h => max_le h.2.2 h.2.1.1
  have anti : ∀ z z', z₀ ≤ z → z ≤ z' → z' ≤ F.c₁ → σ x z' - σ y z' ≤ σ x z - σ y z := fun z z' h1 h2 h3 => by
    have fz := f₀.later h1 ⟨f₀.2.1.1.trans h1, h2.trans h3⟩
    exact hσ.drop hxy h2 (node_feas hF hx fz le_rfl hxy) fz ⟨f₀.2.1.1.trans (h1.trans h2), h3⟩
  have c := drops_le anti f₀.2.1.2 (D := D) fun z hz => by
    obtain ⟨m, h1, h2⟩ := Finset.mem_filter.1 hz
    have := ge h1
    have l := (Finset.mem_Icc.1 m).2
    exact ⟨by omega, l, lt_of_le_of_ne (anti (z - 1) z this (by omega) l) (Ne.symm h2)⟩
  -- telescoping over the rows
  have tele : ∀ k : ℕ, x + k ≤ y → (σ x z₀ - σ (x + k) z₀) - (σ x F.c₁ - σ (x + k) F.c₁) ≤ ((∑ s ∈ Finset.Ico x (x + k), osc F σ s : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have := ih (by push_cast at hk ⊢; omega)
      have e : Finset.Ico x (x + ((k + 1 : ℕ) : ℤ)) = insert (x + k) (Finset.Ico x (x + k)) := by ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
      have fz : F.Feas (x + k + 1) z₀ := node_feas hF hx f₀ (by omega) (by push_cast at hk; omega)
      have o := le_osc (σ := σ) (s := x + k) fz (fz.later f₀.2.1.2 hc)
      rw [e, Finset.sum_insert (by simp), show x + ((k + 1 : ℕ) : ℤ) = x + k + 1 by push_cast; ring, Nat.cast_add]
      omega
  have := tele (y - x).toNat (by omega)
  rw [show x + ((y - x).toNat : ℤ) = y by omega] at this
  omega

/-- "… and on each level of the tree the drops add up to at most `Δ`": the nodes `k ∈ N` of a level have disjoint intervals of rows `[p k, q k]`. -/
theorem level_drops (hF : F.Mono) (hσ : F.Crossing σ) {ι : Type} (N : Finset ι) (p q : ι → ℤ) (hN : ∀ k ∈ N, F.r₀ ≤ p k ∧ p k ≤ q k ∧ q k ≤ F.r₁) (dis : ∀ k ∈ N, ∀ j ∈ N, k ≠ j → q k < p j ∨ q j < p k) :
    ∑ k ∈ N, ((Finset.Icc F.c₀ F.c₁).filter fun z => F.Feas (q k) (z - 1) ∧ σ (p k) (z - 1) - σ (q k) (z - 1) ≠ σ (p k) z - σ (q k) z).card ≤ Delta F σ := by
  classical
  refine (Finset.sum_le_sum fun k hk => node_drops hF hσ (hN k hk).1 (hN k hk).2.1 (hN k hk).2.2).trans ?_
  rw [← Finset.sum_biUnion fun k hk j hj hkj => Finset.disjoint_left.2 fun z a b => by
    rw [Finset.mem_Ico] at a b
    have := dis k hk j hj hkj; omega]
  refine Finset.sum_le_sum_of_subset fun z hz => ?_
  obtain ⟨k, hk, hz⟩ := Finset.mem_biUnion.1 hz
  rw [Finset.mem_Ico] at hz ⊢
  have := hN k hk; omega

end E
end RangeLIS.PaperText
