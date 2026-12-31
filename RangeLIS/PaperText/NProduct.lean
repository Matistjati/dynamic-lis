import RangeLIS.PaperText.DStripCount

/-! # app-strip, "Products": the kernel of two strips one after the other (lem:product)

`Sig N π s t` is the text's `Σ_π(s,t) = #{ξ > s : π(ξ) ≤ t}`, and `IsProduct N π' π'' π` its equation (product):
`Σ_π(s,t) = min_{0≤x≤N} (Σ_π'(s,x) + Σ_π''(x,t))` for all `s`, `t`. The program for it is `RangeLIS.ant` (`ant_correct`, `ant_cost`); `NProductRun.lean` states it for permutations. -/

set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Strip

open RangeLIS.PaperText Legs

/-- `Σ_π(s,t)`. -/
def Sig (N : ℕ) (π : ℕ → ℕ) (s t : ℕ) : ℕ := ((Finset.Ioc s N).filter fun ξ => π ξ ≤ t).card

/-- `π` is the product of `π'` and `π''`. -/
structure IsProduct (N : ℕ) (π' π'' π : ℕ → ℕ) : Prop where
  bij : Set.BijOn π (Set.Icc 1 N) (Set.Icc 1 N)
  le : ∀ s ≤ N, ∀ t ≤ N, ∀ x ≤ N, Sig N π s t ≤ Sig N π' s x + Sig N π'' x t
  eq : ∀ s ≤ N, ∀ t ≤ N, ∃ x ≤ N, Sig N π s t = Sig N π' s x + Sig N π'' x t

/-- A permutation has `t` steps `ξ` with `π(ξ) ≤ t`. -/
theorem sig_split {N : ℕ} {π : ℕ → ℕ} (h : Set.BijOn π (Set.Icc 1 N) (Set.Icc 1 N)) {s t : ℕ} (hs : s ≤ N) (ht : t ≤ N) :
    ((Finset.Icc 1 s).filter fun ξ => π ξ ≤ t).card + Sig N π s t = t := by
  have d : Disjoint ((Finset.Icc 1 s).filter fun ξ => π ξ ≤ t) ((Finset.Ioc s N).filter fun ξ => π ξ ≤ t) := by
    rw [Finset.disjoint_left]; intro x hx hy
    have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hx).1).2; have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hy).1).1; omega
  have u : ((Finset.Icc 1 s).filter fun ξ => π ξ ≤ t) ∪ ((Finset.Ioc s N).filter fun ξ => π ξ ≤ t) = (Finset.Icc 1 N).filter fun ξ => π ξ ≤ t := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
  unfold Sig
  rw [← Finset.card_union_of_disjoint d, u]
  have e : ((Finset.Icc 1 N).filter fun ξ => π ξ ≤ t).card = (Finset.Icc 1 t).card := by
    refine Finset.card_nbij' π (Function.invFunOn π (Set.Icc 1 N)) (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_) (fun y hy => ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.2 ⟨(h.mapsTo (Finset.mem_Icc.1 h1)).1, h2⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hy
      have hy' : y ∈ π '' Set.Icc 1 N := h.surjOn ⟨h1, h2.trans ht⟩
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (Function.invFunOn_mem hy'), by rw [Function.invFunOn_eq hy']; exact h2⟩)
    · exact h.injOn.leftInvOn_invFunOn (Finset.mem_Icc.1 (Finset.mem_filter.1 hx).1)
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hy
      exact Function.invFunOn_eq (h.surjOn ⟨h1, h2.trans ht⟩)
  rw [e, Nat.card_Icc]; omega

variable {M Y : ℕ} {A : Finset Pair} {Γ Γm Γ' : Staircase M Y} {π π' π'' : ℕ → ℕ}

/-- Equation (kernel) with `Σ_π`. -/
theorem kernel_sig (h : IsKernel A Γ Γ' π) {s t : ℕ} (hs : s ≤ M + Y) (ht : t ≤ M + Y) :
    KM A Γ Γ' s t = -(Γ s).2 - ((M : ℤ) - (Γ' t).1) + (t - Sig (M + Y) π s t) := by
  rw [h.eq s hs t ht]
  have := sig_split h.bij hs ht
  omega

theorem flat_pos {B : Finset Pair} {a b : Pair} (h1 : b.1 ≤ a.1) (h2 : a.2 ≤ b.2) : ch B a b = -(a.1 - b.1) := by
  rcases h1.eq_or_lt with e | e
  · rw [ch_empty_rect (fun c _ hc => by have := hc.1.1; have := hc.2.1; omega) ⟨e.ge, h2⟩]; omega
  · rw [ch_of_not_le (fun h' => by have := h'.1; omega)]; omega

theorem flat_key {B : Finset Pair} {a b : Pair} (h1 : b.2 ≤ a.2) (h2 : a.1 ≤ b.1) : ch B a b = -(a.2 - b.2) := by
  rcases h1.eq_or_lt with e | e
  · rw [ch_empty_rect (fun c _ hc => by have := hc.1.2; have := hc.2.2; omega) ⟨h2, e.ge⟩]; omega
  · rw [ch_of_not_le (fun h' => by have := h'.2; omega)]; omega

/-- "we need one `w ∈ Γ''` with equality". -/
theorem split_all (hA : PointSet M Y A) (h1 : StLe Γ Γm) (h2 : StLe Γm Γ') {s t : ℕ} (hs : s ≤ M + Y) (ht : t ≤ M + Y) :
    ∃ x ≤ M + Y, ch A (Γ s) (Γm x) + ch A (Γm x) (Γ' t) = ch A (Γ s) (Γ' t) := by
  have vu := Γ.vert hs; have vv := Γ'.vert ht
  have s1 := h1 s hs; have t1 := h2 t ht
  by_cases huv : Γ s ≤ Γ' t
  · -- for `u ≤ v` this is lem:cut-split
    have on : ¬ Under Γm (Γ' t) ∨ OnSt Γm (Γ' t) := by
      by_cases hu : Under Γm (Γ' t)
      · have := (under_iff_diag ht (Γ'.diag ht)).1 hu
        exact Or.inr ⟨t, ht, le_antisymm t1 this⟩
      · exact Or.inl hu
    obtain ⟨x, hx, -, -, e⟩ := split hA Γm vu vv huv ⟨s, hs, s1⟩ on
    exact ⟨x, hx, e⟩
  · -- not `v < u`
    have a1 := s1.1; have a2 := s1.2; have b1 := t1.1; have b2 := t1.2
    have c1 := (h1 t ht).1; have c2 := (h1 t ht).2
    have no : ¬ ((Γ' t).1 < (Γ s).1 ∧ (Γ' t).2 < (Γ s).2) := by
      rintro ⟨h3, h4⟩
      rcases le_total s t with h | h
      · have := (Γ.nw h ht).2; omega
      · have := (Γ.nw h hs).1; omega
    have one : (Γ' t).1 < (Γ s).1 ∧ (Γ s).2 ≤ (Γ' t).2 ∨ (Γ' t).2 < (Γ s).2 ∧ (Γ s).1 ≤ (Γ' t).1 := by
      by_contra hc
      apply huv
      constructor <;> omega
    rcases one with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · -- the highest vertex of `Γ''` with the position of `u`
      obtain ⟨η, ⟨e1, e2, e3, e4⟩, hη⟩ := walk_west Γm (j := (Γ s).1) (by have := vv.1; omega) vu.2.1
      have l1 : s ≤ η - 1 := by by_contra hc; have := (hη s hs).2 (by omega); omega
      have l2 : η ≤ t := (hη t ht).1 (by omega)
      have k1 := (Γm.nw l1 (by omega)).2; have k2 := (Γm.nw (show η - 1 ≤ t by omega) ht).2
      refine ⟨η - 1, by omega, ?_⟩
      rw [flat_pos (B := A) (a := Γ s) (b := Γm (η - 1)) (by omega) (by omega), flat_pos (B := A) (a := Γm (η - 1)) (b := Γ' t) (by omega) (by omega),
        flat_pos (B := A) (a := Γ s) (b := Γ' t) (by omega) h4]
      omega
    · obtain ⟨η, ⟨e1, e2, e3, e4⟩, hη⟩ := walk_north Γm (k := (Γ s).2) (by have := vv.2.2.1; omega) vu.2.2.2
      have l1 : η ≤ s := (hη s hs).1 (by omega)
      have l2 : t ≤ η := by by_contra hc; have := (hη t ht).2 (by omega); omega
      have k1 := (Γm.nw l1 hs).1; have k2 := (Γm.nw l2 e2).1
      refine ⟨η, e2, ?_⟩
      rw [flat_key (B := A) (a := Γ s) (b := Γm η) (by omega) (by omega), flat_key (B := A) (a := Γm η) (b := Γ' t) (by omega) (by omega),
        flat_key (B := A) (a := Γ s) (b := Γ' t) (by omega) h4]
      omega

/-- **lem:product.** `Γ ≤ Γ'' ≤ Γ'`: the permutation of all points between `Γ` and `Γ'` is the product of the one for the points under `Γ''` and the one for the points past `Γ''`.
(`B` and `C` are these two sets, given by their members.) -/
theorem lem_product {B C : Finset Pair} (hA : IsStrip Γ Γ' A) (h1 : StLe Γ Γm) (h2 : StLe Γm Γ') (hB : ∀ c, c ∈ B ↔ c ∈ A ∧ Under Γm c)
    (hC : ∀ c, c ∈ C ↔ c ∈ A ∧ ¬ Under Γm c) (k' : IsKernel B Γ Γm π') (k'' : IsKernel C Γm Γ' π'') (k : IsKernel A Γ Γ' π) :
    IsProduct (M + Y) π' π'' π := by
  have b1 : ∀ s x, x ≤ M + Y → KM B Γ Γm s x = ch A (Γ s) (Γm x) := fun s x hx => ch_congr fun c _ hc => by
    rw [hB]; exact ⟨fun h => h.1, fun h => ⟨h, x, hx, hc⟩⟩
  have c1 : ∀ x t, x ≤ M + Y → KM C Γm Γ' x t = ch A (Γm x) (Γ' t) := fun x t hx => ch_congr fun c hc _ => by
    rw [hC]; exact ⟨fun h => h.1, fun h => ⟨h, past_of_slt hx hc⟩⟩
  -- the three equations (kernel); the vertex `Γ''(x)` is on the diagonal `x - M`
  have key : ∀ s t x, s ≤ M + Y → t ≤ M + Y → x ≤ M + Y → ch A (Γ s) (Γm x) + ch A (Γm x) (Γ' t) - ch A (Γ s) (Γ' t) =
      Sig (M + Y) π s t - (Sig (M + Y) π' s x + Sig (M + Y) π'' x t) := by
    intro s t x hs ht hx
    have e1 := kernel_sig k' hs hx; have e2 := kernel_sig k'' hx ht; have e3 := kernel_sig k hs ht
    rw [b1 s x hx] at e1; rw [c1 x t hx] at e2
    have d := Γm.diag hx
    change ch A (Γ s) (Γ' t) = _ at e3
    omega
  refine ⟨k.bij, fun s hs t ht x hx => ?_, fun s hs t ht => ?_⟩
  · have := key s t x hs ht hx
    have := ch_join (P := A) hA.pts.injPos (Γ s) (Γm x) (Γ' t)
    omega
  · obtain ⟨x, hx, e⟩ := split_all hA.pts h1 h2 hs ht
    have := key s t x hs ht hx
    exact ⟨x, hx, by omega⟩

/-- "How many values change": the number of the steps `ξ ∈ (x,y]` with `π(ξ) ∈ [a,b]` is read from four values of `K`. -/
theorem halving_count (h : IsKernel A Γ Γ' π) {x y a b : ℕ} (hxy : x ≤ y) (hy : y ≤ M + Y) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ M + Y) :
    ((((Finset.Ioc x y).filter fun ξ => a ≤ π ξ ∧ π ξ ≤ b).card : ℕ) : ℤ) = KM A Γ Γ' y b + KM A Γ Γ' x (a - 1) - KM A Γ Γ' x b - KM A Γ Γ' y (a - 1) := by
  rw [h.eq y hy b hb, h.eq x (by omega) (a - 1) (by omega), h.eq x (by omega) b hb, h.eq y hy (a - 1) (by omega)]
  have cut : ∀ t, ((Finset.Icc 1 y).filter fun ξ => π ξ ≤ t).card = ((Finset.Icc 1 x).filter fun ξ => π ξ ≤ t).card + ((Finset.Ioc x y).filter fun ξ => π ξ ≤ t).card := by
    intro t
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
    · rw [Finset.disjoint_left]; intro z hz hz'
      have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hz).1).2; have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hz').1).1; omega
  have two : ((Finset.Ioc x y).filter fun ξ => π ξ ≤ b).card =
      ((Finset.Ioc x y).filter fun ξ => π ξ ≤ a - 1).card + ((Finset.Ioc x y).filter fun ξ => a ≤ π ξ ∧ π ξ ≤ b).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]; omega
    · rw [Finset.disjoint_left]; intro z hz hz'
      have := (Finset.mem_filter.1 hz).2; have := (Finset.mem_filter.1 hz').2.1; omega
  rw [cut b, cut (a - 1), two]
  push_cast
  ring

end RangeLIS.PaperText.Cube.Strip
