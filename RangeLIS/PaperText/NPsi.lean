import RangeLIS.PaperText.NProduct
import RangeLIS.PaperText.DPsiTree

/-! # app-strip, "All rows and columns at once": `Ψ` from a product of two permutations

`psiRow lam δ s t j` is the value of row `j` in `Ψ(s,t) = max_j (#{i ≤ j : λ_i ≤ s} - #{i ≤ j : δ_i > t})` (`DPsiTree.lean`). `eq_Psi` is the new equation (Psi), and `Psi_product` the
formula `Ψ(s,t) = t' - #{ξ > s' : π(ξ) ≤ t'}`. The programs are `KP.pBuild` and `KP.pQuery` (`pQuery_correct`), called by `K6.sideB` and `K6.sideQ`. -/

set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Strip

open RangeLIS.PaperText Legs

/-- `#{i ≤ q : a_i ≤ x}`. -/
def below (a : ℕ → ℕ) (q x : ℕ) : ℕ := ((Finset.Icc 1 q).filter fun i => a i ≤ x).card

theorem card_split (p : ℕ → Prop) [DecidablePred p] (j : ℕ) :
    ((Finset.Icc 1 j).filter p).card + ((Finset.Icc 1 j).filter fun i => ¬ p i).card = j := by
  rw [Finset.card_filter_add_card_filter_not, Nat.card_Icc]; omega

theorem card_cut (p : ℕ → Prop) [DecidablePred p] {j q : ℕ} (h : j ≤ q) :
    ((Finset.Icc 1 q).filter p).card = ((Finset.Icc 1 j).filter p).card + ((Finset.Ioc j q).filter p).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    by_cases hz : p z <;> simp only [hz, and_true, and_false, or_self] <;> omega
  · rw [Finset.disjoint_left]; intro z hz hz'
    have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hz).1).2; have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hz').1).1; omega

/-- "The first number is `j - #{i ≤ j : λ_i > s}`, and the second is `j - #{i : δ_i ≤ t} + #{i > j : δ_i ≤ t}`." So row `j` of `Ψ(s,t)` is
`#{i : δ_i ≤ t} - (#{i ≤ j : λ_i > s} + #{i > j : δ_i ≤ t})`: **equation (Psi)**. -/
theorem eq_Psi (lam δ : ℕ → ℕ) {q j : ℕ} (s t : ℕ) (hj : j ≤ q) : psiRow lam δ s t j =
    below δ q t - ((((Finset.Icc 1 j).filter fun i => s < lam i).card : ℕ) + (((Finset.Ioc j q).filter fun i => δ i ≤ t).card : ℕ) : ℤ) := by
  have h1 := card_split (fun i => lam i ≤ s) j
  have h2 := card_split (fun i => δ i ≤ t) j
  have h3 := card_cut (fun i => δ i ≤ t) hj
  simp only [not_le] at h1 h2
  unfold psiRow cnt cntGt below
  omega

variable {q : ℕ} {lam δ π' π'' π : ℕ → ℕ}

/-- `π'(ξ)` is the `ξ`-th index in an order by `λ`. -/
structure Lists (q : ℕ) (lam π' : ℕ → ℕ) : Prop where
  bij : Set.BijOn π' (Set.Icc 1 q) (Set.Icc 1 q)
  mono : ∀ ξ η, 1 ≤ ξ → ξ ≤ η → η ≤ q → lam (π' ξ) ≤ lam (π' η)

/-- `π''(i)` is the place of `i` in an order by `δ`. -/
structure Places (q : ℕ) (δ π'' : ℕ → ℕ) : Prop where
  bij : Set.BijOn π'' (Set.Icc 1 q) (Set.Icc 1 q)
  mono : ∀ i j, 1 ≤ i → i ≤ q → 1 ≤ j → j ≤ q → π'' i ≤ π'' j → δ i ≤ δ j

/-- An initial part of an order has as many elements as places. -/
theorem prefix_iff {p : ℕ → Prop} [DecidablePred p] (down : ∀ ξ η, 1 ≤ ξ → ξ ≤ η → η ≤ q → p η → p ξ) {ξ : ℕ} (h1 : 1 ≤ ξ) (h2 : ξ ≤ q) :
    p ξ ↔ ξ ≤ ((Finset.Icc 1 q).filter p).card := by
  constructor
  · intro h
    calc ξ = (Finset.Icc 1 ξ).card := by rw [Nat.card_Icc]; omega
      _ ≤ _ := Finset.card_le_card fun x hx => by
        obtain ⟨a, b⟩ := Finset.mem_Icc.1 hx
        exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨a, b.trans h2⟩, down x ξ a b h2 h⟩
  · intro h
    by_contra hn
    have : ((Finset.Icc 1 q).filter p).card ≤ (Finset.Icc 1 (ξ - 1)).card := Finset.card_le_card fun x hx => by
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hx
      obtain ⟨a1, a2⟩ := Finset.mem_Icc.1 a
      refine Finset.mem_Icc.2 ⟨a1, ?_⟩
      by_contra hc
      exact hn (down ξ x h1 (by omega) a2 b)
    rw [Nat.card_Icc] at this; omega

theorem card_perm {σ : ℕ → ℕ} (h : Set.BijOn σ (Set.Icc 1 q) (Set.Icc 1 q)) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.Icc 1 q).filter fun ξ => p (σ ξ)).card = ((Finset.Icc 1 q).filter p).card := by
  refine Finset.card_bij (fun ξ _ => σ ξ) (fun x hx => ?_) (fun x hx y hy e => ?_) (fun y hy => ?_)
  · obtain ⟨a, b⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (h.mapsTo (Finset.mem_Icc.1 a)), b⟩
  · exact h.injOn (Finset.mem_Icc.1 (Finset.mem_filter.1 hx).1) (Finset.mem_Icc.1 (Finset.mem_filter.1 hy).1) e
  · obtain ⟨a, b⟩ := Finset.mem_filter.1 hy
    obtain ⟨x, hx, rfl⟩ := h.surjOn (Finset.mem_Icc.1 a)
    exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 hx, b⟩, rfl⟩

/-- "`λ_i > s` if and only if `i` is not among the first `s'` indices of the first order": so `#{i ≤ j : λ_i > s} = Σ_π'(s',j)`. -/
theorem first_count (h : Lists q lam π') (s : ℕ) {j : ℕ} (hj : j ≤ q) :
    ((Finset.Icc 1 j).filter fun i => s < lam i).card = Sig q π' (below lam q s) j := by
  have e0 : below lam q s = ((Finset.Icc 1 q).filter fun ξ => lam (π' ξ) ≤ s).card := (card_perm h.bij fun i => lam i ≤ s).symm
  have e1 : ((Finset.Icc 1 j).filter fun i => s < lam i).card = ((Finset.Icc 1 q).filter fun i => s < lam i ∧ i ≤ j).card := by
    congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have e2 := card_perm h.bij fun i => s < lam i ∧ i ≤ j
  rw [e1, ← e2]
  unfold Sig
  congr 1; ext ξ
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  have key : 1 ≤ ξ → ξ ≤ q → (lam (π' ξ) ≤ s ↔ ξ ≤ below lam q s) := fun h1 h2 => by
    rw [e0]; exact prefix_iff (p := fun ξ => lam (π' ξ) ≤ s) (fun a b h1 h2 h3 h4 => (h.mono a b h1 h2 h3).trans h4) h1 h2
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩; have := key a b; exact ⟨⟨by omega, b⟩, d⟩
  · rintro ⟨⟨a, b⟩, d⟩; have := key (by omega) b; exact ⟨⟨by omega, b⟩, by omega, d⟩

/-- "`δ_i ≤ t` if and only if `π''(i) ≤ t'`": so `#{i > j : δ_i ≤ t} = Σ_π''(j,t')`. -/
theorem second_count (h : Places q δ π'') (t j : ℕ) : ((Finset.Ioc j q).filter fun i => δ i ≤ t).card = Sig q π'' j (below δ q t) := by
  unfold Sig
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  refine and_congr_right fun ⟨h1, h2⟩ => ?_
  -- the inverse order
  set σ := Function.invFunOn π'' (Set.Icc 1 q) with hσ
  have inv : ∀ x, 1 ≤ x → x ≤ q → (1 ≤ σ x ∧ σ x ≤ q) ∧ π'' (σ x) = x := fun x a b =>
    ⟨Function.invFunOn_mem (h.bij.surjOn ⟨a, b⟩), Function.invFunOn_eq (h.bij.surjOn ⟨a, b⟩)⟩
  have r := h.bij.mapsTo (show i ∈ Set.Icc 1 q from ⟨by omega, h2⟩)
  have back : σ (π'' i) = i := h.bij.injOn.leftInvOn_invFunOn ⟨by omega, h2⟩
  have hb : Set.BijOn σ (Set.Icc 1 q) (Set.Icc 1 q) := by
    refine ⟨fun x hx => (inv x hx.1 hx.2).1, fun x hx y hy e => ?_, fun y hy => ⟨π'' y, h.bij.mapsTo hy, h.bij.injOn.leftInvOn_invFunOn hy⟩⟩
    rw [← (inv x hx.1 hx.2).2, ← (inv y hy.1 hy.2).2, e]
  have p := prefix_iff (q := q) (p := fun x => δ (σ x) ≤ t) (fun a b h1 h2 h3 h4 => by
    refine le_trans (h.mono _ _ (inv a h1 (h2.trans h3)).1.1 (inv a h1 (h2.trans h3)).1.2 (inv b (h1.trans h2) h3).1.1 (inv b (h1.trans h2) h3).1.2 ?_) h4
    rw [(inv a h1 (h2.trans h3)).2, (inv b (h1.trans h2) h3).2]; exact h2) r.1 r.2
  rw [card_perm hb fun i => δ i ≤ t, back] at p
  exact p

/-- **`Ψ(s,t) = t' - #{ξ > s' : π(ξ) ≤ t'}`** for the product `π` of `π'` and `π''`, with `s' = #{i : λ_i ≤ s}` and `t' = #{i : δ_i ≤ t}`. -/
theorem Psi_product (h1 : Lists q lam π') (h2 : Places q δ π'') (h : IsProduct q π' π'' π) (s t : ℕ) :
    IsMax (Finset.range (q + 1)) (psiRow lam δ s t) ((below δ q t : ℤ) - Sig q π (below lam q s) (below δ q t)) := by
  have b : ∀ (a : ℕ → ℕ) x, below a q x ≤ q := fun a x => by
    have := Finset.card_filter_le (Finset.Icc 1 q) fun i => a i ≤ x
    rw [Nat.card_Icc] at this; unfold below; omega
  have row : ∀ j ≤ q, psiRow lam δ s t j = below δ q t - ((Sig q π' (below lam q s) j : ℤ) + Sig q π'' j (below δ q t)) := fun j hj => by
    rw [eq_Psi lam δ s t hj, first_count h1 s hj, second_count h2 t j]
  refine ⟨fun j hj => ?_, ?_⟩
  · have hj := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have := h.le _ (b lam s) _ (b δ t) j hj
    rw [row j hj]; omega
  · obtain ⟨j, hj, e⟩ := h.eq _ (b lam s) _ (b δ t)
    exact ⟨j, Finset.mem_range.2 (by omega), by rw [row j hj]; omega⟩

end RangeLIS.PaperText.Cube.Strip
