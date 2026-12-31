module

public import RangeLIS.Corridor.FrozenIdx

/-!
# Corridors, static structures: the answer of the selector

`swVisit_ok`: the visit returns the best score and the least best candidate among the candidates `p, …, q` of a node.
`splitBest_val`: `splitBest (splitBuild u v) x y lo hi` is the maximum of `T u x t + T v t y` over all numbers `t` from
`max lo x` to `min hi y` and the least maximiser among them. A candidate stands for the numbers from itself to the next
candidate; the first of these in the interval is the answer.
-/

@[expose] public section

namespace RangeLIS.Corridor

open Steps SqrtAlg

/-- `r` is the best score and the least best candidate in `L, …, R`, or `none` if that is empty. -/
def Best (g : ℕ → ℤ) (L R : ℕ) : Option (ℤ × ℕ) → Prop
  | none => R < L
  | some x => x.1 = g x.2 ∧ IsLeast g L R x.2

theorem swBetter_ok {g : ℕ → ℤ} {a b m p q : ℕ} (ham : a ≤ m) (hmb : m < b) : ∀ {r r' : Option (ℤ × ℕ)},
    Best g (max a p) (min m q) r → Best g (max (m + 1) p) (min b q) r' → Best g (max a p) (min b q) (swBetter r r')
  | none, none, h, h' => by
    simp only [Best, swBetter] at *; omega
  | none, some y, h, h' => by
    simp only [Best, swBetter] at *
    have := h'.2.1
    rw [show max a p = max (m + 1) p by omega]
    exact h'
  | some x, none, h, h' => by
    simp only [Best, swBetter] at *
    have := h.2.1
    rw [show min b q = min m q by omega]
    exact h
  | some x, some y, h, h' => by
    simp only [Best, swBetter] at *
    have h1 := h.2.1
    have h2 := h'.2.1
    have e1 : min m q = m := by omega
    have e2 : max (m + 1) p = m + 1 := by omega
    rw [e1] at h
    rw [e2] at h'
    have h3 := h.2.join h'.2
    rw [h.1, h'.1]
    split_ifs at h3 ⊢ with hc
    · exact ⟨h'.1, h3⟩
    · exact ⟨h.1, h3⟩

theorem swVisit_ok {cs : Array ℕ} {A B : Ker} {i j p q : ℕ} (hip : i ≤ p) : ∀ (t : SwTree) (a b : ℕ),
    SwOK (scoreF cs A B j) t a b →
    Best (scoreF cs A B j i) (max a p) (min b q) (swVisit cs A B i j p q t a b).val
  | .leaf, a, b, h => by
    obtain rfl : a = b := h
    simp only [swVisit, val_bind, val_ite, val_pure]
    split_ifs with hc
    · have e1 : max a p = a := by omega
      have e2 : min a q = a := by omega
      rw [e1, e2]
      exact ⟨rfl, ⟨le_rfl, le_rfl⟩, fun t h1 h2 => by rw [show t = a by omega], fun t h1 h2 => by simp only at h2; omega⟩
    · simp only [Best]; omega
  | .node cut l r, a, b, h => by
    have h0 := h
    obtain ⟨hab, hl, hr, -⟩ := h
    simp only [swVisit, val_bind, val_ite, val_pure]
    split_ifs with c1 c2
    · simp only [Best]; omega
    · rw [show max a p = a by omega, show min b q = b by omega]
      exact ⟨rfl, swArg_isLeast _ _ a b h0 i (by omega)⟩
    · exact swBetter_ok (by omega) (by omega) (swVisit_ok hip l _ _ hl) (swVisit_ok hip r _ _ hr)

/-! ### The selector -/

variable {u v : Word}

/-- What `splitBuild` returns: the candidates, and a right tree for every candidate as the end. -/
theorem splitBuild_ok (hu : IsTransfer (T u)) (hv : IsTransfer (T v)) :
    ∃ cs trees, (splitBuild u v).val = ⟨cs, (kerBuild u).val, (kerBuild v).val, trees⟩ ∧ Cand cs (u ++ v).length u v ∧
      ∀ j ≤ (u ++ v).length, SwOK (scoreF cs (kerBuild u).val (kerBuild v).val j) (trees.getD j .leaf) 0 (u ++ v).length := by
  have hc := cand_mk u v
  have h0 := swBuild_ok (mono_score hc hu 0) _ 0 (u ++ v).length le_rfl (Nat.zero_le _) le_rfl
  have h1 := swVersions_ok hc hu hv (u ++ v).length 0 _ (by omega) h0
  refine ⟨_, _, rfl, hc, fun j hj => ?_⟩
  simp only [val_appendL, val_lenL, val_ofPair, val_toArrayL]
  rw [getD_toList]
  rcases j with _ | j
  · exact h0
  · have := h1 j (by omega)
    rw [show 0 + 1 + j = j + 1 by omega] at this
    exact this

theorem IsLeast.opt_val {f : ℕ → ℤ} {lo hi z : ℕ} (h : IsLeast f lo hi z) : opt f lo hi = f z := by
  have hz : z ∈ Finset.Icc lo hi := Finset.mem_Icc.2 h.1
  unfold opt
  rw [dite_eq_left ⟨z, hz⟩]
  exact le_antisymm (Finset.sup'_le _ _ fun t ht => h.2.1 t (Finset.mem_Icc.1 ht).1 (Finset.mem_Icc.1 ht).2)
    (Finset.le_sup' f hz)

/-- From candidates to numbers: the first number of the interval that belongs to the least best candidate. -/
theorem lift_least {cs : Array ℕ} {M : ℕ} (hc : Cand cs M u v) {F g : ℕ → ℤ} {L R k : ℕ} (hLR : L ≤ R)
    (hF : ∀ t, F t = g (swRank cs t).val) (hg : ∀ k k', k ≤ M → k' ≤ M → cs.getD k 0 = cs.getD k' 0 → g k = g k')
    (h : IsLeast g (swRank cs L).val (swRank cs R).val k) :
    IsLeast F L R (max L (cs.getD k 0)) ∧ F (max L (cs.getD k 0)) = g k := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  obtain ⟨p1, p2⟩ := swRank_spec hc L
  obtain ⟨q1, q2⟩ := swRank_spec hc R
  have hkM : k ≤ M := h2.trans q1
  have hkR : cs.getD k 0 ≤ R := (q2 k hkM).2 h2
  have hz : F (max L (cs.getD k 0)) = g k := by
    rw [hF]
    rcases Nat.lt_or_ge L (cs.getD k 0) with hlt | hge
    · rw [Nat.max_eq_right hlt.le]
      obtain ⟨r1, r2⟩ := swRank_spec hc (cs.getD k 0)
      refine hg _ _ r1 hkM (le_antisymm ((r2 _ r1).2 le_rfl) (hc.mono _ _ ((r2 k hkM).1 le_rfl) r1))
    · rw [Nat.max_eq_left hge]
      congr 1
      have := (p2 k hkM).1 hge
      omega
  refine ⟨⟨⟨le_max_left _ _, max_le hLR hkR⟩, fun t ht ht' => ?_, fun t ht ht' => ?_⟩, hz⟩ <;> rw [hz, hF]
  · obtain ⟨r1, r2⟩ := swRank_spec hc t
    have a1 := (r2 _ p1).1 (((p2 _ p1).2 le_rfl).trans ht)
    have a2 := (q2 _ r1).1 (((r2 _ r1).2 le_rfl).trans ht')
    exact h3 _ a1 a2
  · obtain ⟨r1, r2⟩ := swRank_spec hc t
    have a1 := (r2 _ p1).1 (((p2 _ p1).2 le_rfl).trans ht)
    refine h4 _ a1 ?_
    have hn : ¬ cs.getD k 0 ≤ t := by omega
    rw [r2 k hkM] at hn
    omega

/-- **Correctness of the selector**, for words whose transfers are transfers. -/
theorem splitBest_val' (hu : IsTransfer (T u)) (hv : IsTransfer (T v)) {x y lo hi : ℕ} (h : max lo x ≤ min hi y) :
    (splitBest (splitBuild u v).val x y lo hi).val.1 = opt (fun t => T u x t + T v t y) (max lo x) (min hi y) ∧
      IsLeast (fun t => T u x t + T v t y) (max lo x) (min hi y) (splitBest (splitBuild u v).val x y lo hi).val.2 := by
  obtain ⟨cs, trees, he, hc, ht⟩ := splitBuild_ok hu hv
  rw [he]
  set M := (u ++ v).length
  have hi' := swRank_spec hc x
  have hj' := swRank_spec hc y
  have hL := swRank_spec hc (max lo x)
  have hR := swRank_spec hc (min hi y)
  have hF : ∀ t, T u x t + T v t y = scoreF cs (kerBuild u).val (kerBuild v).val (swRank cs y).val (swRank cs x).val
      (swRank cs t).val := fun t => by
    rw [scoreF_eq]
    congr 1
    · exact T_congr (fun a ha => hc.rank_iff x (.inl ha)) (fun a ha => hc.rank_iff t (.inl ha))
    · exact T_congr (fun a ha => hc.rank_iff t (.inr ha)) (fun a ha => hc.rank_iff y (.inr ha))
  have hv' := swVisit_ok (q := (swRank cs (min hi y)).val) ((hL.2 _ hi'.1).1 (((hi'.2 _ hi'.1).2 le_rfl).trans (le_max_right _ _)))
    (trees.getD (swRank cs y).val .leaf) 0 M (ht _ hj'.1)
  rw [Nat.zero_max, Nat.min_eq_right hR.1] at hv'
  have hsz : cs.size - 1 = M := by rw [hc.size]; rfl
  simp only [splitBest, val_bind, not_lt.2 h, ↓reduceIte, hsz]
  generalize (swVisit cs (kerBuild u).val (kerBuild v).val (swRank cs x).val (swRank cs y).val (swRank cs (max lo x)).val
    (swRank cs (min hi y)).val (trees.getD (swRank cs y).val .leaf) 0 M).val = r at hv' ⊢
  rcases r with _ | ⟨s, k⟩
  · have := (hR.2 _ hL.1).1 (((hL.2 _ hL.1).2 le_rfl).trans h)
    simp only [Best] at hv'
    omega
  · obtain ⟨h1, h2⟩ := lift_least hc h hF (fun k k' _ _ e => by rw [scoreF_eq, scoreF_eq, e]) hv'.2
    refine ⟨?_, h1⟩
    rw [IsLeast.opt_val h1]
    exact hv'.1.trans h2.symm

/-- **Correctness of the selector**: the value and the least maximiser among all numbers of the interval. -/
theorem splitBest_val (hT : TransferStmt) (hu : u.Nodup) (hv : v.Nodup) {x y lo hi : ℕ} (h : max lo x ≤ min hi y) :
    (splitBest (splitBuild u v).val x y lo hi).val.1 = opt (fun t => T u x t + T v t y) (max lo x) (min hi y) ∧
      IsLeast (fun t => T u x t + T v t y) (max lo x) (min hi y) (splitBest (splitBuild u v).val x y lo hi).val.2 :=
  splitBest_val' (hT u hu) (hT v hv) h

end RangeLIS.Corridor
