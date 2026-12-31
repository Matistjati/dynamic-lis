import RangeLIS.Machine.BelowStartOwn

/-!
# Start of the n^(4/9) structure: search trees

The same as `CubeSafeTree.lean` in another namespace, with `push_low`, `push_safe` of `CubeSafeCut.lean`. They are repeated here, because those files import the program for n^(1/3).
The trees hold the tails of a scan. All that is needed is that the tree is valid and that four times its number of elements fits.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowStart

open Ordnode Steps SqrtAlg DynLIS DynLIS.CubeOuter
open C.RangeLIS C.RangeLIS.SqrtAlg

variable {σ : Setting} {N : ℕ}

namespace TreeSafe

variable {α : Type}

theorem fit (h : 4 * N + 4 ≤ 2 ^ (σ.L - 1)) (a : ℕ) (ha : a ≤ 4 * N + 4) : σ.fits a = true := σ.small _ (by rw [Int.natAbs_natCast]; omega)

/-- The sizes are right, and at most `N`. -/
def Low (N : ℕ) (t : Ordnode α) : Prop := t.Sized ∧ t.size ≤ N

macro "sizes" : tactic => `(tactic| (
  intros
  simp only [id] at *
  subst_vars
  simp only [Low, Sized, Ordnode.ratio, Ordnode.delta, Ordnode.size] at *
  refine fit (N := _) (by assumption) _ ?_
  omega))

theorem balanceL_safe {l r : Ordnode α} {x : α} (h : 4 * N + 4 ≤ 2 ^ (σ.L - 1)) (hl : l.Sized) (hr : r.Sized) (hs : l.size + r.size ≤ N) : C.Ordnode.balanceL.Safe σ α l x r := by
  have hl : Low N l := ⟨hl, by omega⟩
  have hr : Low N r := ⟨hr, by omega⟩
  unfold C.Ordnode.balanceL.Safe
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> sizes

theorem balanceR_safe {l r : Ordnode α} {x : α} (h : 4 * N + 4 ≤ 2 ^ (σ.L - 1)) (hl : l.Sized) (hr : r.Sized) (hs : l.size + r.size ≤ N) : C.Ordnode.balanceR.Safe σ α l x r := by
  have hl : Low N l := ⟨hl, by omega⟩
  have hr : Low N r := ⟨hr, by omega⟩
  unfold C.Ordnode.balanceR.Safe
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> sizes

/-! ### Insertion -/

/-- The key may be inserted between the bounds of the tree. -/
def Ok (N : ℕ) (x : ℤ) (t : Ordnode ℤ) : Prop := ∃ o₁ o₂, Valid' o₁ t o₂ ∧ Bounded nil o₁ (x : WithTop ℤ) ∧ Bounded nil (x : WithBot ℤ) o₂ ∧ t.size + 1 ≤ N

theorem insertS_low {x : ℤ} {t : Ordnode ℤ} (h : Ok N x t) : (insertS x t).val.Sized ∧ (insertS x t).val.size ≤ t.size + 1 := by
  obtain ⟨o₁, o₂, h1, h2, h3, h4⟩ := h
  rw [insertS_eq, Steps.val_ofPair, insertC_fst, insert_eq_insertWith]
  obtain ⟨h5, h6⟩ := insertWith.valid_aux (fun _ => x) x (fun _ _ => ⟨le_rfl, le_rfl⟩) h1 h2 h3
  have := raised_iff.1 h6
  exact ⟨h5.sz, by omega⟩

theorem insertS_safe (h : 4 * N + 4 ≤ 2 ^ (σ.L - 1)) {x : ℤ} {t : Ordnode ℤ} (ht : Ok N x t) : insertS.Safe σ x t := by
  refine ⟨Ok N, ht, fun x a h1 => ?_⟩
  have left : ∀ {s l y r}, a = node s l y r → x < y → Ok N x l := by
    rintro s l y r rfl xy
    obtain ⟨o₁, o₂, h1, h2, h3, h4⟩ := h1
    have := h1.sz.1
    exact ⟨o₁, y, h1.left, h2, xy, by simp only [size_node] at h4; omega⟩
  have right : ∀ {s l y r}, a = node s l y r → y < x → Ok N x r := by
    rintro s l y r rfl xy
    obtain ⟨o₁, o₂, h1, h2, h3, h4⟩ := h1
    have := h1.sz.1
    exact ⟨y, o₂, h1.right, xy, h3, by simp only [size_node] at h4; omega⟩
  have parts : ∀ {s l y r}, a = node s l y r → l.Sized ∧ r.Sized ∧ l.size + r.size + 2 ≤ N := by
    rintro s l y r rfl
    obtain ⟨o₁, o₂, h1, h2, h3, h4⟩ := h1
    have := h1.sz.1
    simp only [size_node] at h4
    exact ⟨h1.sz.2.1, h1.sz.2.2, by omega⟩
  refine ⟨fun _ _ _ _ e xy => left e xy, ?_, fun _ _ _ _ e _ xy => right e xy, ?_⟩
  · rintro _ _ _ _ e xy _ rfl
    obtain ⟨h2, h3, h4⟩ := parts e
    have := insertS_low (left e xy)
    exact balanceL_safe h this.1 h3 (by omega)
  · rintro _ _ _ _ e _ xy _ rfl
    obtain ⟨h2, h3, h4⟩ := parts e
    have := insertS_low (right e xy)
    exact balanceR_safe h h2 this.1 (by omega)

/-! ### Deletion -/

/-- A valid tree between some bounds, with at most `N` elements. -/
def In (N : ℕ) (t : Ordnode ℤ) : Prop := ∃ o₁ o₂, Valid' o₁ t o₂ ∧ t.size ≤ N

theorem In.sub {s : ℕ} {l r : Ordnode ℤ} {y : ℤ} (h : In N (node s l y r)) : In N l ∧ In N r ∧ l.Sized ∧ r.Sized ∧ l.size + r.size + 1 ≤ N ∧ s = l.size + r.size + 1 := by
  obtain ⟨o₁, o₂, h1, h4⟩ := h
  have := h1.sz.1
  simp only [size_node] at h4
  exact ⟨⟨_, _, h1.left, by omega⟩, ⟨_, _, h1.right, by omega⟩, h1.sz.2.1, h1.sz.2.2, by omega, this⟩

theorem In.node' {s : ℕ} {l r : Ordnode ℤ} {y : ℤ} (h : In N (node s l y r)) : In N (Ordnode.node' l y r) := by
  obtain ⟨o₁, o₂, h1, h4⟩ := h
  rw [← h1.sz.eq_node'] at *
  exact ⟨o₁, o₂, h1, h4⟩

theorem splitMaxS_low {l r : Ordnode ℤ} {y : ℤ} (h : In N (Ordnode.node' l y r)) : (splitMaxS l y r).val.1.Sized ∧ (splitMaxS l y r).val.1.size = l.size + r.size := by
  obtain ⟨o₁, o₂, h1, h4⟩ := h
  rw [splitMaxS_eq, val_ofPair, splitMaxC_fst, splitMax_eq]
  obtain ⟨h5, h6⟩ := h1.eraseMax_aux
  refine ⟨h5.sz, ?_⟩
  have : size (Ordnode.node' l y r) = l.size + r.size + 1 := rfl
  exact Nat.succ_injective (h6.symm.trans this)

theorem splitMinS_low {l r : Ordnode ℤ} {y : ℤ} (h : In N (Ordnode.node' l y r)) : (splitMinS l y r).val.2.Sized ∧ (splitMinS l y r).val.2.size = l.size + r.size := by
  obtain ⟨o₁, o₂, h1, h4⟩ := h
  rw [splitMinS_eq, val_ofPair, splitMinC_fst, splitMin_eq]
  obtain ⟨h5, h6⟩ := h1.eraseMin_aux
  refine ⟨h5.sz, ?_⟩
  have : size (Ordnode.node' l y r) = l.size + r.size + 1 := rfl
  exact Nat.succ_injective (h6.symm.trans this)

theorem splitMaxS_safe (h : 4 * N + 4 ≤ 2 ^ (σ.L - 1)) {l r : Ordnode ℤ} {y : ℤ} (ht : In N (Ordnode.node' l y r)) : splitMaxS.Safe σ l y r := by
  refine ⟨fun l y r => In N (Ordnode.node' l y r), ht, fun l y r h1 => ⟨?_, ?_⟩⟩
  · rintro _ _ _ _ rfl
    exact h1.sub.2.1.node'
  · rintro _ _ _ _ rfl _ rfl
    obtain ⟨-, a2, a3, a4, a5, -⟩ := h1.sub
    obtain ⟨b1, b2⟩ := splitMaxS_low a2.node'
    have := a4.1
    simp only [size_node] at a5
    exact balanceL_safe h a3 b1 (by omega)

theorem splitMinS_safe (h : 4 * N + 4 ≤ 2 ^ (σ.L - 1)) {l r : Ordnode ℤ} {y : ℤ} (ht : In N (Ordnode.node' l y r)) : splitMinS.Safe σ l y r := by
  refine ⟨fun l y r => In N (Ordnode.node' l y r), ht, fun l y r h1 => ⟨?_, ?_⟩⟩
  · rintro _ _ _ _ rfl
    exact h1.sub.1.node'
  · rintro _ _ _ _ rfl _ rfl
    obtain ⟨a2, -, a3, a4, a5, -⟩ := h1.sub
    obtain ⟨b1, b2⟩ := splitMinS_low a2.node'
    have := a3.1
    simp only [size_node] at a5
    exact balanceR_safe h b1 a4 (by omega)

theorem glueS_safe (h : 4 * N + 4 ≤ 2 ^ (σ.L - 1)) {l r : Ordnode ℤ} (hl : In N l) (hr : In N r) (hs : l.size + r.size ≤ N) : glueS.Safe σ l r := by
  obtain ⟨_, _, vl, -⟩ := id hl
  obtain ⟨_, _, vr, -⟩ := id hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ _ _ _ rfl _ _ _ _ rfl _
    exact splitMaxS_safe h hl.node'
  · rintro _ _ _ _ rfl _ _ _ _ rfl _ _ rfl
    obtain ⟨b1, b2⟩ := splitMaxS_low hl.node'
    have := vl.sz.1
    simp only [size_node] at hs
    exact balanceR_safe h b1 vr.sz (by simp only [size_node]; omega)
  · rintro _ _ _ _ rfl _ _ _ _ rfl _
    exact splitMinS_safe h hr.node'
  · rintro _ _ _ _ rfl _ _ _ _ rfl _ _ rfl
    obtain ⟨b1, b2⟩ := splitMinS_low hr.node'
    have := vr.sz.1
    simp only [size_node] at hs
    exact balanceL_safe h vl.sz b1 (by simp only [size_node]; omega)

theorem eraseS_low (x : ℤ) {t : Ordnode ℤ} (h : In N t) : (eraseS x t).val.Sized ∧ (eraseS x t).val.size ≤ t.size := by
  obtain ⟨o₁, o₂, h1, h4⟩ := h
  rw [(eraseS_spec x t).1, eraseC_fst]
  obtain ⟨h5, h6⟩ := Valid'.erase_aux x h1
  have := raised_iff.1 h6
  exact ⟨h5.sz, by omega⟩

theorem eraseS_safe (h : 4 * N + 4 ≤ 2 ^ (σ.L - 1)) (x : ℤ) {t : Ordnode ℤ} (ht : In N t) : eraseS.Safe σ x t := by
  refine ⟨fun _ => In N, ht, fun x a h1 => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro _ _ _ _ rfl _; exact h1.sub.1
  · rintro _ _ _ _ rfl _ _ rfl
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := h1.sub
    obtain ⟨b1, b2⟩ := eraseS_low x a1
    exact balanceR_safe h b1 a4 (by omega)
  · rintro _ _ _ _ rfl _ _; exact h1.sub.2.1
  · rintro _ _ _ _ rfl _ _ _ rfl
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := h1.sub
    obtain ⟨b1, b2⟩ := eraseS_low x a2
    exact balanceL_safe h a3 b1 (by omega)
  · rintro _ _ _ _ rfl _ _
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := h1.sub
    exact glueS_safe h a1 a2 (by omega)

/-! ### Whole trees -/

theorem Valid.ok {t : Ordnode ℤ} (ht : Valid t) (x : ℤ) (hs : t.size + 1 ≤ N) : Ok N x t := ⟨⊥, ⊤, ht, trivial, trivial, hs⟩

theorem insertS_valid {t : Ordnode ℤ} (ht : Valid t) (x : ℤ) : Valid (insertS x t).val := by
  rw [insertS_eq, val_ofPair, insertC_fst]; exact Ordnode.insert.valid x ht

theorem eraseS_valid {t : Ordnode ℤ} (ht : Valid t) (x : ℤ) : Valid (eraseS x t).val := by
  rw [(eraseS_spec x t).1, eraseC_fst]; exact Ordnode.erase.valid x ht

theorem rankS_le (u : ℤ) : ∀ {t : Ordnode ℤ}, t.Sized → (rankS u t).val ≤ t.size
  | .nil, _ => by simp [rankS]
  | .node s l y r, h => by
    have h1 := rankS_le u h.2.1
    have h2 := rankS_le u h.2.2
    have h3 := h.1
    simp only [rankS, val_bind, size_node]
    split_ifs <;> try simp only [val_bind, val_pure]
    all_goals omega

/-- **The rank of any number.** No condition on `u`. -/
theorem rankS_safe (h : 4 * N + 4 ≤ 2 ^ (σ.L - 1)) (u : ℤ) {t : Ordnode ℤ} (ht : t.Sized) (hs : t.size ≤ N) : rankS.Safe σ u t := by
  refine ⟨fun _ t => t.Sized ∧ t.size ≤ N, ⟨ht, hs⟩, ?_⟩
  rintro u t ⟨ht, hs⟩
  have sub : ∀ {s l y r}, t = node s l y r → l.Sized ∧ r.Sized ∧ l.size + r.size + 1 ≤ N := by
    rintro s l y r rfl
    have := ht.1
    simp only [size_node] at hs
    exact ⟨ht.2.1, ht.2.2, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ _ _ _ e _; obtain ⟨h1, h2, h3⟩ := sub e; exact ⟨h2, by omega⟩
  · rintro _ _ _ _ e _; obtain ⟨h1, h2, h3⟩ := sub e; exact fit h _ (by omega)
  · rintro _ _ _ _ e _ _ rfl
    obtain ⟨h1, h2, h3⟩ := sub e
    have := rankS_le u h2
    exact fit h _ (by omega)
  · rintro _ _ _ _ e _; obtain ⟨h1, h2, h3⟩ := sub e; exact ⟨h1, by omega⟩

end TreeSafe

open DynLIS.CubeOuter.O2 WaveLIS DirectLIS C.DynLIS.CubeOuter in
theorem push_low {z : ℤ} {t : Ordnode ℤ} (ht : t.Valid) : (push z t).val.Valid ∧ (push z t).val.size ≤ t.size + 1 := by
  have h1 := TreeSafe.insertS_low (TreeSafe.Valid.ok (N := t.size + 1) ht z le_rfl)
  simp only [push, val_bind]
  split
  · exact ⟨TreeSafe.insertS_valid ht z, h1.2⟩
  · rename_i s _
    have h2 := TreeSafe.eraseS_low (N := t.size) s ⟨⊥, ⊤, ht, le_rfl⟩
    have h3 := TreeSafe.insertS_low (TreeSafe.Valid.ok (N := t.size + 1) (TreeSafe.eraseS_valid ht s) z (by omega))
    exact ⟨TreeSafe.insertS_valid (TreeSafe.eraseS_valid ht s) z, by simp only [val_bind]; omega⟩

open DynLIS.CubeOuter.O2 WaveLIS DirectLIS C.DynLIS.CubeOuter in
theorem push_safe (h : 4 * N + 4 ≤ 2 ^ (σ.L - 1)) (z : ℤ) {t : Ordnode ℤ} (ht : t.Valid) (hs : t.size + 1 ≤ N) : O2.push.Safe σ z t := by
  refine ⟨TreeSafe.insertS_safe h (TreeSafe.Valid.ok ht z hs), ?_, ?_⟩
  · intro _ _ s _; exact TreeSafe.eraseS_safe h s ⟨⊥, ⊤, ht, by omega⟩
  · rintro _ _ s _ _ rfl
    have := TreeSafe.eraseS_low (N := N) s ⟨⊥, ⊤, ht, by omega⟩
    exact TreeSafe.insertS_safe h (TreeSafe.Valid.ok (TreeSafe.eraseS_valid ht s) z (by omega))

end RangeLIS.Machine.BelowStart
