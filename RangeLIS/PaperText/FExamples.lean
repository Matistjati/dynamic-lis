import RangeLIS.PaperText.FFinal
import RangeLIS.PaperText.FSizes

/-!
# The conditions of the lemmas can be satisfied: small examples
-/

namespace RangeLIS.PaperText.Below
open Finset

/-- A route with two sources (pivots) and two pieces, `S = 2`. -/
def exRoute : RouteData 2 where
  xm := 0
  xp := 4
  X := 6
  S := 2
  v := ![(2, 1), (0, 3)]
  path := ![[(2, 6)], [(0, 2), (2, 6)]]

example : exRoute.Ok where
  size := by decide
  few := by decide
  range := by decide
  sources := sources_of (by decide) (by decide) (by decide)
  inside := by decide
  paths := by
    intro i
    fin_cases i
    · exact ⟨rfl, by decide, by decide, rfl⟩
    · exact ⟨rfl, by decide, by decide, rfl, by decide, by decide, rfl⟩

/-- A low rectangle with starts `0,1` and ends `2,3,4`, `S = 4`, `G = 2`. -/
def exLow : LowData := ⟨16, 4, 0, 2, 4, 4, 2, [(0, 16)], [(0, 16)]⟩

example : exLow.Ok := ⟨by decide, by decide, by decide, by decide, ⟨rfl, by decide, by decide, rfl⟩, ⟨rfl, by decide, by decide, rfl⟩⟩

/-! ### A history with a high rectangle -/

/-- The points `(1,1),…,(m,m)`. -/
def diag (m : ℕ) : Finset Pt := (Icc (1 : ℤ) m).image fun i => (i, i)

theorem mem_diag {m : ℕ} {c : Pt} : c ∈ diag m ↔ 1 ≤ c.1 ∧ c.1 ≤ m ∧ c.2 = c.1 := by
  obtain ⟨c, d⟩ := c
  simp only [diag, mem_image, mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨i, h, rfl, rfl⟩; exact ⟨h.1, h.2, rfl⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨c, ⟨h1, h2⟩, rfl, h3.symm⟩

theorem diag_one (m : ℕ) : OneEach (diag m) := by
  rintro ⟨c, d⟩ h ⟨c', d'⟩ h' e
  have h1 := (mem_diag.1 h).2.2
  have h2 := (mem_diag.1 h').2.2
  simp only at h1 h2 e
  rw [Prod.mk.injEq]
  omega

/-- The diagonal is a chain, so the transfer from `0` to `z` is at least `z`. -/
theorem diag_tr {m k : ℕ} (hk : k ≤ m) : k ≤ tr (diag m) 0 m 0 k := by
  have h1 : diag k ⊆ btw (diag m) (0, 0) (m, k) := by
    rintro ⟨c, d⟩ h
    obtain ⟨h1, h2, h3⟩ := mem_diag.1 h
    simp only at h1 h2 h3
    have : (k : ℤ) ≤ m := by exact_mod_cast hk
    refine mem_btw.2 ⟨mem_diag.2 ⟨h1, h2.trans this, h3⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · change (0 : ℤ) < c; omega
    · change (0 : ℤ) < d; omega
    · change c ≤ (m : ℤ); omega
    · change d ≤ (k : ℤ); omega
  have h2 : IsCh (diag k) := by
    rintro ⟨c, d⟩ h ⟨c', d'⟩ h' e
    have h1 := (mem_diag.1 h).2.2
    have h2 := (mem_diag.1 h').2.2
    simp only at h1 h2
    subst h1 h2
    have : d ≠ d' := fun k => e (by rw [k])
    rcases lt_or_gt_of_ne this with c | c
    · exact .inl ⟨c, c⟩
    · exact .inr ⟨c, c⟩
  have h3 : (diag k).card = k := by
    unfold diag
    rw [card_image_of_injective _ fun i j h => (Prod.mk.inj h).1, Int.card_Icc]
    simp
  have := le_len h1 h2
  rw [h3] at this
  exact this

theorem mem_root {P₀ : Finset Pt} {a b : ℤ} {Pm V M : ℕ} (hM : 1 ≤ M) {η : Term}
    (h : ¬ (btw P₀ (a, 0) (b, (M : ℤ))).card ≤ Pm) (hη : η ∈ highs P₀ a b V 0 M) : η ∈ terms P₀ a b Pm V 0 M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
  unfold terms
  rw [show (((k + 1 : ℕ) : ℤ) - 0).toNat = k + 1 by simp, termsAux, ite_eq_right h]
  exact mem_union_left _ (mem_insert_of_mem hη)

theorem Pr_empty {Q b : ℕ} : Pr (∅ : Set (Omega Q b)) = 0 := by unfold Pr; simp

/-- With `P = V = 1` the partition of `(1,1),…,(M,M)` has a high rectangle if `M ≥ 1024`. -/
theorem diag_high {M : ℕ} (hM : 1024 ≤ M) : ∃ η ∈ terms (diag M) 0 M 1 1 0 M, η.isHigh := by
  obtain ⟨k, hk, k1, k2⟩ : ∃ k : ℕ, mid 0 M = k ∧ 512 ≤ k ∧ k ≤ M :=
    ⟨(M + 1) / 2, by unfold mid; push_cast; rw [zero_add], by omega, by omega⟩
  have h1 : k ≤ tr (diag M) 0 M 0 k := diag_tr k2
  have h2 : M ≤ tr (diag M) 0 M 0 M := diag_tr le_rfl
  have h3 : ¬ (btw (diag M) (0, 0) (M, M)).card ≤ 1 := by
    have := h2.trans (ch_le_card _ _)
    omega
  have h4 : ¬ (tr (diag M) 0 M 0 (mid 0 M) < 256 * 1 ∧ tr (diag M) 0 M (mid 0 M) M < 256 * 1) := by
    rw [hk]; intro h; omega
  exact ⟨_, mem_root (by omega) h3 (mem_highs.2 ⟨0, M, le_rfl, by rw [hk]; omega, by rw [hk]; omega, le_rfl, h4, rfl⟩), rfl⟩

/-- A file with one operation: the point `(1,1)` disappears or appears again. -/
def exWorld : World Unit Unit where
  F := Bool
  init := true
  pts s := if s then diag 1024 else (diag 1024).erase (1, 1)
  evs s _ := [⟨(1, 1), !s⟩]
  next s _ := !s
  ans _ _ := ()

theorem exWorld_ok : exWorld.Ok 1024 := by
  have mem : ((1, 1) : Pt) ∈ diag 1024 := mem_diag.2 ⟨le_rfl, by norm_num, rfl⟩
  have ins : insert ((1, 1) : Pt) ((diag 1024).erase (1, 1)) = diag 1024 := insert_erase mem
  refine ⟨diag_one 1024, ?_, ?_, fun _ _ => by simp [exWorld]⟩
  · intro s _ _
    change Bool at s
    cases s
    · exact ⟨⟨notMem_erase _ _, by change OneEach (insert _ ((diag 1024).erase (1, 1))); rw [ins]; exact diag_one 1024⟩, trivial⟩
    · exact ⟨mem, trivial⟩
  · intro s _
    change Bool at s
    cases s
    · exact ins.symm
    · rfl

/-- **For `n ≥ 2` and `B ≥ 1` the condition "good" can hold in every world**, against every adversary: some random numbers are good in both grids for the whole history. -/
theorem good_exists {Op Ans : Type} (B n X : ℕ) (hB : 1 ≤ B) (hn : 2 ≤ n) (hX : X ≤ 12 * n) (W : World Op Ans) (hW : W.Ok X) (adv : List Ans → Op) (t : ℕ) (ht : t ≤ n ^ B) :
    ∃ χ : Omega (QQ B n) (bits n), GoodHist (num χ) X n (W.pts W.init) (W.events adv t) ∧
      GoodHist (num χ) X n (turn X n (W.pts W.init)) ((W.events adv t).map (Ev.turn X n)) := by
  by_contra hno
  push Not at hno
  have h := lem_below_history B n X (by omega) hX W hW adv t ht
  rw [show {χ : Omega (QQ B n) (bits n) | ∀ u : InUse, u.Ok X n (W.pts W.init) (W.events adv t) → u.Good X n (W.pts W.init) (W.events adv t) (num χ)} = ∅ from
    Set.eq_empty_of_forall_notMem fun χ k => hno χ (goodHist_of_use k).1 (goodHist_of_use k).2, Pr_empty] at h
  have : (n : ℝ) ^ (-(B : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hn) (by simp; omega)
  linarith

/-- So in every world the hypothesis `AllGood` of `lem_replay` can hold, for all low rectangles and all epochs at once. -/
theorem low_good_exists {Op Ans : Type} (B n X : ℕ) (hB : 1 ≤ B) (hn : 2 ≤ n) (hX : X ≤ 12 * n) (W : World Op Ans) (hW : W.Ok X)
    (adv : List Ans → Op) (t : ℕ) (ht : t ≤ n ^ B) : ∃ χ : Omega (QQ B n) (bits n), ∀ p s, W.events adv t = p ++ s →
      ∀ D : LowData, D.Ok → D.X = X → D.n = n → 0 ≤ D.x₁ → D.z₂ ≤ n →
        D.AllGood (num χ) (D.start (num χ) (runEv (W.pts W.init) p)) s := by
  obtain ⟨χ, h1, h2⟩ := good_exists B n X hB hn hX W hW adv t ht
  exact ⟨χ, fun p s he D hD hDX hDn k1 k2 => low_good hD hDX hDn k1 k2 h1 h2 he⟩

/-- **The conditions hold together** also when there is a high rectangle: a history of 1024 operations with a high rectangle in its first partition,
and random numbers for which all high rectangles are good while they are in use. -/
theorem conditions_hold : exWorld.Ok 1024 ∧
    (∃ η ∈ terms (exWorld.pts exWorld.init) 0 (1024 : ℕ) 1 1 0 (1024 : ℕ), η.isHigh) ∧
    ∃ χ : Omega (QQ 1 1024) (bits 1024), GoodHist (num χ) 1024 1024 (exWorld.pts exWorld.init)
      (exWorld.events (fun _ => ()) 1024) := by
  obtain ⟨χ, h, -⟩ := good_exists 1 1024 1024 le_rfl (by norm_num) (by norm_num) exWorld exWorld_ok (fun _ => ()) 1024 (by norm_num)
  exact ⟨exWorld_ok, diag_high le_rfl, χ, h⟩

end RangeLIS.PaperText.Below
