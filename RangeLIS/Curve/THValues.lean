import RangeLIS.Curve.TAdoptDefs

/-!
# The edge trees of T2 depend on the values of their readers only

**Paper:** `lem:adoptions`, `lem:edges`.

A tree is stored at an adoption; later the same scores are read through a longer log, at another price.  `edgeTree_same`: with equal values of the readers the tree is the same.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Sel (Src Frame Tree)
open RangeLIS.BelowHalf.Store (runs)
open DynLIS.CubeBlock.K3 (first last)

theorem first_val (p : ℤ → Steps Bool) (lo hi : ℤ) : (first lo hi p).val = if lo ≤ hi then (if (p ((lo + hi) / 2)).val then (first lo ((lo + hi) / 2 - 1) p).val else (first ((lo + hi) / 2 + 1) hi p).val) else hi + 1 := by
  conv_lhs => rw [first]
  by_cases c : lo ≤ hi
  · simp only [c, dif_pos, if_true, val_bind]; split_ifs <;> rfl
  · simp only [c, dif_neg, if_false, not_false_eq_true, val_bind, val_pure]

theorem first_same {p q : ℤ → Steps Bool} (h : ∀ i, (p i).val = (q i).val) : ∀ (k : ℕ) (lo hi : ℤ), (hi + 1 - lo).toNat ≤ k → (first lo hi p).val = (first lo hi q).val
  | 0, lo, hi, hk => by
    have : ¬ lo ≤ hi := by omega
    rw [first_val p, first_val q, if_neg this, if_neg this]
  | k + 1, lo, hi, hk => by
    rw [first_val p, first_val q, h]
    by_cases c : lo ≤ hi
    · rw [if_pos c, if_pos c, first_same h k _ _ (by omega), first_same h k _ _ (by omega)]
    · rw [if_neg c, if_neg c]

theorem last_same {p q : ℤ → Steps Bool} (h : ∀ i, (p i).val = (q i).val) (lo hi : ℤ) : (last lo hi p).val = (last lo hi q).val := by
  unfold last
  simp only [val_bind, val_pure]
  have e : ∀ i, (do let b ← p i; return !b : Steps Bool).val = (do let b ← q i; return !b : Steps Bool).val := fun i => by simp only [val_bind, val_pure, h]
  exact congrArg (· - 1) (first_same e _ lo hi le_rfl)

theorem runs_val (g : ℤ → Steps ℤ) (hi lo : ℤ) : (runs g hi lo).val = if lo ≤ hi then
    (let e := (last lo hi fun i => do let w ← g i; return decide (w = (g lo).val)).val; (lo, max lo e, (g lo).val) :: (runs g hi (max lo e + 1)).val) else [] := by
  conv_lhs => rw [runs]
  by_cases c : lo ≤ hi
  · simp only [c, dif_pos, if_true, val_bind, val_pure]
  · simp only [c, dif_neg, if_false, not_false_eq_true, val_bind, val_pure]

theorem runs_same {g g' : ℤ → Steps ℤ} (h : ∀ i, (g i).val = (g' i).val) (hi : ℤ) : ∀ (k : ℕ) (lo : ℤ), (hi + 1 - lo).toNat ≤ k → (runs g hi lo).val = (runs g' hi lo).val
  | 0, lo, hk => by
    have : ¬ lo ≤ hi := by omega
    rw [runs_val g, runs_val g', if_neg this, if_neg this]
  | k + 1, lo, hk => by
    rw [runs_val g, runs_val g']
    by_cases c : lo ≤ hi
    · have e : (last lo hi fun i => do let w ← g i; return decide (w = (g lo).val)).val = (last lo hi fun i => do let w ← g' i; return decide (w = (g' lo).val)).val :=
        last_same (fun i => by simp only [val_bind, val_pure, h]) lo hi
      rw [if_pos c, if_pos c]
      dsimp only
      rw [e, h lo, runs_same h hi k _ (by omega)]
    · rw [if_neg c, if_neg c]

/-- The readers have the same values. -/
structure SameVals (S S' : Src) : Prop where
  F : ∀ i z, (S.F i z).val = (S'.F i z).val
  low : ∀ i, (S.low i).val = (S'.low i).val
  M : ∀ z x, (S.M z x).val = (S'.M z x).val
  adm : ∀ z, (S.adm z).val = (S'.adm z).val

variable {S S' : Src} (h : SameVals S S')
include h

theorem full_same (i x : ℤ) : ∀ T : Tree, (T.full S i x).val = (T.full S' i x).val
  | .one _ r => by simp only [Tree.full, Tree.bid, val_bind, val_pure, h.F, h.M]
  | .two _ _ sw p q => by
    simp only [Tree.full, val_bind]
    split_ifs
    · exact full_same i x q
    · exact full_same i x p

theorem join_same (B : Frame) (p q : Tree) : (Tree.join S B p q).val = (Tree.join S' B p q).val := by
  have e1 : (last B.n0 B.n1 fun i => do let t ← S.low i; return decide (t ≤ p.lo)).val = (last B.n0 B.n1 fun i => do let t ← S'.low i; return decide (t ≤ p.lo)).val :=
    last_same (fun i => by simp only [val_bind, val_pure, h.low]) _ _
  have e2 : (runs (Tree.drop S p.lo q.hi) B.x1 (S'.adm q.hi).val).val = (runs (Tree.drop S' p.lo q.hi) B.x1 (S'.adm q.hi).val).val :=
    runs_same (fun x => by simp only [Tree.drop, val_bind, val_pure, h.M]) _ _ _ le_rfl
  have e3 : ∀ (r : ℤ × ℤ × ℤ) (c : ℤ), (first B.n0 c fun i => do let u ← p.full S i r.1; let v ← q.full S i r.1; return decide (u ≤ v)).val =
      (first B.n0 c fun i => do let u ← p.full S' i r.1; let v ← q.full S' i r.1; return decide (u ≤ v)).val := fun r c =>
    first_same (fun i => by simp only [val_bind, val_pure, full_same h]) _ _ _ le_rfl
  unfold Tree.join
  simp only [val_bind, val_pure, val_traverseL, e1, h.adm, e2, e3]

omit h in
theorem make_val (S : Src) (B : Frame) (R : Array ℤ) (a b : ℕ) : (Tree.make S B R a b).val = if a < b then
    (Tree.join S B (Tree.make S B R a ((a + b) / 2)).val (Tree.make S B R ((a + b) / 2 + 1) b).val).val else .one (R.getD a 0) (R.getD (b + 1) 0 - 1) := by
  conv_lhs => rw [Tree.make]
  by_cases c : a < b
  · simp only [c, if_true, val_bind]
  · simp only [c, if_false, val_bind, val_pure]

theorem make_same (B : Frame) (R : Array ℤ) : ∀ (k a b : ℕ), b - a ≤ k → (Tree.make S B R a b).val = (Tree.make S' B R a b).val
  | 0, a, b, hk => by
    have : ¬ a < b := by omega
    rw [make_val S, make_val S', if_neg this, if_neg this]
  | k + 1, a, b, hk => by
    rw [make_val S, make_val S']
    by_cases c : a < b
    · rw [if_pos c, if_pos c, make_same B R k a ((a + b) / 2) (by omega), make_same B R k ((a + b) / 2 + 1) b (by omega), join_same h]
    · rw [if_neg c, if_neg c]

theorem build_same (B : Frame) (es : List ℤ) : (Tree.build S B es).val = (Tree.build S' B es).val := by
  unfold Tree.build
  simp only [val_bind]
  exact make_same h B _ _ _ _ le_rfl

omit h
/-- **The stored tree is a function of the values.** -/
theorem edgeTree_same (r₀ r₁ c₀ c₁ : ℤ) {w w' : ℤ → Steps ℤ} {m m' : Entry} (hw : ∀ p, (w p).val = (w' p).val) (hm : ∀ p j, (m p j).val = (m' p j).val) :
    (edgeTreeT r₀ r₁ c₀ c₁ w m).val = (edgeTreeT r₀ r₁ c₀ c₁ w' m').val := by
  unfold edgeTreeT
  simp only [val_bind]
  exact build_same (S := edgeSrc r₀ w m) (S' := edgeSrc r₀ w' m') ⟨fun j p => hm p j, fun _ => rfl, fun p _ => hw p, fun _ => rfl⟩ _ _

end RangeLIS.Curve
