import RangeLIS.Short.SweepNums

/-!
# Short proof: from the helper of the divider profile to its runs

**Paper:** `lem:inputs`: "By Lemma runs all runs of `d_τ - d_σ` are found …".

| words of the text | here |
|---|---|
| the helper is that of a leg structure in the mirror image: one row, the column `n - x` is the start `x` | `mirrorT`: turns the list of the runs around |
| "all runs of the change of `d`" | `changeT`, `change_runs` |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve.Text (L)
open DynLIS.CubeOuter (lg)

/-- The runs of `x ↦ g (n - x)`, from those of `g`; `acc` is ready. -/
def mirrorT (n : ℤ) : List Piece → List Piece → Steps (List Piece)
  | [], acc => do tick; return acc
  | p :: P, acc => do tick; mirrorT n P ((n - p.2.1, n - p.1, p.2.2) :: acc)

theorem mirror_spec {n hi top : ℤ} {g g' : ℤ → ℤ} : ∀ (P acc : List Piece) (lo : ℤ), Splits g hi lo P → lo ≤ hi + 1 → Splits g' top (n - lo + 1) acc → n - lo ≤ top → (∀ x, n - hi ≤ x → x ≤ n - lo → g' x = g (n - x)) →
    Splits g' top (n - hi) (mirrorT n P acc).val ∧ (mirrorT n P acc).val.length = P.length + acc.length ∧ (mirrorT n P acc).cost = P.length + 1
  | [], acc, lo, h, h1, ha, _, _ => by
    have h : hi < lo := h
    have e : n - lo + 1 = n - hi := by omega
    rw [e] at ha
    simp only [mirrorT, val_bind, val_pure, cost_bind, cost_pure, cost_tick, List.length_nil]
    exact ⟨ha, by omega, trivial⟩
  | p :: P, acc, lo, h, h1, ha, ht, hg => by
    obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := h
    have st : Splits g' top (n - (p.2.1 + 1) + 1) ((n - p.2.1, n - p.1, p.2.2) :: acc) := by
      refine ⟨⟨by ring, by simp only; omega, by simp only; omega⟩, fun x x1 x2 => ?_, ?_⟩
      · simp only at x2
        rw [hg x (by omega) (by omega)]; exact a4 _ (by omega) (by omega)
      · simp only [a1]; exact ha
    obtain ⟨b1, b2, b3⟩ := mirror_spec P _ (p.2.1 + 1) a5 (by omega) st (by omega) fun x x1 x2 => hg x x1 (by omega)
    simp only [mirrorT, val_bind, cost_bind, cost_tick, List.length_cons] at b1 b2 b3 ⊢
    exact ⟨b1, by omega, by omega⟩

/-- **All runs of the change of the divider profile** on `d … μ`, not yet joined. -/
def changeT (n : ℕ) (d μ : ℤ) (Q : Screen) : Steps (List Piece) := do
  let B ← linesT Q.turn (lg n + 1) [⟨n - μ, n - d, 0⟩]
  mirrorT n (B.headD []) []

theorem change_runs {n κ φ ρ : ℕ} {d μ : ℤ} {Q : Screen} {D : Mat} {δ : ℤ → ℤ} (h0 : 0 ≤ d) (h1 : d ≤ μ) (h2 : μ ≤ n) (hQ : Q.Good (full 0 0 (n - μ) (n - d)) D κ φ ρ) (hδ : ∀ x, d ≤ x → x ≤ μ → δ x = D 0 (n - x)) :
    let r := changeT n d μ Q
    Splits δ μ d r.val ∧ r.val.length ≤ (lg n + 1) * (1 + 2 * φ) ∧ r.cost ≤ linesC (lg n + 1) 1 (κ + 1) φ ρ + (lg n + 1) * (1 + 2 * φ) + 1 := by
  have wide : ((n : ℕ) : ℤ) + 2 < 2 ^ lg n := by
    have : n + 2 < 2 ^ lg n := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n + 2)
    exact_mod_cast this
  obtain ⟨s1, s2, s3⟩ := linesT_spec (turn_good hQ) (d := lg n + 1) (L := [(⟨n - μ, n - d, 0⟩ : Line)]) (fun s hs => by
      obtain rfl := List.mem_singleton.1 hs
      refine ⟨⟨by show (n : ℤ) - μ ≤ n - d; omega, le_rfl⟩, fun x i f => ?_⟩
      unfold Box.Has Line.box at f
      simp only at f
      exact feas_full.2 ⟨⟨by omega, by omega⟩, by omega, by omega⟩)
    (fun s hs => by
      obtain rfl := List.mem_singleton.1 hs
      simp only; rw [pow_succ]; omega) (List.pairwise_singleton _ _)
  obtain ⟨P, eP⟩ : ∃ P, (linesT Q.turn (lg n + 1) [(⟨n - μ, n - d, 0⟩ : Line)]).val = [P] := by
    have := s1.length_eq
    exact List.length_eq_one_iff.1 this.symm
  rw [eP] at s1 s2
  have p := (List.forall₂_cons.1 s1).1
  have l : P.length ≤ (lg n + 1) * (1 + 2 * φ) := by
    refine le_trans (le_of_eq ?_) s2
    simp [tot]
  obtain ⟨m1, m2, m3⟩ := mirror_spec (n := n) (top := n - (n - μ)) (g' := δ) P [] (n - μ) p (by simp only; omega) (by show (n : ℤ) - (n - μ) < _; omega) le_rfl fun x x1 x2 => hδ x (by simp only at x1; omega) (by omega)
  have e1 : (n : ℤ) - (n - μ) = μ := by ring
  have e2 : (n : ℤ) - (n - d) = d := by ring
  simp only [e1, e2] at m1
  intro r
  have rv : r.val = (mirrorT n P []).val := by simp only [r, changeT, val_bind, eP]; rfl
  have rc : r.cost = (linesT Q.turn (lg n + 1) [(⟨n - μ, n - d, 0⟩ : Line)]).cost + (mirrorT n P []).cost := by simp only [r, changeT, cost_bind, eP]; rfl
  rw [rv, rc, m2, m3]
  refine ⟨m1, by simpa using l, ?_⟩
  simp only [List.length_singleton] at s3
  omega

/-- Joining makes a list not longer. -/
theorem merge_len : ∀ (m : ℕ) (P : List Piece), P.length = m → (mergeT P).val.length ≤ P.length
  | 0, P, h => by obtain rfl := List.length_eq_zero_iff.1 h; rw [mergeT]; simp
  | 1, P, h => by obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 h; rw [mergeT]; simp
  | m + 2, P, h => by
    match P, h with
    | p :: q :: P, h =>
      simp only [List.length_cons] at h
      rw [mergeT, val_bind]
      split_ifs
      · have := merge_len (m + 1) ((p.1, q.2.1, p.2.2) :: P) (by simp only [List.length_cons]; omega)
        simp only [List.length_cons] at this ⊢; omega
      · have := merge_len (m + 1) (q :: P) (by simp only [List.length_cons]; omega)
        simp only [val_bind, val_pure, List.length_cons] at this ⊢; omega

/-- The price of `changeT` in the words of the lemma. -/
theorem change_price {D κ φ ρ : ℕ} (hκ : 1 ≤ κ) (hD : 1 ≤ D) : linesC D 1 (κ + 1) φ ρ + 3 * (D * (1 + 2 * φ)) + 4 ≤ 50 * (D * D) * (κ * (1 + φ) + ρ) := by
  obtain ⟨T, hT⟩ : ∃ T, T = κ * (1 + φ) + ρ := ⟨_, rfl⟩
  have a1 : 1 + φ ≤ κ * (1 + φ) := Nat.le_mul_of_pos_left _ hκ
  have a2 : (κ + 1) * (1 + 2 * φ + 1) ≤ 4 * (κ * (1 + φ)) := by
    have : (κ + 1) * (1 + 2 * φ + 1) = 2 * (κ * (1 + φ)) + 2 * (1 + φ) := by ring
    omega
  have b1 : 2 * ((κ + 1) * (1 + 2 * φ + 1) + ρ) + 6 * (1 + 2 * φ) + 6 ≤ 26 * T := by omega
  have b2 : 1 + 2 * φ ≤ 2 * T := by omega
  have b3 : D ≤ D * D := Nat.le_mul_of_pos_left _ hD
  have c1 := (Nat.mul_le_mul_left D b1).trans (Nat.mul_le_mul_right (26 * T) b3)
  have c2 := Nat.mul_le_mul_left (D * D) b2
  have c3 := (Nat.mul_le_mul_left D b2).trans (Nat.mul_le_mul_right (2 * T) b3)
  have c4 : 1 ≤ D * D * T := Nat.mul_pos (Nat.mul_pos hD hD) (by omega)
  have e1 : D * D * (26 * T) = 26 * (D * D * T) := by ring
  have e2 : D * D * (2 * T) = 2 * (D * D * T) := by ring
  have e3 : 50 * (D * D) * T = 50 * (D * D * T) := by ring
  unfold linesC
  rw [← hT, e3]
  omega

end RangeLIS.Short
